"""Construct a girth-eight certificate at any even order >=124 by the two operations in Section 2.

Usage: python3 -B core/family.py 202 result202
The destination must be a new directory. Full deletion certificates are quadratic in order.
"""
from itertools import product
from pathlib import Path
import sys, json
from functools import lru_cache
from table import A, options

catalog = json.loads(
    (Path(__file__).resolve().parents[1] / "search/bags.json").read_text()
)
pieces = ("D0", "D1", "B0", "B1")
trees = sorted({v for a, b, _ in A for v in (a, b)} - set(pieces))


def pair(a, b):
    return (a, b) if a < b else (b, a)


class Piece:
    def __init__(self, size, ids):
        data = catalog[str(size)]
        self.ports = [[ids[i] for i in row] for row in data["ports"]]
        self.edges = {pair(ids[u], ids[v]) for u, v in data["edges"]}
        self.side = {x: t for t, row in enumerate(self.ports) for x in row}
        while len(self.side) < size:
            for a, b in self.edges:
                if a in self.side:
                    self.side[b] = 1 - self.side[a]
                elif b in self.side:
                    self.side[a] = 1 - self.side[b]
        self.routes = [
            {pair(ids[x], ids[y]) for path in cover for x, y in zip(path, path[1:])}
            for cover in data["routes"]
        ]
        self.idx = {x: i for i, x in enumerate(ids)}

    def cut(self):
        outer = set(sum(self.ports, []))
        return min(
            (x, y) if self.side[x] == 0 else (y, x)
            for x, y in self.edges
            if x not in outer and y not in outer
        )

    def covers(self, d, active):
        if d in self.idx:
            return [self.routes[7 + self.idx[d]]]
        if len(active) == 4:
            return self.routes[4:7]
        i, j = (next(i for i, x in enumerate(row) if x in active) for row in self.ports)
        return [self.routes[2 * i + j]]


@lru_cache(None)
def selected(v, col):
    hits = options(v) if col is None else options(None, v, col)
    _, a, b, _ = min(hits)
    return a + b


def circuit(n, edges, d):
    neighbors = [[] for _ in range(n)]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    if any(len(row) != (0 if i == d else 2) for i, row in enumerate(neighbors)):
        raise ValueError("invalid degrees")
    path = [int(d == 0)]
    prev = -1
    while True:
        u = path[-1]
        a, b = neighbors[u]
        v = b if a == prev else a
        if v == path[0]:
            break
        path.append(v)
        prev = u
    if len(path) == n - 1:
        return path


def base(rem):
    labels = list(range(12))
    kind = [(t, None) for t in trees]
    bags = {}
    for k, name in enumerate(pieces):
        take = min(rem, 3)
        rem -= take
        size = 28 + 2 * take
        ids = range(len(labels), len(labels) + size)
        bag = bags[name] = Piece(size, ids)
        labels.extend(12 + 2 * k + bag.side[x] for x in ids)
        kind.extend((name, bag.side[x]) for x in ids)
    outside = []
    for a, b, sign in A:
        if sign is None:
            outside.append(pair(trees.index(a), trees.index(b)))
        else:
            # On D, match the two long pairs to the two rows. On B use the half.
            index = int(b[2] if a[0] == "D" else b[1])
            outside.append(pair(bags[a].ports[sign][index], trees.index(b)))
    edges = set(outside).union(*(bag.edges for bag in bags.values()))
    cycles = []
    for d, key in enumerate(kind):
        used = {e for e, bit in zip(outside, selected(*key)) if bit == "1"}
        ends = {x for e in used for x in e}
        choices = [p.covers(d, ends & set(p.idx)) for p in bags.values()]
        for covers in product(*choices):
            cover = used.union(*covers)
            if circuit(len(labels), cover, d):
                cycles.append(cover)
                break
        else:
            raise ValueError("failed to lift deletion " + str(d))
    return edges, labels, cycles, bags["D0"].cut()


def grow(edges, labels, cycles, uv):
    # Reuse the two old IDs and give fresh IDs to the other 26 inserted vertices.
    start = len(labels)
    bag = Piece(28, [*uv, *range(start, start + 26)])
    oldlabels = [labels[u] for u in uv]
    neighbors = {
        u: sorted({v for e in edges if u in e for v in e if v not in uv}) for u in uv
    }
    attach = {
        pair(u, v): pair(port, v)
        for i, u in enumerate(uv)
        for port, v in zip(bag.ports[i], neighbors[u])
    }

    def lift(S):
        return {attach.get(e, e) for e in S if e != pair(*uv)}

    newEdges = lift(edges) | bag.edges
    newLabels = [
        oldlabels[bag.side[i]] if i in bag.idx else labels[i] for i in range(start + 26)
    ]
    newCycles = []
    for d in range(start + 26):
        old = cycles[uv[bag.side[d]] if d in bag.idx else d]
        active = {t for e in old & attach.keys() for t in attach[e] if t in bag.idx}
        # The first four-port pairing connects the two neighbours of each old endpoint.
        newCycles.append(lift(old) | bag.covers(d, active)[0])
    return newEdges, newLabels, newCycles, bag.cut()


def generate(n):
    if n < 124 or n % 2:
        raise ValueError("expected even n >= 124")
    steps, rem = divmod(n - 124, 26)
    state = base(rem // 2)
    for _ in range(steps):
        state = grow(*state)
    edges, labels, cycles, _ = state
    return sorted(edges), labels, [circuit(n, C, d) for d, C in enumerate(cycles)]


def save(n, dest):
    edges, labels, cycles = generate(n)
    dest = Path(dest)
    dest.mkdir()
    for ext, rows in [
        ("edges", edges),
        ("labels", [(i,) for i in labels]),
        ("cycles", cycles),
    ]:
        (dest / f"q{n}.{ext}").write_text(
            "".join(" ".join(map(str, row)) + "\n" for row in rows)
        )


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    save(int(sys.argv[1]), sys.argv[2])
