"""Follow Infinite/CatalogueOrders.lean and the twenty checked deletion plans.

Usage: python3 -B core/family.py 202 result202
The destination must be new. Writing all deletion cycles takes quadratic space.
"""
from functools import lru_cache
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "Infinite"))
from AssemblyPlans import choose, pairs, trees, wiring

catalog = json.loads((ROOT / "search/bags.json").read_text())
# Before renumbering the shell, the two neighbours of vertex 12 come
# first, followed by the two neighbours of 20. See Infinite/Catalogue.py.
sockets = [4, 24, 8, 16]
removed = (12, 20)


def pair(a, b):
    return (min(a, b), max(a, b))


@lru_cache(None)
def plan(label):
    return choose(label)[:2]


class Layer:
    def __init__(self, size, offset, shell=False):
        data = catalog[str(size)]
        self.shell = shell
        self.offset = offset
        ids = [i for i in range(size) if not (shell and i in removed)]
        self.id = {i: offset + j for j, i in enumerate(ids)}
        self.ports = [self.id[i] for i in sum(data["ports"], [])]
        original = data["edges"]
        colour = {i: c for c, row in enumerate(data["ports"]) for i in row}
        while len(colour) < size:
            last = len(colour)
            for a, b in original:
                if a in colour:
                    colour[b] = 1 - colour[a]
                if b in colour:
                    colour[a] = 1 - colour[b]
            if len(colour) == last:
                raise ValueError("disconnected piece")
        self.colours = [colour[i] for i in ids]
        self.edges = self.keep(original)
        self.routes = []
        for paths in data["routes"]:
            route = [e for path in paths for e in zip(path, path[1:])]
            active = [
                i
                for i, u in enumerate(sockets)
                if shell and any(u in e and removed[i // 2] in e for e in route)
            ]
            self.routes.append((self.keep(route), active))

    def keep(self, edges):
        return {
            pair(self.id[a], self.id[b])
            for a, b in edges
            if a in self.id and b in self.id
        }


def join(outer, inner, active):
    return {pair(outer.id[sockets[i]], inner.ports[i]) for i in active}


def route(layers, deletion, colour, calls):
    edges = set()
    for j, layer in enumerate(layers):
        stop = layer.offset + len(layer.id)
        if layer.offset <= deletion < stop:
            local = list(layer.id)[deletion - layer.offset]
            index = 7 + local
        elif layer.shell and deletion >= stop:
            index = 7 + removed[colour]
        elif len(calls) == 2:
            index = 4 if calls[0] == (0, 1) else 5
        else:
            a, b = calls[0]
            index = 2 * a + b - 2
        selected, active = layer.routes[index]
        edges.update(selected)
        if layer.shell:
            edges.update(join(layer, layers[j + 1], active))
            calls = [(0, 1), (2, 3)] if len(active) == 4 else [tuple(active)]
    return edges


def circuit(n, edges, deletion):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    if any(len(row) != (0 if i == deletion else 2) for i, row in enumerate(adj)):
        raise ValueError("invalid degrees")
    path = [int(deletion == 0)]
    prev = -1
    for _ in range(n - 1):
        u = path[-1]
        a, b = sorted(adj[u])
        v = b if a == prev else a
        if v == path[0]:
            if len(path) == n - 1:
                return path
            break
        path.append(v)
        prev = u
    raise ValueError("disconnected cycle")


def generate(n):
    if n < 124 or n % 2:
        raise ValueError("expected even n >= 124")
    k, r = divmod((n - 124) // 2, 13)
    x = 0 if r <= 9 else 3
    y = min(r - x, 3)
    z = min(r - x - y, 3)
    labels = trees.copy()
    mapped = list(range(12))
    pieces = []
    edges = set()
    for j, extra in enumerate((x, y, z, r - x - y - z)):
        layers = []
        shells = k if j == 0 else 0
        for w in range(shells + 1):
            shell = w < shells
            layer = Layer(28 if shell else 28 + 2 * extra, len(labels), shell)
            labels.extend(pairs[j][c] for c in layer.colours)
            edges.update(layer.edges)
            if layers:
                edges.update(join(layers[-1], layer, range(4)))
            layers.append(layer)
        mapped.extend(layers[0].ports)
        pieces.append(layers)

    def external(p):
        return {pair(mapped[a], mapped[b]) for a, b in p}

    edges.update(external(wiring))
    cycles = []
    for d in range(n):
        selected, calls = plan(labels[d])
        used = external(selected)
        for j, layers in enumerate(pieces):
            inside = labels[d] in pairs[j]
            used.update(
                route(
                    layers, d if inside else -1, int(labels[d] == pairs[j][1]), calls[j]
                )
            )
        cycles.append(circuit(n, used, d))
    return sorted(edges), labels, cycles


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
