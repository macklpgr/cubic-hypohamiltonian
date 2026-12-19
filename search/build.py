"""Generate an expanded 24-vertex core. No dependencies outside Python."""

from itertools import combinations
from pathlib import Path
import json


def adj(n, edges):
    g = {v: set() for v in range(n)}
    for a, b in edges:
        g[a].add(b)
        g[b].add(a)
    return g


def g6(s):
    n = ord(s[0]) - 63
    raw = "".join(f"{ord(c)-63:06b}" for c in s[1:])
    return adj(
        n,
        [
            (i, j)
            for j in range(n)
            for i in range(j)
            if raw[j * (j - 1) // 2 + i] == "1"
        ],
    )


def shrink(g, deleted):
    return {x: ns - set(deleted) for x, ns in g.items() if x not in deleted}


def edge(g):
    return sorted((x, y) for x in g for y in g[x] if x < y)


def doily():
    points = list(combinations(range(6), 2))
    lines = [
        t
        for t in combinations(range(15), 3)
        if len(set().union(*(points[j] for j in t))) == 6
    ]
    return adj(30, [(i, k + 15) for k, L in enumerate(lines) for i in L])


def paths(g, pairs):
    # Recursive spanning path cover with prescribed endpoints.
    ends = set().union(*pairs) if pairs else set()
    start = next(iter(g)) if not pairs else pairs[0][0]
    used = set()
    result = []
    count = len(g)

    def extend(a, k, path):
        used.add(a)
        path.append(a)
        if pairs and a == pairs[k][1]:
            result.append(list(path))
            if k + 1 == len(pairs):
                if len(used) == count:
                    return True
            elif extend(pairs[k + 1][0], k + 1, []):
                return True
            result.pop()
        elif not pairs and len(used) == count:
            if start in g[a]:
                result.append(list(path))
                return True
        else:
            avail = sorted(g[a] - used, key=lambda b: (len(g[b] - used), b))
            for b in avail:
                if b in ends and b != pairs[k][1]:
                    continue
                if extend(b, k, path):
                    return True
        used.remove(a)
        path.pop()
        return False

    return result if extend(start, 0, []) else None


def check(q, x, y):
    a, b = sorted(q[x] - {y}), sorted(q[y] - {x})
    print("ports", a, b, flush=True)
    g = shrink(q, [x, y])
    table = {}
    for i in a:
        for j in b:
            table[i, j] = paths(g, [(i, j)])
    table["both"] = paths(g, [tuple(a), tuple(b)])
    print("base", [(k, bool(v)) for k, v in table.items()], flush=True)
    plus = set(a)
    for _ in g:
        plus.update(t for i in tuple(plus) for j in g[i] for t in g[j])
    for v in g:
        table[v] = paths(shrink(g, [v]), [tuple(b if v in plus else a)])
    print("bad deletions", [v for v in g if not table[v]], flush=True)
    return g, (a, b), plus, table


if __name__ == "__main__":
    q = doily()
    g, ports, plus, table = check(q, 0, 15)
    c = g6(Path("data/h24.g6").read_text().strip())
    F = [(1, 6), (3, 8), (10, 11), (14, 19), (20, 21), (22, 23)]
    print("core", edge(c))
    print("residual", edge(shrink(c, sum((list(x) for x in F), []))))

    def write(name, rows):
        Path(name).write_text("".join(" ".join(map(str, row)) + "\n" for row in rows))

    write("core.edges", edge(c))
    write("core.F", F)
    alldel = {d: paths(shrink(c, [d]), [])[0] for d in c}
    write("core.cycles", alldel.values())
    assert all(table.values())
    Path("bag_paths.json").write_text(
        json.dumps({str(k): v for k, v in table.items()}, indent=None) + "\n"
    )
    part = set(sum((list(t) for t in F), []))
    unpaired = sorted(set(c) - part)
    labels = list(unpaired)
    attach = {(x, y): i for i, x in enumerate(unpaired) for y in c[x]}
    pieces = []
    inside = []
    for u, v in F:
        f = {b: i + len(labels) for i, b in enumerate(g)}
        labels.extend(u if b in plus else v for b in g)
        for a, b, p in [(u, v, ports[0]), (v, u, ports[1])]:
            for j, i in zip(sorted(c[a] - {b}), p):
                attach[a, j] = f[i]
        pieces.append((u, v, f))
        inside.extend((f[x], f[y]) for x, y in edge(g))

    def lift(A):
        return [(attach[i, j], attach[j, i]) for i, j in A if (i, j) in attach]

    n = len(labels)
    graph = adj(n, inside + lift(edge(c)))

    def deletion(d):
        D = labels[d]
        cyc = alldel[D]
        expanded = lift(zip(cyc, cyc[1:] + cyc[:1]))
        active = {x for e in expanded for x in e}
        for u, v, f in pieces:
            if D in (u, v):
                j = next(x for x in g if f[x] == d)
                pathlist = table[j]
            else:
                pp = tuple(i for p in ports for i in p if f[i] in active)
                pathlist = table["both" if len(pp) == 4 else pp]
            for route in pathlist:
                expanded.extend((f[a], f[b]) for a, b in zip(route, route[1:]))
        h = adj(n, expanded)
        assert all(len(h[i]) == 2 and h[i] <= graph[i] for i in h if i != d)
        assert not h[d]
        p = [int(d == 0)]
        for _ in range(n - 2):
            p.append(min(h[p[-1]] - set(p)))
        assert p[0] in h[p[-1]] and len(set(p)) == n - 1
        return p

    allcycles = [deletion(d) for d in graph]
    write("q180.edges", edge(graph))
    write("q180.labels", [[i] for i in labels])
    write("q180.cycles", allcycles)
    print("complete", n, len(edge(graph)), len(allcycles))
