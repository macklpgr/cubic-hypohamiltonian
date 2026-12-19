"""A 124-vertex variant. Construct cycles at the contracted level with all three matchings."""

from pathlib import Path
from build import adj, check, doily, edge, g6, paths, shrink
from merge import merge
from opt import factors, component_sizes
from itertools import product


def seed():
    c = g6(Path("data/h24.g6").read_text().strip())
    c = merge(c, {20: 3, 21: 8, 23: 14, 22: 19})
    return c, [(1, 6), (3, 8), (10, 11), (14, 19)]


def witness(c, F, g, ports, plus, table, prefix):
    part = {x for p in F for x in p}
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
        h = shrink(c, [D])
        # Neighbors of D already have degree two. The other vertices omit a matching.
        for m in factors(shrink(h, c[D])):
            t = {
                i: {
                    j
                    for j in ne
                    if tuple(sorted((i, j))) not in m or tuple(sorted((i, j))) in F
                }
                for i, ne in h.items()
            }
            if len(list(component_sizes(t))) == 1:
                break
        else:
            raise RuntimeError(D)
        expanded = lift(edge(t))
        active = {x for e in expanded for x in e}
        options = []
        for u, v, f in pieces:
            if D in (u, v):
                keys = [next(x for x in g if f[x] == d)]
            else:
                pp = tuple(i for p in ports for i in p if f[i] in active)
                keys = ["both", "cross1", "cross2"] if len(pp) == 4 else [pp]
            options.append(
                [
                    [
                        (f[a], f[b])
                        for route in table[k]
                        for a, b in zip(route, route[1:])
                    ]
                    for k in keys
                ]
            )
        for spec in product(*options):
            h = adj(n, expanded + sum(spec, []))
            assert all(len(h[i]) == 2 and h[i] <= graph[i] for i in h if i != d)
            assert not h[d]
            p = [int(d == 0)]
            visited = set(p)
            while h[p[-1]] - visited:
                p.append(min(h[p[-1]] - visited))
                visited.add(p[-1])
            if len(visited) == n - 1:
                assert p[0] in h[p[-1]]
                return p
        raise RuntimeError(d)

    allcycles = [deletion(d) for d in graph]

    def write(name, rows):
        Path(prefix + "." + name).write_text(
            "".join(" ".join(map(str, row)) + "\n" for row in rows)
        )

    write("edges", edge(graph))
    write("labels", [[i] for i in labels])
    write("cycles", allcycles)
    write("core", edge(c))
    write("F", F)
    print("complete", n, len(edge(graph)), len(allcycles))


if __name__ == "__main__":
    g, ports, plus, table = check(doily(), 0, 15)
    a, b = ports
    table["cross1"] = paths(g, list(zip(a, b)))
    table["cross2"] = paths(g, list(zip(a, b[::-1])))
    assert all(table.values())
    witness(*seed(), g, ports, plus, table, "q124")
