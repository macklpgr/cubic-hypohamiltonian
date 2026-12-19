"""Build the finite catalogue for every even order starting at 124."""

from pathlib import Path
import json
from build import adj, doily, edge, g6, paths, shrink


def find_bag(n):
    if n == 30:
        q = doily()
        for i, l in edge(q):
            if i in q[15] or l in q[0]:
                continue
            h = adj(30, [e for e in edge(q) if e not in [(0, 15), (i, l)]])
            yield h, [0, i], [15, l], (i, l)
    else:
        file = Path(f"data/q{n+2}.g6")
        for j, s in enumerate(file.read_text().splitlines()):
            q = g6(s)
            for a, b in edge(q):
                yield shrink(q, [a, b]), sorted(q[a] - {b}), sorted(q[b] - {a}), (
                    j,
                    a,
                    b,
                )


def routes(g, a, b):
    plus = set(a)
    for _ in g:
        plus.update(t for i in tuple(plus) for j in g[i] for t in g[j])
    if len(plus) * 2 != len(g):
        return
    table = []
    for i in a:
        for j in b:
            table.append(paths(g, [(i, j)]))
    table.append(paths(g, [tuple(a), tuple(b)]))
    table.append(paths(g, list(zip(a, b))))
    table.append(paths(g, list(zip(a, b[::-1]))))
    if not all(table):
        return
    for v in sorted(g):
        p = paths(shrink(g, [v]), [tuple(b if v in plus else a)])
        if not p:
            return
        table.append(p)
    return {"edges": edge(g), "ports": [a, b], "routes": table}


def compact(g, a, b):
    f = {x: i for i, x in enumerate(sorted(g))}
    return (
        adj(len(g), [(f[x], f[y]) for x, y in edge(g)]),
        [f[x] for x in a],
        [f[x] for x in b],
    )


if __name__ == "__main__":
    res = {}
    for n in (28, 30, 32, 34):
        for g, a, b, source in find_bag(n):
            h = routes(*compact(g, a, b))
            if h:
                print(
                    "bag",
                    n,
                    "source",
                    source,
                    "succeeded",
                    len(h["routes"]),
                    flush=True,
                )
                res[n] = h
                break
        else:
            print("failed", n, flush=True)
    Path("bags.json").write_text(json.dumps(res, separators=(",", ":")) + "\n")
