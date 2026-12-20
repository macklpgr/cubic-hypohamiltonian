"""Check the manuscript's incidence description, labels and path covers from scratch."""
import json
from itertools import combinations
from pathlib import Path

S = Path(__file__).resolve().parents[1] / "search"


def check(test, msg):
    if not test:
        raise ValueError(msg)


def edge(u, v):
    return (min(u, v), max(u, v))


def lines(file):
    return [tuple(map(int, r.split())) for r in (S / file).read_text().splitlines()]


def main():
    pairs = list(combinations(range(6), 2))
    triples = [
        t
        for t in combinations(range(15), 3)
        if len(set().union(*(pairs[i] for i in t))) == 6
    ]
    check(triples[0] == (0, 9, 14), "root")
    names = [v for v in range(30) if v not in (0, 15)]
    E = {
        (names.index(i), names.index(j))
        for j, t in enumerate(triples, 15)
        for i in t
        if i and j > 15
    }
    check(len(E) == 40, "edge count")
    catalog = json.loads((S / "bags.json").read_text())["28"]
    p = [
        13,
        8,
        15,
        14,
        16,
        19,
        24,
        27,
        11,
        10,
        12,
        9,
        0,
        5,
        4,
        1,
        7,
        2,
        3,
        6,
        18,
        25,
        23,
        20,
        17,
        22,
        26,
        21,
    ]
    check(
        sorted(p) == list(range(28))
        and {edge(p[i], p[j]) for i, j in catalog["edges"]} == E,
        "catalogue isomorphism",
    )
    (a, b), (c, d) = ([p[i] for i in col] for col in catalog["ports"])
    check({a, b} == {8, 13} and {c, d} == {14, 15}, "ports")
    demands = [[(i, j)] for i in (a, b) for j in (c, d)]
    demands.extend([[(a, b), (c, d)], [(a, c), (b, d)], [(a, d), (b, c)]])
    demands.extend([[(c, d) if v < 14 else (a, b)] for v in p])
    check(len(catalog["routes"]) == len(demands) == 35, "cover count")
    for k, (routes, task) in enumerate(zip(catalog["routes"], demands)):
        paths = [[p[x] for x in path] for path in routes]
        check([(path[0], path[-1]) for path in paths] == task, "ends")
        check(
            all(edge(x, y) in E for path in paths for x, y in zip(path, path[1:])),
            "nonedge",
        )
        check(
            sorted(sum(paths, []))
            == sorted(set(p) - ({p[k - 7]} if k >= 7 else set())),
            "wrong vertices",
        )
    cyc = [16, 13, 19, 1, 20, 6, 17, 0]
    check(
        len(set(cyc)) == 8
        and all(edge(x, y) in E for x, y in zip(cyc, cyc[1:] + cyc[:1])),
        "octagon",
    )
    actual = set(lines("q124.edges"))
    labels = [x for (x,) in lines("q124.labels")]
    D = [(3, 8), (14, 19)]
    B = [(1, 6), (10, 11)]
    inside = set()
    for i, (u, v) in enumerate((B[0], D[0], B[1], D[1])):
        base = 12 + 28 * i
        check(labels[base : base + 28] == [v] * 14 + [u] * 14, "colours")
        inside.update((x + base, y + base) for x, y in E)
    check(inside <= actual and len(actual) == 186, "pieces")
    projected = [edge(labels[u], labels[v]) for u, v in actual - inside]
    expected = []
    for h, (centres, leaves) in enumerate(
        [((4, 2), [5, 0, 7, 9]), ((17, 13), [16, 12, 18, 15])]
    ):
        expected.append(edge(*centres))
        for k, w in enumerate(leaves):
            r, c = divmod(k, 2)
            expected += [
                edge(w, t)
                for t in (centres[r], D[h][r ^ c ^ (1 - h)], B[c][r ^ (h * c)])
            ]
    check(sorted(expected) == sorted(projected), "attachment pattern")
    print(
        "OK incidence piece, 35 covers, octagon, four copies and all 26 external edges in Figure 1"
    )


if __name__ == "__main__":
    main()
