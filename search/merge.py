"""Identify two pairs in each of the selected quadrangles and test the result."""

from pathlib import Path
from build import edge, g6, paths, shrink
from opt import component_sizes, factors


def merge(c, mapping):
    mp = {x: mapping.get(x, x) for x in c}
    vertices = sorted(set(mp.values()))
    h = {v: set() for v in vertices}
    for i, j in edge(c):
        a, b = mp[i], mp[j]
        if a != b:
            h[a].add(b)
            h[b].add(a)
    assert all(len(n) == 3 for n in h.values())
    return h


def hh(c, F):
    print("core", edge(c))
    for d in [None, *list(c)]:
        h = shrink(c, [d])
        for m in factors(shrink(h, c.get(d, set()))):
            t = {
                i: {
                    j
                    for j in ne
                    if tuple(sorted((i, j))) not in m or tuple(sorted((i, j))) in F
                }
                for i, ne in h.items()
            }
            if len(list(component_sizes(t))) == 1:
                if d is None:
                    print("full counterexample!", m)
                break
        else:
            if d is not None:
                print("bad deletion", d)
    print("plain good", sum(bool(paths(shrink(c, [d]), [])) for d in c), len(c))


if __name__ == "__main__":
    c = g6(Path("data/h24.g6").read_text().strip())
    F = [(1, 6), (3, 8), (10, 11), (14, 19), (20, 21), (22, 23)]
    hh(c, F)
    hh(merge(c, {20: 3, 21: 8}), F)
    hh(merge(c, {20: 3, 21: 8, 23: 14, 22: 19}), F)
