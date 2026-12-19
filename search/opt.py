"""Enumerate minimum expansion sets for the original 24-vertex example."""

from pathlib import Path
from itertools import combinations
from build import adj, edge, g6, shrink


def component_sizes(c):
    seen = set()
    for x in c:
        if x not in seen:
            p, q = 0, [x]
            seen.add(x)
            while q:
                v = q.pop()
                p += 1
                for i in c[v] - seen:
                    seen.add(i)
                    q.append(i)
            yield p


def factors(g, taken=()):
    """Generate perfect matchings of the induced graph."""
    if not g:
        yield tuple(taken)
        return
    v = min(g, key=lambda x: len(g[x]))
    for u in g[v]:
        yield from factors(shrink(g, [v, u]), taken + (tuple(sorted((u, v))),))


def small(g):
    """Enumerate a family containing every chordless cycle shorter than eight."""

    def go(path):
        a = path[-1]
        if len(path) >= 3 and path[0] in g[a]:
            yield frozenset(path)
        elif len(path) < 7:
            for v in g[a] - set(path):
                if v > path[0]:
                    yield from go(path + [v])

    return set(k for x in g for k in go([x]))


def optimal(g):
    cycles = small(g)
    allf = set(edge(g))
    factors2 = []
    for m in factors(g):
        h = adj(len(g), allf - set(m))
        k = len(list(component_sizes(h)))
        if k == 1:
            return
        factors2.append((m, h))

    def conn(h, F):
        a = {x: set(ns) for x, ns in h.items()}
        for i, j in F:
            a[i].add(j)
            a[j].add(i)
        return len(list(component_sizes(a))) == 1

    good = set(e for e in allf if all(not conn(h, [e]) for m, h in factors2 if e in m))
    for k in range(1, 8):
        print("k", k, "good", good)
        sols = []
        for F in combinations(sorted(good), k):
            covered = {v for p in F for v in p}
            if len(covered) != 2 * k or any(not (cyc & covered) for cyc in cycles):
                continue
            if any(conn(h, F) for m, h in factors2):
                continue
            sols.append(F)
        if sols:
            return sols


if __name__ == "__main__":
    c = g6(Path("data/h24.g6").read_text().strip())
    print(optimal(c))
