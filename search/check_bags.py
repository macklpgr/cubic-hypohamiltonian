"""Check the four finite 4-poles, separately from the search. Python standard library."""

from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        require(
            0 <= a < n and 0 <= b < n and a != b and a not in adj[b], "ill-formed edge"
        )
        adj[a].add(b)
        adj[b].add(a)
    return adj


def distances(adj, a):
    dist = {a: 0}
    todo = [a]
    for u in todo:
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                todo.append(v)
    return dist


def girth(adj):
    # A shortest cycle is detected from any root on it.
    best = len(adj) + 1
    for root in range(len(adj)):
        dist = {root: 0}
        parent = {root: None}
        queue = [root]
        for v in queue:
            if 2 * dist[v] >= best:
                break
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    parent[w] = v
                    queue.append(w)
                elif w != parent[v]:
                    best = min(best, dist[v] + 1 + dist[w])
    return best


def check(n, record):
    adj = graph(n, record["edges"])
    vertices = set(range(n))
    (a, b), (c, d) = record["ports"]
    ports = [a, b, c, d]
    require(len(set(ports)) == 4 and set(ports) <= vertices, "ports")
    require(
        all(len(neighbors) == 3 - int(v in ports) for v, neighbors in enumerate(adj)),
        "degree",
    )
    dist = distances(adj, a)
    require(set(dist) == vertices, "connectivity")
    plus = {x for x in vertices if dist[x] % 2 == 0}
    require(2 * len(plus) == n and plus.intersection(ports) == {a, b}, "signs")
    require(
        all((v in plus) != (w in plus) for v in vertices for w in adj[v]),
        "bipartiteness",
    )
    require(girth(adj) == 8, "girth")
    matrix = [[distances(adj, v)[w] for w in ports] for v in ports]
    require(
        all(i == j or matrix[i][j] >= 3 for i in range(4) for j in range(4)),
        "port distance",
    )
    require(matrix[0][2] >= 4 and matrix[1][3] >= 4, "same-center contacts")
    if n != 30:
        require(
            all(i == j or matrix[i][j] >= 5 for i in range(4) for j in range(4)),
            "growth distances",
        )
    require(
        any(u not in ports and w not in ports for u in vertices for w in adj[u]),
        "internal edge",
    )

    demands = [[(i, j)] for i in (a, b) for j in (c, d)]
    demands.extend([[(a, b), (c, d)], [(a, c), (b, d)], [(a, d), (b, c)]])
    demands.extend([[(c, d) if v in plus else (a, b)] for v in range(n)])
    require(len(record["routes"]) == len(demands), "route count")
    for t, (cover, demand) in enumerate(zip(record["routes"], demands)):
        require(len(cover) == len(demand), "path count")
        used = set()
        for path, (x, y) in zip(cover, demand):
            require((path[0], path[-1]) == (x, y), "path ends")
            for i, v in enumerate(path):
                require(v in vertices and v not in used, "path disjointness")
                require(i == 0 or v in adj[path[i - 1]], "missing edge")
                used.add(v)
        require(used == vertices - {t - 7}, "coverage")
    print(f"P{n}: {len(demands)} covers checked, girth 8, distances {matrix}")


def assembled(bags, sizes):
    core = [
        tuple(map(int, line.split()))
        for line in (HERE / "q124.core").read_text().splitlines()
    ]
    match = [(1, 6), (3, 8), (10, 11), (14, 19)]
    # Neighbour labels in Figure 1, in port order within each colour.
    at = {
        1: (5, 16),
        6: (7, 18),  # B0
        3: (0, 7),
        8: (5, 9),  # D0
        10: (0, 15),
        11: (12, 9),  # B1
        14: (16, 15),
        19: (12, 18),  # D1
    }
    ordinary = sorted(set(range(20)) - {x for p in match for x in p})
    adj = graph(20, core)
    out = []
    off = len(ordinary)
    attach = {(x, y): i for i, x in enumerate(ordinary) for y in adj[x]}
    for (u, v), n in zip(match, sizes):
        bag = bags[n]
        out.extend((off + i, off + j) for i, j in bag["edges"])
        for x, y, ports in [(u, v, bag["ports"][0]), (v, u, bag["ports"][1])]:
            neighbors = at[x]
            require(set(neighbors) == adj[x] - {y}, "port labels")
            for j, k in zip(neighbors, ports):
                attach[x, j] = off + k
        off += n
    out.extend((attach[x, y], attach[y, x]) for x, y in core if (x, y) not in match)
    h = graph(off, out)
    require(all(len(ns) == 3 for ns in h), "assembly degrees")
    require(girth(h) == 8, "assembly girth")
    return off


if __name__ == "__main__":
    bags = {int(k): v for k, v in json.loads((HERE / "bags.json").read_text()).items()}
    require(set(bags) == {28, 30, 32, 34}, "catalogue sizes")
    for n, b in bags.items():
        check(n, b)
    orders = {assembled(bags, sizes) for sizes in product(bags, repeat=4)}
    require(orders == set(range(124, 150, 2)), "base orders")
    print("All 256 assemblies are simple cubic of girth eight. Orders", sorted(orders))
