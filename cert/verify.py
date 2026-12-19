#!/usr/bin/env python3
"""Independent, standard-library checker. See README.md for proof semantics."""
import sys
from collections import deque


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def obstruction(edges, labels):
    """Check a balanced bipartite-bag quotient, then enumerate its perfect matchings."""
    from collections import Counter

    n = len(set(labels))
    require(set(labels) == set(range(n)), "invalid seed vertex labels")
    size = Counter(labels)
    copies = Counter(tuple(sorted((labels[x], labels[y]))) for x, y in edges)
    require(all(a != b for a,b in copies), "edge within a color class")
    expanded = set()
    for (a,b), k in copies.items():
        if k > 1:
            require(size[a] == size[b] and k == 3*size[a]-2,
                    "bag does not have two external edges on each side")
            expanded.add((a,b))
    require(n >= 4 and sorted(t for p in expanded for t in p) ==
            sorted(t for t in size if size[t]>1), "not a matching of bags")
    adj = [set() for _ in range(n)]
    for a,b in copies:
        adj[a].add(b)
        adj[b].add(a)
    require(all(len(nb)==3 for nb in adj), "seed is not cubic")
    # A spanning cycle must cross each bag. Its numbers of external incidences
    # on the two sides are equal by degree summation, hence either 1+1 or 2+2.
    # In the first case insert the corresponding matching edge. In the second
    # case omit it. This gives a seed 2-factor which connects after merging
    # each matched pair. Enumerate all 2-factors as complements of matchings.
    def enumerate_factors(free, omitted):
        if not free:
            selected = (set(copies)-omitted) | expanded
            seen = {0}
            while True:
                before = len(seen)
                for a,b in selected:
                    if a in seen or b in seen:
                        seen.update((a,b))
                if len(seen) == before:
                    break
            require(len(seen) < n, f"connected merged factor, omitted {omitted}")
            return 1
        v = min(free)
        return sum(enumerate_factors(free-{v,w}, omitted|{(v,w)}) for w in adj[v] & free)
    total = enumerate_factors(set(range(n)), set())
    return f"{total} seed 2-factors on {n} vertices, {len(expanded)} expanded edges"


def verify(graph, proof, target=8, labels=None):
    edges = [tuple(map(int, line.split())) for line in graph if line.strip()]
    n, rem = divmod(2*len(edges), 3)
    require(rem == 0 and n >= 4, "invalid edge count")
    adj = [dict() for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        require(0 <= a < n and 0 <= b < n and a != b, "invalid endpoints")
        require(b not in adj[a], "repeated edge")
        adj[a][b] = adj[b][a] = i
    require(all(len(x) == 3 for x in adj), "noncubic")

    # Each shortest path in G - e joining the endpoints of e closes a cycle.
    shortest = None
    for i, (a, b) in enumerate(edges):
        queue, parent = [a], {a: None}
        for v in queue:
            if v == b:
                path = []
                while v is not None:
                    path.append(v)
                    v = parent[v]
                if shortest is None or len(path) < len(shortest):
                    shortest = path
                break
            for w, j in adj[v].items():
                if j != i and w not in parent:
                    queue.append(w)
                    parent[w] = v
    require(shortest is not None and len(shortest) == target, f"girth differs, cycle {shortest}")

    vertices = set(range(n))
    for v in range(n):
        path = list(map(int, proof.readline().split()))
        require(len(path) == n-1 and set(path) == vertices-{v}, f"wrong vertices for deletion {v}")
        require(all(path[i-1] in adj[x] for i, x in enumerate(path)), f"bad cycle for deletion {v}")

    if labels is not None:
        require(len(labels) == n, "wrong number of seed labels")
        require(not proof.read().strip(), "trailing data")
        return n, shortest, obstruction(edges, labels)

    # A leaf must be infeasible by forced degrees or by disconnection.
    def contradiction(state):
        q = deque(range(n))
        while q:
            v = q.popleft()
            incident = adj[v].values()
            count = [state[i] for i in incident]
            active = count.count(1)
            needed = 2-active
            free = count.count(0)
            if needed < 0 or needed > free:
                return True
            if free and needed in (0, free):
                for w, i in adj[v].items():
                    if state[i] == 0:
                        state[i] = 1 if needed else 2
                        q.append(w)
        reach = {0}
        todo = [0]
        for v in todo:
            for w, i in adj[v].items():
                if state[i] != 2 and w not in reach:
                    reach.add(w)
                    todo.append(w)
        return len(reach) < n

    # Binary preorder tree, 1-based edge number or 0 at a contradiction.
    pending = [bytearray(len(edges))]
    leaves = 0
    for line in proof:
        for token in line.split():
            b = int(token)
            require(pending and 0 <= b <= len(edges), "extra or invalid proof token")
            state = pending.pop()
            if b == 0:
                require(contradiction(state), f"open leaf {leaves}")
                leaves += 1
            else:
                require(state[b-1] == 0, "repeated split")
                other = state.copy()
                state[b-1] = 2
                other[b-1] = 1
                pending.extend([other, state])
    require(not pending, "unfinished proof tree")
    return n, shortest, f"{leaves} contradiction leaves"


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4, 5):
        sys.exit("Usage: python3 verify.py graph.edges graph.cert [exact_girth=8 [bag.labels]]")
    labels = None
    if len(sys.argv) == 5:
        with open(sys.argv[4]) as file:
            labels = list(map(int, file.read().split()))
    with open(sys.argv[1]) as graph, open(sys.argv[2]) as proof:
        n, cycle, summary = verify(graph, proof, int(sys.argv[3]) if len(sys.argv)>=4 else 8, labels)
    print(f"OK simple cubic hypohamiltonian, order {n}, girth {len(cycle)}, "
          f"shortest cycle {cycle}, checked {n} deletions and {summary}")
