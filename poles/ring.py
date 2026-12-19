"""Deterministic finite sanity check for ring.md. Python 3.10+, no dependencies."""
from itertools import combinations
from collections import deque
from random import Random

m = 8
period = 24
layers = 4 * period
size = 2 * m * layers
I = range(m)
rng = Random(28122026)


def matching():
    while True:
        p = rng.sample(I, m)
        if all((p[i] - p[i-1]) % m not in (1, m-1) for i in I):
            return p


pi = [matching() for _ in range(period)] * 4


def L(t, i):
    return (t % layers * m + i % m) * 2


def R(t, i):
    return L(t, i)+1


def edge(u, v):
    return (min(u,v),max(u,v))


cycle = [{edge(R(t,i),L(t,i+d)) for d in (0,1) for i in I} for t in range(layers)]
links = [{edge(L(t,i),R(t+1,pi[t][i])) for i in I} for t in range(layers)]
full = set().union(*cycle,*links)
allv = set(range(size))


def girth():
    adj = [[] for _ in allv]
    for a,b in full:
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(a)==3 for a in adj)
    g = 2*m
    for x in allv:
        dist = {x:0}
        qu = deque([(x,None)])
        while qu:
            u,p = qu.popleft()
            if dist[u] >= g//2:
                continue
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u]+1
                    qu.append((v,u))
                elif v != p:
                    g = min(g,dist[u]+1+dist[v])
    return g


def covers(edges, holes=(), split=None):
    assert edges <= full
    adj = [[] for _ in allv]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(adj[v]) == (0 if v in holes else 2) for v in allv)
    remaining = allv.difference(holes)
    components = []
    while remaining:
        prev = None
        start = u = next(iter(remaining))
        used = set()
        while u in remaining:
            remaining.remove(u)
            used.add(u)
            a,b = adj[u]
            prev,u = u,(a if a!=prev else b)
        assert u == start
        components.append(used)
    if split:
        return len(components) == 2 and ((split[0] in components[0]) != (split[1] in components[0]))
    return len(components)==1


def transmit(t,state,d):
    # A path starting at R_i ends at the cut immediately following (d=0)
    # or preceding (d=1) that slot in cyclic order.
    A,a = state
    shift = [pi[t%layers][(i+d)%m] for i in A]
    return tuple(sorted(shift)),shift[(A.index(a)+1-2*d)%len(A)]


back = {}
reach = {}


def mixing():
    for k in (1,2,3):
        states = [(A,a) for A in combinations(I,k) for a in A]
        pred = {s:1<<i for i,s in enumerate(states)}
        reach[k] = [pred]
        for t in range(period):
            nxt = {s:0 for s in states}
            for s,bits in pred.items():
                for d in (0,1):
                    out = transmit(t,s,d)
                    back[t,d,out] = s
                    nxt[out] |= bits
            pred = nxt
            reach[k].append(pred)
        assert all(b.bit_count()==len(states) for b in pred.values())
        print(f"All {len(states)**2} marked {k}-slot transitions through one period verified")


def strip(t0,length,A,flags):
    assert length == len(flags)
    A = tuple(sorted(A))
    edges = set()
    for j in range(length+1):
        t = (t0+j)%layers
        edges.update(edge(L(t,i), R(t+1,pi[t][i])) for i in A)
        A = tuple(sorted(pi[t][i] for i in A))
        if j < length:
            d = flags[j]
            edges.update(cycle[(t+1)%layers] - {edge(R(t+1,i),L(t+1,i+d)) for i in A})
            A = tuple(sorted((i+d)%m for i in A))
    return A,edges


def route(t,length,A,a,B,b):
    # Use one complete marked routing period, with fixed uniform cuts elsewhere.
    source = tuple(sorted(pi[t][i] for i in A)),pi[t][a]
    target = tuple(sorted(B)),b
    start = (-t-1)%period
    assert start+period <= length
    for i in range(start):
        source = transmit(t+i+1,source,0)
    for i in reversed(range(start+period,length)):
        target = back[(t+i+1)%period,0,target]
    history = reach[len(A)]
    bit = history[0][source]
    flags = [0]*length
    for i in reversed(range(period)):
        d = int(not (history[i][back[i,0,target]] & bit))
        target = back[i,d,target]
        flags[start+i] = d
    assert target == source
    result,edges = strip(t,length,A,flags)
    assert result == tuple(sorted(B))
    return edges


def close(part,t,length,A,B,holes=(),split=None):
    for b in B:
        if covers(part | route(t,length,A,A[0],B,b),holes,split):
            return
    raise AssertionError((holes,split))


def test(a,i,b,j):
    holes = R(a,i),L(b,j)
    damaged = {e for e in cycle[a]|cycle[b] if not set(e).intersection(holes)}
    if a==b:
        A = [q for q in (i,(i+1)%m) if q!=j]
        B = [q for q in (j,(j-1)%m) if q!=i]
        close(damaged,a,layers-1,A,B,holes)
        return 'same'
    d,f = (b-a)%layers-1,(a-b)%layers-1
    if d >= f:
        for q in I:
            if q in (j,(j-1)%m):
                continue
            (p,),part = strip(b,f,[q],[0]*f)
            if p not in (i,(i+1)%m):
                break
        else:
            raise AssertionError
        damaged.remove(edge(L(a,p),R(a,p)))
        damaged.remove(edge(R(b,q),L(b,q)))
        main = route(a,d,[i,(i+1)%m,p],i,[j,(j-1)%m,q],q)
        assert covers(damaged | part | main, holes)
        return 'long'
    sigma = [strip(a,d,[p],[0]*d)[0][0] for p in I]
    U = {i,(i+1)%m,sigma.index(j),sigma.index((j-1)%m)}
    while len(U)<4:
        U.add(min(set(I)-U))
    V,part = strip(a,d,U,[0]*d)
    P = U - {i,(i+1)%m}
    S = set(V) - {j,(j-1)%m}
    for r in S:
        damaged.remove(edge(R(b,r),L(b,r+1)))
    A = [(r+1)%m for r in S]
    for delta in (0,1):
        small = damaged - {edge(L(a,p),R(a,p-delta)) for p in P}
        B = [(p-delta)%m for p in P]
        for z in B:
            if covers(small | part | route(b,f,A,A[0],B,z),holes):
                return 'short'
    raise AssertionError(holes)


def intact():
    x,y = R(0,0),L(0,0)
    for cuts in ([(2,2)],[(0,1)],[(m-1,0)],[(0,1),(m-1,0)],[(0,0),(2,2)]):
        drop = {edge(R(0,i),L(0,j)) for i,j in cuts}
        close(cycle[0]-drop,0,layers-1,[j for i,j in cuts],[i for i,j in cuts],
              split=(x,y) if edge(x,y) in drop else None)


def pairings():
    # Check by tracing the paths after root removal, with no use of the
    # connectivity oracle for cycle covers.
    x,y = R(0,0),L(0,0)
    a,b,c,d = L(0,1),R(0,-1),R(1,pi[0][0]),L(-1,pi[-1].index(0))
    for i,j,goal in [(0,0,{(a,b),(c,d)}),(2,3,{(a,c),(b,d)}),(2,2,{(a,d),(b,c)})]:
        part = {e for e in cycle[0] if not set(e).intersection((x,y))}
        part.discard(edge(R(0,i),L(0,j)))
        links = route(0,layers-1,sorted({0,j}),0,sorted({0,i}),i)
        part.update(e for e in links if not set(e).intersection((x,y)))
        assert part<=full
        adj = [[] for _ in allv]
        for u,v in part:
            adj[u].append(v)
            adj[v].append(u)
        assert all(len(adj[v]) == (0 if v in (x,y) else 1 if v in (a,b,c,d) else 2) for v in allv)
        todo = allv-{x,y}
        for s,t in goal:
            u = s
            while u!=t:
                todo.remove(u)
                (u,) = set(adj[u]) & todo
            todo.remove(t)
        assert not todo


if __name__=='__main__':
    from collections import Counter
    print(f"{size} vertices, {len(full)} edges, girth {girth()}")
    mixing()
    intact()
    print("All four root-edge traversals and a separated two-cycle cover verified")
    pairings()
    print("All three pairings verified")
    tests = Counter(test(a,i,b,j) for t in range(layers) for p in I
                    for a,i,b,j in [(0,0,t,p),(t,p,0,0)])
    print("Root-pair deletion tests",dict(tests))
