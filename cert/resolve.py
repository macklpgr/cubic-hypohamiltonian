"""Build a small splitting proof from local degree, port balance, and cut constraints."""
from itertools import product, combinations

def factors(n, edges):
    # Branch on the unique omitted edge at the least unmatched vertex.
    adj = [set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    def rec(rest, matched):
        if not rest:
            yield set(edges)-matched
        else:
            x = min(rest)
            for y in sorted(rest & adj[x]):
                yield from rec(rest-{x,y}, matched|{(x,y)})
    yield from rec(set(range(n)),set())


def data(n):
    root,ext={20:('q124','core'),24:('core','edges')}[n]
    def E(k):
        return set(tuple(map(int,l.split())) for l in open('../search/'+root+'.'+k))
    edges,expanded=E(ext),E('F')
    cuts={}
    for f in factors(n,edges):
        seen={0}
        for _ in range(n):
            for a,b in f|expanded:
                if a in seen or b in seen: seen.update([a,b])
        assert len(seen)<n
        c=tuple(sorted((a,b) for a,b in edges if (a in seen)!=(b in seen)))
        cuts[c] = (seen, cuts.get(c,(None,0))[1]+1)
    return sorted(edges-expanded),sorted(expanded),sorted(cuts.items())


def cnf(arity,fn):
    result=[]
    for size in range(arity+1):
        for idx in combinations(range(arity),size):
            for val in product((0,1),repeat=size):
                a=tuple(zip(idx,val))
                if any(set(c)<=set(a) for c in result):continue
                if not any(fn(x) for x in product((0,1),repeat=arity) if all(x[i]==b for i,b in a)):
                    result.append(a)
    return result

D=cnf(3,lambda x:sum(x)==2)
B=cnf(4,lambda x:sum(x[:2])==sum(x[2:]))

def clauses(n):
    ex,bag,cuts=data(n)
    def inc(a):
        return [i for i,e in enumerate(ex) if a in e]
    for a in range(n):
        if not any(a in p for p in bag):
            yield (f'd{a}',inc(a),D)
    for a,b in bag:
        yield (f'b{a}',inc(a)+inc(b),B)
        yield (f'z{a}',sorted(inc(a)+inc(b)),[tuple((j,0) for j in range(4))])
    for i,(c,_) in enumerate(cuts):
        yield (f'c{i}',[ex.index(e) for e in c],[tuple((j,0)for j in range(len(c)))])

def build(n):
    lst=[]
    for name,ids,cn in clauses(n):
        for i,cl in enumerate(cn):
            label=name+'.2'*i+('.1' if i+1<len(cn) else '')
            lst.append((label,[(ids[k],v) for k,v in cl]))
    return lst

def solve(c,asmt):
    from collections import Counter
    scores=Counter()
    for name,cl in c:
        if any(asmt[x]!=v for x,v in cl if x in asmt):continue
        avail=[x for x,v in cl if x not in asmt]
        if not avail:return (name,cl)
        for x in avail:scores[x]+=10**(10-len(avail))
    x=max(scores,key=scores.get)
    return x,solve(c,asmt|{x:0}),solve(c,asmt|{x:1})
def size(tree):
    if len(tree)==2:return 1
    return size(tree[1])+size(tree[2])
if __name__=='__main__':
    print(D,B)
    for n in (20,24):
        t=solve(build(n),{})
        print(n,size(t))
