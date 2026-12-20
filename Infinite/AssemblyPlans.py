"""Find one external edge set, pairing choice and connected order per deletion."""
from itertools import product
from pathlib import Path

trees = [0,2,4,5,7,9,12,13,15,16,17,18]
pairs = [(1,6),(3,8),(10,11),(14,19)]
wiring = [(0,16),(0,2),(0,20),(12,3),(13,9),(1,2),(1,4),(1,5),
          (17,4),(2,3),(3,18),(14,4),(15,11),(19,5),(5,23),(21,8),
          (22,6),(6,10),(6,26),(7,8),(7,10),(7,11),(25,8),(24,9),(9,10),(11,27)]
def project(a):
    return trees[a] if a<12 else pairs[(a-12)//4][a%4//2]
seed = [(project(a),project(b)) for a,b in wiring] + pairs
def choose(d):
    adj = [set() for _ in range(20)]
    for a,b in seed:
        adj[a].add(b); adj[b].add(a)
    def match(free):
        if not free:
            yield set()
            return
        x=min(free)
        for y in sorted(adj[x]&free):
            for t in match(free-{x,y}):
                yield t|{(x,y)}
    for no in match(set(range(20))-{d}-adj[d]):
        edges = [e for e in wiring if (p:=tuple(map(project,e))) not in no and d not in p]
        live=set(sum((list(e) for e in edges),[]))
        opts=[]
        for i in range(4):
            pp=[k for k in range(4) if 12+4*i+k in live]
            if len(pp)==4:opts.append([[(0,1),(2,3)],[(0,2),(1,3)]])
            elif len(pp)==2:opts.append([[tuple(pp)]])
            else:raise ValueError(pp)
        for calls in product(*opts):
            joins=[(12+4*i+a,12+4*i+b)for i,ps in enumerate(calls) for a,b in ps]
            trace=[min(live)]
            while True:
                x=trace[-1]
                choices=[a+b-x for a,b in edges+joins if x in (a,b) and a+b-x not in trace]
                if not choices:break
                trace.append(min(choices))
            if len(trace)==len(live):return edges,calls,trace
    raise ValueError(d)
def node(x):
    return 'tree '+str(x) if x<12 else f'pin {(x-12)//4} {x%4}'
def show(d):
    es,ps,trace=choose(d)
    select=sum(1<<wiring.index(e) for e in es)
    print(f'  ⟨{select}, {list(ps)},')
    print('   ['+', '.join(map(node,trace))+']⟩'+(',' if d<19 else ']'))
if __name__=='__main__':
    print('import AssemblyPlanDef\nnamespace Cubic.Assembly\nopen Node\nset_option maxHeartbeats 5000000\nset_option maxRecDepth 16000')
    print('def cases20 : List Plan := [')
    for d in range(20):show(d)
    print('''
def plan (d : Nat) : Plan := cases20[d]?.getD ⟨0,[],[]⟩
theorem plan_checked (d : Nat) (hd : d < 20) : (plan d).correct d = true := by
  have all : (List.range 20).all (fun j => (plan j).correct j) = true := by decide +kernel
  exact List.all_eq_true.mp all d (List.mem_range.mpr hd)
end Cubic.Assembly''')
