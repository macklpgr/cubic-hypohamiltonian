"""Emit a checkable Lean proof, calling no SAT solver or other external tools."""
from resolve import *


def vars_(ids):
    return ' '.join(f'x{k}' for k in ids)


def terms(ids):
    return '[' + ','.join(f'x{k}' for k in ids) + ']'


def clause(c):
    return '(' + ' → '.join(f'x{i} = {("false","true")[v]}' for i,v in c) + ' → False)'


def write_proof(t, depth=0):
    space = ' '*(2*depth+4)
    if len(t)==2:
        name,cl=t
        return space + '(' + name + ' ' + ' '.join(f'h{i}' for i,_ in cl) + ')'
    i,left,right=t
    return (space + f'(bisect x{i} (fun h{i} =>\n' + write_proof(left,depth+1) +
        f') (fun h{i} =>\n' + write_proof(right,depth+1) + '))')


def make(n):
    ex,bag,cuts=data(n)
    labels=vars_(range(len(ex)))
    print('import Projection\nnamespace Bag\nset_option maxRecDepth 8000\nset_option maxHeartbeats 6000000\nset_option synthInstance.maxSize 4096')
    print('private theorem bisect (x : Bool) (l : x = false → False) (r : x = true → False) : False := by')
    print('  cases x\n  · exact l rfl\n  · exact r rfl\n')
    for arity,cn,cond in [(3,D,'[x0,x1,x2].count true = 2'),
                           (4,B, '[x0,x1].count true = [x2,x3].count true')]:
        print(f'private theorem local{arity} : ∀ {vars_(range(arity))} : Bool,')
        print(f'    {cond} →')
        print('    '+' ∧\n    '.join(clause(c) for c in cn)+' := by decide\n')
    for k in sorted({len(c) for c,_ in cuts}):
        print(f'private theorem cut{k} : ∀ {vars_(range(k))} : Bool,')
        print(f'    {terms(range(k))}.contains true = true →')
        print('    '+clause(list(zip(range(k),[0]*k)))+' := by\n  intros\n  subst_vars\n  contradiction\n')
    print(f'def pairs{n} : List Pair := {bag}')
    print(f'def outside{n} ({labels} : Bool) : List Marked := [')
    print('  '+',\n  '.join(f'(({a},{b}), x{i})' for i,(a,b) in enumerate(ex))+']\n')
    print(f'private theorem impossible ({labels} : Bool)\n    (g : Necessary {n} pairs{n} (outside{n} {labels})) : False := by')
    for name,ids,cn in clauses(n):
        a=int(name[1:])
        if name.startswith('d'):
            print(f'  have {name} := local3 {vars_(ids)} (g.single {a} (by decide) (by decide))')
        elif name.startswith('b'):
            b=next(y for x,y in bag if x==a)
            print(f'  have {name} := local4 {vars_(ids)} (g.balance ({a},{b}) (by decide) (by decide))')
        elif name.startswith('z'):
            b=next(y for x,y in bag if x==a)
            print(f'  have {name} := cut4 {vars_(ids)}')
            print(f'    (g.cut [{a},{b}] {a} (by decide) 0 (by decide) (by decide) (by decide))')
        else:
            S=cuts[a][1][0]
            j=min(set(range(n))-S)
            print(f'  have {name} := cut{len(ids)} {vars_(ids)}')
            print(f'    (g.cut {sorted(S)} 0 (by decide) {j} (by decide) (by decide) (by decide))')
    print('  exact')
    print(write_proof(solve(build(n),{})))
    print(f'\ntheorem obstruction{n} {{V : Type}} (vs : List V) (lab : V → Nat)')
    print(f'    (C : List (V × V)) (I : List Pair) ({labels} : Bool) :')
    print(f'    ¬ Realizes {n} pairs{n} (outside{n} {labels}) vs lab C I := by')
    print(f'  intro h\n  exact impossible {labels} (project h (by decide))\n')
    print(f'#print axioms obstruction{n}\nend Bag')

if __name__=='__main__':
    import sys
    make(int(sys.argv[1]))
