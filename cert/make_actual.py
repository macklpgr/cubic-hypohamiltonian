"""Orient all q124 edges by the labels of their endpoints and expose them in Lean."""
from pathlib import Path

source = Path('../search')
labels = list(map(int, (source/'q124.labels').read_text().split()))
edges = [tuple(map(int,s.split())) for s in (source/'q124.edges').read_text().splitlines()]
bags = {tuple(map(int,s.split())) for s in (source/'q124.F').read_text().splitlines()}
def label(p):
    return tuple(labels[i] for i in p)
ordered = sorted([tuple(sorted(p, key=labels.__getitem__)) for p in edges], key=label)
ext = [p for p in ordered if label(p) not in bags]
inside = [p for p in ordered if label(p) in bags]
assert len(ext)==26 and len(inside)==160

def display(pairs):
    return '[\n  '+',\n  '.join(', '.join(f'({a},{b})' for a,b in pairs[i:i+7])
            for i in range(0,len(pairs),7))+']'
print('''import Seed20
namespace Bag
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

-- Orientations put smaller labels first. The lists are sorted by label pair.
def ext124 : List Pair := '''+display(ext)+'''
def inside124 : List Pair := '''+display(inside)+'''
def edges124 : List Pair := ext124 ++ inside124

def adj124 (x : Nat) : List Nat :=
  edges124.filterMap (fun (a,b) => if a == x then some b else if b == x then some a else none)

def label124 (x : Nat) : Nat :=
  if x < 12 then [0,2,4,5,7,9,12,13,15,16,17,18][x]?.getD 0
  else [6,1,8,3,11,10,19,14][(x-12)/14]?.getD 0

def collapse (e : Pair) : Pair := (label124 e.1, label124 e.2)
def tag (pick : Pair → Bool) (e : Pair) : Marked := (collapse e, pick e)

private theorem forget (pick : Pair → Bool) (L : List Pair) :
    live (L.map (tag pick)) = (L.filter pick).map collapse := by
  induction L with
  | nil => rfl
  | cons e es ih =>
    unfold live tag at *
    cases h : pick e <;> simp [h, ih]

private theorem valid :
    (∀ i ∈ List.range 20, i ∈ (List.range 124).map label124) ∧
    (∀ i ∈ List.range 20, pairs20.any (incident i) = false →
        ((List.range 124).map label124).count i = 1) ∧
    (∀ p ∈ pairs20, ((List.range 124).map label124).count p.1 =
                   ((List.range 124).map label124).count p.2) ∧
    (∀ e ∈ ext124, (collapse e).1 ≠ (collapse e).2) ∧
    (∀ e ∈ inside124, collapse e ∈ pairs20) := by decide +kernel

-- A Hamilton cycle would give a subset of edges with each vertex appearing
-- twice among its endpoints and an edge across every nonconstant cut.
theorem nonHamiltonian124 (pick : Pair → Bool)
    (twice : ((edges124.filter pick).flatMap ends).Perm (List.range 124 ++ List.range 124))
    (conn : ∀ f : Nat → Bool, ∀ u ∈ List.range 124, ∀ v ∈ List.range 124, f u ≠ f v →
      ∃ e ∈ edges124.filter pick, f e.1 ≠ f e.2) : False := by
  have h : ext124.map (tag pick) = outside20
      '''+'\n      '.join(' '.join(f'(pick ({a},{b}))' for a,b in ext[i:i+5]) for i in range(0,len(ext),5))+''' := by rfl
  have hfalse : ¬ Realizes 20 pairs20 (ext124.map (tag pick))
      (List.range 124) label124 (edges124.filter pick)
      ((inside124.filter pick).map collapse) := by
    rw [h]
    apply obstruction20
  obtain ⟨cov,one,balanced,noLoops,good⟩ := valid
  apply hfalse
  refine ⟨(fun i hi => cov i (List.mem_range.mpr hi)),
          (fun i hi => one i (List.mem_range.mpr hi)), balanced, ?_, ?_, ?_, twice, conn⟩
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact noLoops e he
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact good e (List.mem_filter.mp he).1
  · rw [forget]
    unfold edges124
    rw [List.filter_append, List.map_append]
    rfl

#print axioms nonHamiltonian124
end Bag''')
