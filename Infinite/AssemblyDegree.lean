import AssemblyCore

namespace Cubic.Assembly
open List Node

variable {V : Port → Type}
variable (P : ∀ i : Port, Piece (V i))

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem repack (R : Edges Node) (L : ∀ i : Port, Edges (V i)) :
    (join P R L).flatMap ends =
      (R.flatMap ends).map (glue P) ++
      ports.flatMap (fun i => ((L i).flatMap ends).map (inside i)) := by
  unfold join
  rw [flatMap_append, flatMap_map, map_flatMap]
  congr 1
  induction ports with
  | nil => rfl
  | cons i t ih =>
    rw [flatMap_cons, flatMap_cons, flatMap_append, ih, flatMap_map, map_flatMap]
    rfl

theorem inBundle (R : List Tree) (U : ∀ i : Port, List (V i)) (i : Port) (v : V i) :
    inside i v ∈ bundle R U ↔ v ∈ U i := by
  unfold bundle
  simp only [mem_append,mem_flatMap,mem_map,root,inside, Sum.inr.injEq]
  constructor
  · rintro (⟨_,_,h⟩|⟨j,_,x,hx,h⟩)
    · contradiction
    · cases h; exact hx
  · intro hv; exact .inr ⟨i,allPorts i,v,hv,rfl⟩

theorem rootBundle (R : List Tree) (U : ∀ i : Port, List (V i)) (t : Tree) :
    root t ∈ bundle R U ↔ t ∈ R := by
  simp [bundle,root,inside]

theorem bundleND (R : List Tree) (U : ∀ i : Port, List (V i))
    (r : R.Nodup) (u : ∀ i, (U i).Nodup) : (bundle R U).Nodup := by
  have aux : ∀ ps : List Port, ps.Nodup →
      (ps.flatMap fun i => (U i).map (inside i)).Nodup := by
    intro ps nd
    induction ps with
    | nil => simp
    | cons i ps ih =>
      obtain ⟨a,b⟩ := nodup_cons.mp nd
      rw [flatMap_cons]
      refine nodup_append.mpr ⟨(u i).map ?_,ih b,?_⟩
      · intro x y h; cases h; rfl
      · intro x hx y hy eq
        obtain ⟨v,_,rfl⟩ := mem_map.mp hx
        obtain ⟨j,hj,hy'⟩ := mem_flatMap.mp hy
        obtain ⟨w,_,rfl⟩ := mem_map.mp hy'
        cases eq
        exact a hj
  refine nodup_append.mpr ⟨r.map ?_,aux ports (by decide),?_⟩
  · intro x y h; cases h; rfl
  · intro x hx y hy eq
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,hy'⟩ := mem_flatMap.mp hy
    obtain ⟨w,_,rfl⟩ := mem_map.mp hy'
    contradiction

variable [∀ i, DecidableEq (V i)]

theorem nodesND (valid : ∀ i, (P i).Valid) : (nodes P).Nodup :=
  bundleND trees _ (by decide) (fun i => (valid i).distinct)

theorem nroot (t : Tree) : (nodes P).count (root t) = 1 := by
  unfold nodes bundle
  rw [count_append]
  have a : (trees.map (@root V)).Nodup := Nodup.map (by intro x y h; cases h; rfl) (by decide)
  rw [a.count]
  have b : @root V t ∈ trees.map root := mem_map.mpr ⟨t,allTrees t,rfl⟩
  have c : root t ∉ ports.flatMap fun i => ((P i).vs).map (inside i) := by
    simp [root,inside]
  rw [if_pos b, count_eq_zero.mpr c]

theorem ninside (valid : ∀ i, (P i).Valid) (i : Port) (x : V i) :
    (nodes P).count (inside i x) = (P i).vs.count x := by
  rw [(nodesND P valid).count, (valid i).distinct.count]
  simp [nodes,inBundle]

theorem degRoot (R : Edges Node) (L : ∀ i : Port, Edges (V i)) (t : Tree) :
    deg (join P R L) (root t) = deg R (tree t) := by
  unfold deg
  rw [repack,count_append]
  have h : root t ∉ ports.flatMap (fun i => ((L i).flatMap ends).map (inside i)) := by
    simp [root,inside]
  rw [count_eq_zero.mpr h, Nat.add_zero]
  generalize R.flatMap ends = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [map_cons,count_cons,count_cons,ih]
    cases a <;> simp [glue,root,inside]

theorem external (xs : List Node) (i : Port) (x : V i) :
    (xs.map (glue P)).count (inside i x) = ((xs.filterMap (which i)).map (P i).port).count x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [map_cons,count_cons,ih]
    cases a with
    | tree => simp [which,glue,inside,root]
    | pin j p =>
      by_cases h : j = i
      · subst j; simp [which,glue,inside,count_cons]
      · simp [which,glue,inside,h]

theorem internal (U : ∀ i : Port, List (V i)) (i : Port) (x : V i) :
    (ports.flatMap (fun j => (U j).map (inside j))).count (inside i x) = (U i).count x := by
  have aux : ∀ ps : List Port, ps.Nodup →
      (ps.flatMap (fun j => (U j).map (inside j))).count (inside i x) =
        if i ∈ ps then (U i).count x else 0 := by
    intro ps nd
    induction ps with
    | nil => simp
    | cons j t ih =>
      obtain ⟨a,b⟩ := nodup_cons.mp nd
      rw [flatMap_cons,count_append,ih b]
      by_cases h : j = i
      · subst j
        rw [if_neg a, Nat.add_zero, if_pos (by simp)]
        generalize U i = ys
        induction ys with
        | nil => rfl
        | cons y ys hy =>
          rw [map_cons,count_cons,count_cons,hy]
          simp [inside]
      · have no : inside i x ∉ (U j).map (inside j) := by simp [inside,h]
        rw [count_eq_zero.mpr no]
        simp [Ne.symm h]
  exact (aux ports (by decide)).trans (if_pos (allPorts i))

theorem degInside (R : Edges Node) (L : ∀ i : Port, Edges (V i)) (i : Port) (x : V i) :
    deg (join P R L) (inside i x) =
      deg (L i) x + ((boundary R i).map (P i).port).count x := by
  unfold deg
  rw [repack,count_append,external,internal (fun i => (L i).flatMap ends)]
  exact Nat.add_comm _ _

omit [∀ i, DecidableEq (V i)] in
theorem order :
    (nodes P).length = 12 + (P 0).vs.length + (P 1).vs.length + (P 2).vs.length +
      (P 3).vs.length := by
  simp [nodes,bundle,ports,trees, Nat.add_assoc]; omega

omit [∀ i, DecidableEq (V i)] in
theorem size (R : Edges Node) (L : ∀ i : Port, Edges (V i)) :
    (join P R L).length = R.length + (L 0).length + (L 1).length + (L 2).length +
      (L 3).length := by
  simp [join,ports,Nat.add_assoc]

theorem cubic (valid : ∀ i, (P i).Valid) :
    ∀ v, deg (edges P) v = 3 * (nodes P).count v := by
  rintro (t|⟨i,x⟩)
  · change deg (join P wiring _) (root t) = 3 * (nodes P).count (root t)
    rw [nroot, degRoot, wiring_deg]
  · change deg (join P wiring _) (inside i x) = 3 * (nodes P).count (inside i x)
    rw [ninside P valid, degInside, ((wiring_perm i).map (P i).port).count_eq]
    exact (valid i).cubic x

end Cubic.Assembly
