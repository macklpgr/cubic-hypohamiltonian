import AssemblyDeletion
import Seed20
namespace Cubic.Assembly
open List Node

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def mark (R : Edges Node) : List Bag.Marked :=
  wiring.map (fun e => (liftE label e, R.contains e))

theorem choose_subset {R W : Edges Node} (h : R <+ W) (n : W.Nodup) :
    W.filter R.contains = R := by
  induction h with
  | slnil => rfl
  | @cons _ l e sub ih =>
    have a := nodup_cons.mp n
    have ne : e ∉ _ := fun hm => a.1 (sub.subset hm)
    simp [ne,ih a.2]
  | @cons₂ l r e sub ih =>
    have a := nodup_cons.mp n
    have eq : r.filter (e::l).contains = r.filter l.contains := by
      apply List.filter_congr
      intro x hx
      have ne : x ≠ e := by intro ee; exact a.1 (ee ▸ hx)
      simp [ne]
    simp [eq,ih a.2]

theorem unmark {R : Edges Node} (hs : R <+ wiring) :
    Bag.live (mark R) = R.map (liftE label) := by
  unfold mark Bag.live
  rw [List.filter_map,List.map_map]
  change (wiring.filter R.contains).map (liftE label) = _
  rw [choose_subset hs wiring_nd]

theorem increasing : ∀ e ∈ wiring, label e.1 < label e.2 := by decide +kernel

variable {V : Port → Type} (P : ∀ i : Port, Piece (V i))

theorem core_impossible (R : Edges Node) (C : Edges (Vertex V)) (I : List Bag.Pair) :
    ¬ Bag.Realizes 20 Bag.pairs20 (mark R) (nodes P) (code P) C I := by
  exact Bag.obstruction20 (nodes P) (code P) C I
    (R.contains (tree 0, pin 1 0))
    (R.contains (tree 0, tree 2))
    (R.contains (tree 0, pin 2 0))
    (R.contains (pin 0 0, tree 3))
    (R.contains (pin 0 1, tree 9))
    (R.contains (tree 1, tree 2))
    (R.contains (tree 1, tree 4))
    (R.contains (tree 1, tree 5))
    (R.contains (pin 1 1, tree 4))
    (R.contains (tree 2, tree 3))
    (R.contains (tree 3, pin 1 2))
    (R.contains (pin 0 2, tree 4))
    (R.contains (pin 0 3, tree 11))
    (R.contains (pin 1 3, tree 5))
    (R.contains (tree 5, pin 2 3))
    (R.contains (pin 2 1, tree 8))
    (R.contains (pin 2 2, tree 6))
    (R.contains (tree 6, tree 10))
    (R.contains (tree 6, pin 3 2))
    (R.contains (tree 7, tree 8))
    (R.contains (tree 7, tree 10))
    (R.contains (tree 7, tree 11))
    (R.contains (pin 3 1, tree 8))
    (R.contains (pin 3 0, tree 9))
    (R.contains (tree 9, tree 10))
    (R.contains (tree 11, pin 3 3))

def orient (e : Vertex V × Vertex V) :=
  if code P e.1 ≤ code P e.2 then e else e.swap

theorem orient_deg (C : Edges (Vertex V)) :
    ((C.map (orient P)).flatMap Bag.ends).Perm (C.flatMap ends) := by
  induction C with
  | nil => exact .nil
  | cons e C ih =>
    rw [map_cons,flatMap_cons,flatMap_cons]
    apply List.Perm.append _ ih
    unfold orient
    split
    · exact .refl _
    · exact .swap _ _ []

theorem spread {A : Type} [DecidableEq A] (K : ∀ i : Port, List (V i))
    (F : ∀ i, V i → A) (a : A) (i : Port)
    (outside : ∀ j, j ≠ i → ∀ x, F j x ≠ a) (ps : List Port) (nd : ps.Nodup) :
    (ps.flatMap fun j => (K j).map (F j)).count a =
      if i ∈ ps then ((K i).map (F i)).count a else 0 := by
  induction ps with
  | nil => simp
  | cons j t ih =>
    obtain ⟨h,d⟩ := nodup_cons.mp nd
    rw [flatMap_cons,count_append,ih d]
    by_cases e : j = i
    · subst j; simp [h]
    · have hn : a ∉ (K j).map (F j) := by
        intro m; obtain ⟨x,_,eq⟩ := mem_map.mp m; exact outside j e x eq
      rw [count_eq_zero.mpr hn]
      simp [Ne.symm e]

theorem label_distinct : ∀ i j c d, j ≠ i → lab j c ≠ lab i d := by decide
theorem label_inj : ∀ i c d, lab i c = lab i d ↔ c = d := by decide
theorem sepLabels : ∀ i c t, treeLab t ≠ lab i c := by decide

theorem label_count (i : Port) (c : Bool) :
    ((nodes P).map (code P)).count (lab i c) = ((P i).vs.map (P i).col).count c := by
  unfold nodes bundle
  rw [map_append,count_append,map_flatMap]
  have ne : lab i c ∉ (trees.map root).map (code P) := by
    intro hm
    obtain ⟨v,hv,h⟩ := mem_map.mp hm
    obtain ⟨t,_,rfl⟩ := mem_map.mp hv
    exact sepLabels i c t h
  rw [count_eq_zero.mpr ne,Nat.zero_add]
  simp only [List.map_map]
  rw [spread (fun j => (P j).vs) (fun j => code P ∘ inside j) (lab i c) i
      (fun j h x => label_distinct i j _ c h) ports (by decide), if_pos (allPorts i)]
  generalize (P i).vs = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [map_cons,map_cons,count_cons,count_cons,ih]
    simp [inside,code,label_inj]

theorem represented : ∀ j ∈ List.range 20,
    (∃ x ∈ trees, j = treeLab x) ∨ (∃ i ∈ ports, j = left i ∨ j = right i) := by decide +kernel
theorem unpaired : ∀ j ∈ List.range 20, Bag.pairs20.any (Bag.incident j) = false →
    ∃ x ∈ trees, j = treeLab x := by decide +kernel
theorem pairs_lab : ∀ p ∈ Bag.pairs20, ∃ i ∈ ports, p = (left i,right i) := by decide +kernel

variable [∀ i, DecidableEq (V i)]

theorem single_count (j : Nat) (hj : j < 20) (h : Bag.pairs20.any (Bag.incident j) = false) :
    ((nodes P).map (code P)).count j = 1 := by
  obtain ⟨x,_,rfl⟩ := unpaired j (List.mem_range.mpr hj) h
  rw [← nroot P x]
  generalize nodes P = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [map_cons,count_cons,count_cons,ih]
    simp only [beq_iff_eq,label_tree]

theorem every_label (valid : ∀ i, (P i).Valid) (j : Nat) (hj : j < 20) :
    j ∈ (nodes P).map (code P) := by
  rcases represented j (List.mem_range.mpr hj) with ⟨x,hx,rfl⟩|⟨i,_,hi⟩
  · exact List.mem_map.mpr ⟨root x,(rootBundle _ _ x).mpr hx,rfl⟩
  · have bank : ∀ p : Port, lab i (side p) ∈ (nodes P).map (code P) := by
      intro p
      refine List.mem_map.mpr ⟨inside i ((P i).port p),(inBundle _ _ _ _).mpr ((valid i).mem p),?_⟩
      simp [code,inside,(valid i).colour]
    rcases hi with rfl|rfl
    · exact bank 0
    · exact bank 2

theorem even_labels (valid : ∀ i, (P i).Valid) (p : Bag.Pair) (hp : p ∈ Bag.pairs20) :
    ((nodes P).map (code P)).count p.1 = ((nodes P).map (code P)).count p.2 := by
  obtain ⟨i,_,rfl⟩ := pairs_lab p hp
  exact (label_count P i false).trans ((valid i).balanced.trans (label_count P i true).symm)

theorem glue_code (valid : ∀ i, (P i).Valid) (a : Node) : code P (glue P a) = label a := by
  cases a with
  | tree => rfl
  | pin i p => simp [code,glue,inside,label,(valid i).colour]

end Cubic.Assembly
