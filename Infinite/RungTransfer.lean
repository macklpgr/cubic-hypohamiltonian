import RungCore

namespace Cubic.Rung
open List WithPair
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000

/- Compress an edge-constant cut to the two new vertices and four old
   ports. These six Boolean values suffice to certify each rerouting. -/
def paint (p q a b c d : Bool) : Tip → Bool
  | fresh false => p
  | fresh true => q
  | old j => if j = 0 then a else if j = 1 then b else if j = 2 then c else d

def pass (R : Edges Tip) (s : Bool) (src tgt : Edges Port) (N : List Bool) (f : Tip → Bool) : Bool :=
  if R.all (fun e => f e.1 == f e.2) && src.all (fun e => f (old e.1) == f (old e.2))
  then tgt.all (fun e => f (term s e.1) == f (term s e.2)) &&
    N.all (fun c => (pins tgt).any (fun i => f (fresh c) == f (term s i))) &&
    (pins src).all (fun j => (pins tgt).any (fun i => f (old j) == f (term s i)))
  else true

abbrev Fits (R : Edges Tip) (s : Bool) (src tgt : Edges Port) (N : List Bool) :=
  R <+ span s ∧
  (∀ i : Port, (o (R.flatMap ends) ++ o ((pins tgt).map (term s))).count i =
    (pins src).count i) ∧
  (∀ c : Bool, (z (R.flatMap ends)).count c + (z ((pins tgt).map (term s))).count c =
      2 * N.count c) ∧
  ∀ p q a b c d : Bool, pass R s src tgt N (paint p q a b c d) = true

theorem passed {R : Edges Tip} {s : Bool} {src tgt : Edges Port} {N : List Bool}
    (h : Fits R s src tgt N) (f : Tip → Bool) (hr : ConstOn R f)
    (hs : ∀ e ∈ src, f (old e.1) = f (old e.2)) :
    (∀ e ∈ tgt, f (term s e.1) = f (term s e.2)) ∧
    (∀ c ∈ N, ∃ i ∈ pins tgt, f (fresh c) = f (term s i)) ∧
    (∀ j ∈ pins src, ∃ i ∈ pins tgt, f (old j) = f (term s i)) := by
  have eq : paint (f x) (f y) (f (old 0)) (f (old 1)) (f (old 2)) (f (old 3)) = f := by
    funext u
    rcases u with (c|j)
    · cases c <;> rfl
    · have m : ∀ i : Port, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases m j with rfl|rfl|rfl|rfl <;> rfl
  have hh := h.2.2.2 (f x) (f y) (f (old 0)) (f (old 1)) (f (old 2)) (f (old 3))
  rw [eq] at hh
  unfold pass at hh
  have pre : (R.all (fun e => f e.1 == f e.2) &&
      src.all (fun e => f (old e.1) == f (old e.2))) = true := by
    simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
    exact ⟨hr,hs⟩
  rw [if_pos pre] at hh
  simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at hh
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

variable {V : Type} [DecidableEq V] (P : Piece V)

theorem transfer {R : Edges Tip} {s : Bool} {src tgt : Edges Port} {N : List Bool}
    {L : List V} (fit : Fits R s src tgt N) (h : P.Cover L src) :
    (extend P s).Cover (living N L) tgt := by
  obtain ⟨F,sf,hd,hc⟩ := h
  refine ⟨graft P R F,sub P fit.1 sf,?_,?_⟩
  · rintro (c|v)
    · rw [zDeg,zPins,freshCount]; exact fit.2.2.1 c
    · rw [oDeg,oPins,oldCount]
      have eq := ((List.perm_iff_count.mpr fit.2.1).map P.port).count_eq v
      rw [map_append,count_append] at eq
      have := hd v
      omega
  · intro f hf
    have cc : ConstOn F (f ∘ old) := by
      intro e he
      exact hf (push old e) (mem_append.mpr (.inr (mem_map.mpr ⟨e,he,rfl⟩)))
    obtain ⟨srcEq,rooted⟩ := hc (f ∘ old) cc
    have rr : ConstOn R (f ∘ plug P) := by
      intro e he
      exact hf (push (plug P) e) (mem_append.mpr (.inl (mem_map.mpr ⟨e,he,rfl⟩)))
    obtain ⟨links,new,prev⟩ := passed fit (f ∘ plug P) rr srcEq
    refine ⟨links,?_⟩
    rintro (c|v) hm
    · exact new c ((freshMem _ _ _).mp hm)
    · obtain ⟨j,hj,ev⟩ := rooted v ((oldMem _ _ _).mp hm)
      obtain ⟨i,hi,ej⟩ := prev j hj
      exact ⟨i,hi,ev.trans ej⟩

end Cubic.Rung
