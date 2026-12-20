import RingLong
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {F : Action m}

def Quad (a b c d : Fin m) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
abbrev Quad.slots {a b c d : Fin m} (h : Quad a b c d) : Slots m 4 :=
  four _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem inside4 {X : Slots m 4} {w : Fin m} :
    w ∈ Set.range X ↔ w = X 0 ∨ w = X 1 ∨ w = X 2 ∨ w = X 3 := by
  constructor
  · rintro ⟨j,h⟩
    fin_cases j
    · exact .inl h.symm
    · exact .inr (.inl h.symm)
    · exact .inr (.inr (.inl h.symm))
    · exact .inr (.inr (.inr h.symm))
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

theorem quadExists (hm : 5 ≤ m) (a b c d : Fin m) (ne : a ≠ b) :
    ∃ (x y : Fin m) (h : Quad a b x y), c ∈ Set.range h.slots ∧ d ∈ Set.range h.slots := by
  obtain ⟨x,hx,hx',_,_⟩ := escape hm a b c d
  let p := if c=a ∨ c=b then x else c
  have pa : p ≠ a := by unfold p; split <;> grind
  have pb : p ≠ b := by unfold p; split <;> grind
  obtain ⟨y,hy,hy',hy'',_⟩ := escape hm a b p d
  let q := if d=a ∨ d=b ∨ d=p then y else d
  have qa : q ≠ a := by unfold q; split <;> grind
  have qb : q ≠ b := by unfold q; split <;> grind
  have qp : q ≠ p := by unfold q; split <;> grind
  refine ⟨p,q,⟨ne,pa.symm,qa.symm,pb.symm,qb.symm,qp.symm⟩,?_⟩
  simp only [inside4]
  change (c=a ∨ c=b ∨ c=p ∨ c=q) ∧ (d=a ∨ d=b ∨ d=p ∨ d=q)
  unfold q p
  split_ifs <;> grind

theorem allFour {X : Slots m 4} {a b c : Fin m} :
    ∃ x ∈ Set.range X, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  have x01 := X.injective.ne (show (0:Fin 4) ≠ 1 by decide)
  have x02 := X.injective.ne (show (0:Fin 4) ≠ 2 by decide)
  have x03 := X.injective.ne (show (0:Fin 4) ≠ 3 by decide)
  have x12 := X.injective.ne (show (1:Fin 4) ≠ 2 by decide)
  have x13 := X.injective.ne (show (1:Fin 4) ≠ 3 by decide)
  have x23 := X.injective.ne (show (2:Fin 4) ≠ 3 by decide)
  by_contra! h
  have agg (i : Fin 4) : X i = a ∨ X i = b ∨ X i = c := by
    by_cases u : X i = a
    · exact Or.inl u
    by_cases v : X i = b
    · exact Or.inr (Or.inl v)
    exact Or.inr (Or.inr (h (X i) ⟨i,rfl⟩ u v))
  have h0 := agg 0; have h1 := agg 1; have h2 := agg 2; have h3 := agg 3
  grind

theorem ordered4 {X : Slots m 4} {a b : Fin m} (ne : a ≠ b)
    (ha : a ∈ Set.range X) (hb : b ∈ Set.range X) :
    ∃ (x y : Fin m) (h : Quad a b x y), Set.range h.slots = Set.range X := by
  obtain ⟨x,hx,xa,xb,_⟩ := allFour (X:=X) (a:=a) (b:=b) (c:=b)
  obtain ⟨y,hy,ya,yb,yx⟩ := allFour (X:=X) (a:=a) (b:=b) (c:=x)
  let h : Quad a b x y := ⟨ne,xa.symm,ya.symm,xb.symm,yb.symm,yx.symm⟩
  refine ⟨x,y,h,?_⟩
  have sub : Set.range h.slots ⊆ Set.range X := by
    intro w hw
    rw [inside4] at hw
    change w=a ∨ w=b ∨ w=x ∨ w=y at hw
    grind
  have sub' : labels h.slots ⊆ labels X := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,hj⟩ := sub ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨j,List.mem_finRange j,hj⟩
  have perm := ((List.nodup_finRange 4).map h.slots.injective).subperm sub'
  have eq := perm.perm_of_length_le (by simp)
  apply Set.Subset.antisymm sub
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (eq.mem_iff.mpr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  exact ⟨j,hj⟩

theorem labelsRange {X Y : Slots m 4} (h : Set.range X = Set.range Y)
    (f : Fin m → V m) :
    (labels fun j => f (X j)).Perm (labels fun j => f (Y j)) := by
  have perm : (labels X).Perm (labels Y) := by
    unfold labels
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange 4).map X.injective)
        ((List.nodup_finRange 4).map Y.injective)]
    intro x
    simpa [labels,Set.mem_range] using (Set.ext_iff.mp h x)
  simpa only [labels,List.map_map,Function.comp_def] using perm.map f
end CubicRing
