import RingCalc
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace CubicRing
open Cubic Equiv
variable {m k : ℕ} {F : Action m}

def one (x : Fin m) : Slots m 1 := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
def two (x y : Fin m) (ne : x ≠ y) : Slots m 2 :=
  ⟨![x,y],by intro a b; fin_cases a <;> fin_cases b <;> simp [ne,ne.symm]⟩
def three (x y z : Fin m) (h : x ≠ y) (i : x ≠ z) (j : y ≠ z) : Slots m 3 :=
  ⟨![x,y,z],by intro a b; fin_cases a <;> fin_cases b <;> simp [*] <;> grind⟩
def four (x y z w : Fin m) (h : x ≠ y) (i : x ≠ z) (j : x ≠ w)
    (a : y ≠ z) (b : y ≠ w) (c : z ≠ w) : Slots m 4 :=
  ⟨![x,y,z,w],by intro a b; fin_cases a <;> fin_cases b <;> simp [*] <;> grind⟩

@[simp] theorem labels1 {α : Type} (f : Fin 1 → α) : labels f = [f 0] := rfl
@[simp] theorem labels2 {α : Type} (f : Fin 2 → α) : labels f = [f 0,f 1] := rfl
@[simp] theorem labels3 {α : Type} (f : Fin 3 → α) : labels f = [f 0,f 1,f 2] := rfl
@[simp] theorem labels4 {α : Type} (f : Fin 4 → α) : labels f = [f 0,f 1,f 2,f 3] := rfl

theorem single (hf : CutSpec F) (b : Bool) (x : Fin m) :
    F 1 b (one x) 0 = shift b x := by
  have h : F 1 b (one x) 0 ∈ Set.range (F 1 b (one x)) := ⟨0,rfl⟩
  rw [hf.range] at h
  obtain ⟨j,h⟩ := h
  exact h.symm

theorem swapTwo (hf : CutSpec F) (b : Bool) (x y : Fin m) (ne : x ≠ y) :
    F 2 b (two x y ne) 0 = shift b y ∧ F 2 b (two x y ne) 1 = shift b x := by
  let X := two x y ne
  have h (j : Fin 2) : F 2 b X j = shift b (X 0) ∨ F 2 b X j = shift b (X 1) := by
    have hx : F 2 b X j ∈ Set.range (F 2 b X) := ⟨j,rfl⟩
    rw [hf.range] at hx
    obtain ⟨i,hx⟩ := hx
    fin_cases i
    · exact Or.inl hx.symm
    · exact Or.inr hx.symm
  exact ⟨(h 0).resolve_left (hf.noFixed (by decide) X b 0),
    (h 1).resolve_right (hf.noFixed (by decide) X b 1)⟩

theorem rotateThree (hf : CutSpec F) (b : Bool) (X : Slots m 3) :
    (F 3 b X 0 = shift b (X 1) ∧ F 3 b X 1 = shift b (X 2) ∧ F 3 b X 2 = shift b (X 0)) ∨
    (F 3 b X 0 = shift b (X 2) ∧ F 3 b X 1 = shift b (X 0) ∧ F 3 b X 2 = shift b (X 1)) := by
  have h (j : Fin 3) : F 3 b X j = shift b (X 0) ∨ F 3 b X j = shift b (X 1) ∨ F 3 b X j = shift b (X 2) := by
    have hx : F 3 b X j ∈ Set.range (F 3 b X) := ⟨j,rfl⟩
    rw [hf.range] at hx
    obtain ⟨i,hx⟩ := hx
    fin_cases i
    · exact Or.inl hx.symm
    · exact Or.inr (Or.inl hx.symm)
    · exact Or.inr (Or.inr hx.symm)
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have n0 := hf.noFixed (by decide) X b 0
  have n1 := hf.noFixed (by decide) X b 1
  have n2 := hf.noFixed (by decide) X b 2
  have e01 := (F 3 b X).injective.ne (show (0:Fin 3) ≠ 1 by decide)
  have e12 := (F 3 b X).injective.ne (show (1:Fin 3) ≠ 2 by decide)
  have e20 := (F 3 b X).injective.ne (show (2:Fin 3) ≠ 0 by decide)
  grind

theorem rNe (hm : 5 ≤ m) (i : Fin m) : finRotate m i ≠ i := by
  cases m with
  | zero => omega
  | succ m =>
    rw [finRotate_succ_apply]
    intro h
    have : (1 : Fin (m+1)) = 0 := add_left_cancel (h.trans (add_zero i).symm)
    have := congrArg Fin.val this
    simp [Nat.mod_eq_of_lt (show 1 < m+1 by omega)] at this

theorem cEdge (hm : 5 ≤ m) (t : ℕ) (X : Slots m k) (b : Bool) (i : Fin m) :
    (R t i,L t (shift (!b) i)) ∈ chosen t b X := by
  have h : shift (!b) i ≠ shift b i := by
    cases b
    · exact rNe hm i
    · exact (rNe hm i).symm
  rw [chosen,List.mem_filter]
  constructor
  · have z : (R t i,L t (shift (!b) i)) ∈ side m t (!b) :=
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    rw [cycle,List.mem_append]
    cases b
    · exact Or.inr z
    · exact Or.inl z
  · simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    rintro ⟨j,he⟩
    have hi : i = X j := congrArg (fun e : E m => e.1.2.2) he
    exact h ((congrArg (fun e : E m => e.2.2.2) he).trans (congrArg (shift b) hi.symm))
end CubicRing
