import RingPiece
namespace CubicRing
open Equiv
variable {m k : ℕ} {F : Action m} {xs ys : List (Layer m)} {X Y Z : Slots m k}

theorem run_append (h : run F xs X Y) (j : run F ys Y Z) :
    run F (xs ++ ys) X Z := by
  induction xs generalizing X with
  | nil => rw [run] at h; simpa [h] using j
  | cons s ss ih =>
    rw [run] at h
    obtain ⟨b,h⟩ := h
    rw [List.cons_append,run]
    exact ⟨b,ih h⟩

theorem run_out (F : Action m) (xs : List (Layer m)) (X : Slots m k) :
    ∃ Y, run F xs X Y := by
  induction xs generalizing X with
  | nil => exact ⟨X, by rw [run]⟩
  | cons s ss ih =>
    obtain ⟨Y,h⟩ := ih (across s.2 (F k false X))
    exact ⟨Y,by rw [run]; exact ⟨false,h⟩⟩

theorem across_inv (p : Perm (Fin m)) (X : Slots m k) :
    across p (across p.symm X) = X := by
  ext
  simp [across]

theorem run_in (F : Action m) (xs : List (Layer m)) (Y : Slots m k) :
    ∃ X, run F xs X Y := by
  induction xs with
  | nil => exact ⟨Y,by rw [run]⟩
  | cons s ss ih =>
    obtain ⟨X,h⟩ := ih
    refine ⟨(F k false).symm (across s.2.symm X),?_⟩
    rw [run]
    exact ⟨false, by rw [apply_symm_apply,across_inv]; exact h⟩

theorem Universal.append (h : Universal F xs) (ys : List (Layer m)) :
    Universal F (xs ++ ys) := by
  intro k hk hk' X Y
  obtain ⟨Z,z⟩ := run_in F ys Y
  exact run_append (h k hk hk' X Z) z

theorem Universal.prepend (h : Universal F xs) (ys : List (Layer m)) :
    Universal F (ys ++ xs) := by
  intro k hk hk' X Y
  obtain ⟨Z,z⟩ := run_out F ys X
  exact run_append z (h k hk hk' Z Y)

theorem Universal.split (h : Universal F xs) (j : Universal F ys)
    {before after : List (Layer m)} {s : Layer m}
    (e : xs ++ ys = before ++ s::after) :
    Universal F before ∨ Universal F after := by
  rcases List.append_eq_append_iff.mp e with ⟨u,rfl,_⟩ | ⟨u,he,eq⟩
  · exact Or.inl (h.append _)
  · cases u with
    | nil =>
      simp at he
      exact Or.inl (he ▸ h)
    | cons a u =>
      rw [List.cons_append,List.cons.injEq] at eq
      exact Or.inr (eq.2.symm ▸ j.prepend u)

def transport : List (Layer m) → Perm (Fin m)
  | [] => Equiv.refl _
  | s :: ss => s.2.trans (transport ss)

theorem plain (hf : CutSpec F) (xs : List (Layer m)) (X : Slots m k) :
    ∃ Y, run F xs X Y ∧ Set.range Y = Set.range (fun j => transport xs (X j)) := by
  induction xs generalizing X with
  | nil => exact ⟨X,by rw [run],rfl⟩
  | cons s ss ih =>
    obtain ⟨Y,hY,e⟩ := ih (across s.2 (F k false X))
    refine ⟨Y,by rw [run]; exact ⟨false,hY⟩, e.trans ?_⟩
    have r : Set.range (F k false X) = Set.range X := hf.range X false
    change Set.range ((transport (s :: ss)) ∘ (F k false X)) =
      Set.range ((transport (s :: ss)) ∘ X)
    rw [Set.range_comp,Set.range_comp,r]

end CubicRing
