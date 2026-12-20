import RingRuns
import Bridge

/- A growing concrete list of layers, not an assumed reachability process. -/
namespace CubicRing
open Equiv Finset
variable {m k g t : ℕ}
abbrev History (m : ℕ) := List (Layer m)
abbrev Input (m : ℕ) := Σ j : Fin 3, Slots m (j.val+1)
noncomputable def steps (m : ℕ) := ⌈60 * Real.log m⌉₊
def ShiftLaw (F : Action m) :=
  ∀ k (Y : Slots m k) j, ∃ i, (F k false).symm (F k true Y) j = finRotate m (Y i)

def Extends (g t : ℕ) (A : History m → Prop) :=
  ∀ l, A l → l.length < t →
    ∃ B : Finset (Perm (Fin m)), B.Nonempty ∧ CubicSwitch.SafeSwaps B (3*2^g) ∧
      ∀ p ∈ B, A (l ++ [(l.length, p)])

theorem Extends.more {A : History m → Prop} (h : Extends g t A)
    {l} (ha : A l) (n : ℕ) (hn : l.length + n ≤ t) :
    ∃ s : History m, s.length = n ∧ A (l ++ s) := by
  induction n with
  | zero => exact ⟨[], rfl, by simpa using ha⟩
  | succ n ih =>
    obtain ⟨s,hs,as⟩ := ih (by omega)
    obtain ⟨_,⟨p,hp⟩,_,grow⟩ := h _ as (by rw [List.length_append]; omega)
    exact ⟨s ++ [((l ++ s).length,p)], by simp [hs], by rw [← List.append_assoc]; exact grow p hp⟩

private theorem split_run {F : Action m} {ls ys : History m} {X Z : Slots m k}
    (h : run F (ls ++ ys) X Z) : ∃ Y, run F ls X Y ∧ run F ys Y Z := by
  induction ls generalizing X with
  | nil => exact ⟨X, by rw [run], h⟩
  | cons a ls ih =>
    rw [List.cons_append, run] at h
    obtain ⟨b,h⟩ := h
    obtain ⟨Y,hY,hZ⟩ := ih h
    exact ⟨Y,by rw [run]; exact ⟨b,hY⟩, hZ⟩

open Classical in
noncomputable def frontier (F : Action m) (s : History m) (X : Slots m k) : Finset (Slots m k) :=
  univ.filter fun Z => ∃ Y b, run F s X Y ∧ F k b Y = Z

private theorem frontier_iff {F : Action m} {s} {X Z : Slots m k} :
    Z ∈ frontier F s X ↔ ∃ Y b, run F s X Y ∧ F k b Y = Z := by
  classical
  simp only [frontier, mem_filter, mem_univ, true_and]

private theorem frontier_step (F : Action m) (s : History m) (X : Slots m k) (a : ℕ) (p : Perm (Fin m)) :
    frontier F (s ++ [(a,p)]) X =
      (frontier F s X).image ((Cubic.across k p).trans (F k false)) ∪
      (frontier F s X).image ((Cubic.across k p).trans (F k true)) := by
  ext Z
  rw [frontier_iff, mem_union, mem_image, mem_image]
  constructor
  · rintro ⟨Y,b,h,rfl⟩
    obtain ⟨U,hu,hv⟩ := split_run h
    rw [run] at hv
    obtain ⟨c,hc⟩ := hv
    rw [run] at hc
    subst Y
    have hw : F k c U ∈ frontier F s X := frontier_iff.mpr ⟨U,c,hu,rfl⟩
    cases b
    · exact Or.inl ⟨_,hw,rfl⟩
    · exact Or.inr ⟨_,hw,rfl⟩
  · have aux (b : Bool) (W : Slots m k) (hw : W ∈ frontier F s X)
        (he : ((Cubic.across k p).trans (F k b)) W = Z) :
        ∃ Y b, run F (s ++ [(a,p)]) X Y ∧ F k b Y = Z := by
      obtain ⟨U,c,hu,rfl⟩ := frontier_iff.mp hw
      exact ⟨across p (F k c U), b, run_append hu (by rw [run]; exact ⟨c,by rw [run]⟩), he⟩
    rintro (⟨W,h,e⟩|⟨W,h,e⟩)
    · exact aux false W h e
    · exact aux true W h e

private theorem input_bound (hm : 1 ≤ m) : (univ : Finset (Input m)).card ≤ 3 * Fintype.card (Fin m)^3 := by
  rw [card_univ, Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin 3, Fintype.card (Fin m)^3 := by
        apply sum_le_sum
        intro j _
        have inj := Fintype.card_le_of_injective
          (fun X : Slots m (j.val+1) => (X : Fin (j.val+1) → Fin m))
          (fun _ _ h => Function.Embedding.ext (congrFun h))
        simp only [Fintype.card_fun, Fintype.card_fin] at inj ⊢
        exact inj.trans (Nat.pow_le_pow_right (by simpa using hm) (by omega))
    _ = _ := by simp

private theorem finNoFix (hm : 2 ≤ m) (i : Fin m) : finRotate m i ≠ i := by
  cases m with
  | zero => omega
  | succ m =>
    intro e
    have h := coe_finRotate i
    rw [e] at h
    split at h
    · rename_i hi
      rw [hi,Fin.val_last] at h
      omega
    · omega

theorem extend_strip {A : History m → Prop} {F : Action m}
    (hg : 4 ≤ g) (hm : 1024 * 2^g ≤ m) (shiftLaw : ShiftLaw F)
    (ext : Extends g t A) {ls} (ha : A ls) (room : ls.length + (1 + steps m) ≤ t) :
    ∃ s : History m, s.length = 1 + steps m ∧ Universal F s ∧ A (ls ++ s) := by
  classical
  have hm' : 2 ≤ m := by have := Nat.two_pow_pos g; omega
  let nxt (s : History m) (p : Perm (Fin m)) := s ++ [((ls ++ s).length, p)]
  have opts (s : History m) :
      ∃ B : Finset (Perm (Fin m)), B.Nonempty ∧ CubicSwitch.SafeSwaps B (3*2^g) ∧
        (A (ls ++ s) → (ls ++ s).length < t → ∀ p ∈ B, A (ls ++ nxt s p)) := by
    by_cases h : A (ls ++ s) ∧ (ls ++ s).length < t
    · obtain ⟨B,b,d,r⟩ := ext _ h.1 h.2
      exact ⟨B,b,d,fun _ _ p hp => by simpa [nxt] using r p hp⟩
    · obtain ⟨B,b,d,_⟩ := ext _ ha (by omega)
      exact ⟨B,b,d,fun x y => (h ⟨x,y⟩).elim⟩
  choose links hne hsafe legal using opts
  let idx : Input m → ℕ := fun i => i.1.val + 1
  let reach := fun (s : History m) (i : Input m) => frontier F s i.2
  have nne (s : History m) (i : Input m) (_ : i ∈ univ) : (reach s i).Nonempty := by
    obtain ⟨Y,y⟩ := run_out F s i.2
    exact ⟨_,frontier_iff.mpr ⟨Y,false,y,rfl⟩⟩
  have hroute := Cubic.route g hg (by simpa using hm : 1024*2^g ≤ Fintype.card (Fin m))
    links nxt hne hsafe univ (input_bound (by omega)) idx (by intro i _; dsimp [idx]; omega)
    reach nne (fun _ i => F (idx i) false) (fun _ i => F (idx i) true)
    (fun s i _ p _ => frontier_step F s i.2 _ p)
    (finRotate m) (finNoFix hm') (fun _ i => shiftLaw (idx i)) []
  rw [Fintype.card_fin] at hroute
  obtain ⟨s,rs,full⟩ := hroute
  have inv {n : ℕ} {s} (h : Cubic.Run links nxt [] n s) (hn : n ≤ steps m) :
      s.length = n ∧ A (ls ++ s) := by
    induction h with
    | nil => exact ⟨rfl,by simpa using ha⟩
    | @step n x p _ hp ih =>
      obtain ⟨hx,hax⟩ := ih (by omega)
      exact ⟨by simp [nxt,hx],legal x hax (by rw [List.length_append];omega) p hp⟩
  obtain ⟨sz,az⟩ := inv rs le_rfl
  change s.length = steps m at sz
  obtain ⟨p,hp⟩ := hne s
  refine ⟨nxt s p,by simp [nxt,sz,Nat.add_comm],?_,legal s az (by rw [List.length_append];omega) p hp⟩
  intro k hk hk' X Y
  obtain ⟨j,rfl⟩ : ∃ j : Fin 3, k = j.val+1 := ⟨⟨k-1,by omega⟩,by simp;omega⟩
  have hu : frontier F s X = univ := full ⟨j,X⟩ (mem_univ _)
  obtain ⟨Z,b,r,e⟩ := frontier_iff.mp
    (show across p.symm Y ∈ frontier F s X from hu.symm ▸ mem_univ _)
  exact run_append r (by rw [run]; exact ⟨b,by rw [run,e]; exact across_inv p Y⟩)

end CubicRing
