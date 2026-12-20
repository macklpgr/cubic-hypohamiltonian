import SafeCore

/-!
Restrict the endpoints of a closed selection to one side of a cut.
Every retained vertex still occurs evenly often. A single crossing edge
would give odd total size. Two crossing edges give the endpoints of the
old matched edge on the far side.
-/

namespace CubicSafe
open Cubic

variable {V : Type} [DecidableEq V] {g : ℕ} {A B E M : Edges V} {a b c d : V}

private theorem filtered_even (h : Closed E) (f : V → Bool) (v : V) :
    Even (((E.flatMap ends).filter f).count v) := by
  by_cases hv : f v = true
  · rw [List.count_filter hv]
    exact h v
  · rw [List.count_eq_zero.mpr (by simp [hv])]
    exact ⟨0,rfl⟩

omit [DecidableEq V] in
private theorem filtered_ends {f : V → Bool} (h : ConstOn E f) :
    (E.flatMap ends).filter f = (E.filter (fun e => f e.1)).flatMap ends := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have he := h e (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    cases hf : f e.2 <;> simp [he, hf, ends, ht]

omit [DecidableEq V] in
private theorem ends_length (E : Edges V) :
    (E.flatMap ends).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp [ends, Nat.mul_succ, Nat.add_comm]

private theorem no_single_crossing (hc : Closed (A ++ (a,b) :: B))
    {f : V → Bool} (hf : ConstOn (A ++ B) f) (hab : f a ≠ f b) : False := by
  have ht : 2 ∣ (((A ++ (a,b) :: B).flatMap ends).filter f).length := by
    rw [← List.sum_toFinset_count_eq_length]
    exact Finset.dvd_sum (fun v _ => even_iff_two_dvd.mp (filtered_even hc f v))
  have ha : ConstOn A f := fun e he => hf e (List.mem_append_left _ he)
  have hb : ConstOn B f := fun e he => hf e (List.mem_append_right _ he)
  have he : ((ends (a,b)).filter f).length = 1 := by
    cases h₁ : f a <;> cases h₂ : f b <;> simp [ends, h₁, h₂] at hab ⊢
  rw [List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
    List.length_append, List.length_append, he, filtered_ends ha, filtered_ends hb,
    ends_length, ends_length] at ht
  omega

theorem safe_add (hs : Safe g E M) (h : Apart g (E ++ M) a a b b) :
    Safe g E ((a,b) :: M) := by
  intro A S hA hS hc hlen
  cases hS with
  | cons _ hB => exact hs A S hA hB hc hlen
  | @cons₂ B _ _ hB =>
    obtain ⟨f,hf,ha,_,hb,_⟩ := h (A ++ B) (hA.append hB).subset (by
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega)
    exact (no_single_crossing hc hf (by simp [ha,hb])).elim

private theorem close_far_side (h : Closed (A ++ (a,d) :: (c,b) :: B))
    {f : V → Bool} (hf : ConstOn (A ++ B) f)
    (ha : f a = true) (hb : f b = true) (hc : f c = false) (hd : f d = false) :
    Closed (A.filter (fun e => !f e.1) ++ (c,d) :: B.filter (fun e => !f e.1)) := by
  have hA : ConstOn A (fun v => !f v) :=
    fun e he => congrArg Bool.not (hf e (List.mem_append_left _ he))
  have hB : ConstOn B (fun v => !f v) :=
    fun e he => congrArg Bool.not (hf e (List.mem_append_right _ he))
  intro v
  have hv := filtered_even h (fun w => !f w) v
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.filter_append,
    List.filter_append, List.filter_append, filtered_ends hA, filtered_ends hB] at hv
  simp only [ends, List.filter_cons, ha, hb, hc, hd, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, if_false, if_true, List.filter_nil, List.cons_append,
    List.nil_append] at hv
  rw [deg, List.flatMap_append, List.flatMap_cons]
  exact ((List.Perm.swap c d _).append_left _).count_eq v ▸ hv

theorem safe_exchange (hs : Safe g E ((c,d) :: M)) (h : Apart g (E ++ M) a b c d) :
    Safe g E ((a,d) :: (c,b) :: M) := by
  have hs' : Safe g E M :=
    fun A B hA hB => hs A B hA (hB.cons _)
  intro A S hA hS hcl hlen
  cases hS with
  | cons _ hS =>
    have hcb : Apart g (E ++ M) c c b b := by
      intro K hK hlen
      obtain ⟨f,hf,_,hb,hc,_⟩ := h K hK hlen
      refine ⟨fun v => !f v, fun e he => congrArg Bool.not (hf e he), ?_⟩
      simp [hb,hc]
    exact safe_add hs' hcb A S hA hS hcl hlen
  | @cons₂ T _ _ hT =>
    cases hT with
    | cons _ hB =>
      have had : Apart g (E ++ M) a a d d := by
        intro K hK hlen
        obtain ⟨f,hf,ha,_,_,hd⟩ := h K hK hlen
        exact ⟨f,hf,ha,ha,hd,hd⟩
      exact safe_add hs' had A _ hA (hB.cons₂ _) hcl hlen
    | @cons₂ B _ _ hB =>
      simp only [List.length_append, List.length_cons] at hlen
      obtain ⟨f,hf,ha,hb,hc,hd⟩ := h (A ++ B) (hA.append hB).subset (by
        rw [List.length_append]
        omega)
      have hfar := close_far_side hcl hf ha hb hc hd
      have he := hs _ _ (List.filter_sublist.trans hA)
        ((List.filter_sublist.trans hB).cons₂ _) hfar (by
          have := List.length_filter_le (fun e => !f e.1) A
          have := List.length_filter_le (fun e => !f e.1) B
          rw [List.length_append, List.length_cons]
          omega)
      contradiction

end CubicSafe
