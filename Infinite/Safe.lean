import SafeExtend

/-! Safe perfect matchings for the cubic routing argument.
The base may already contain short cycles. Keeping the two prescribed
pairs in the base and using the remaining embeddings gives the same
conclusion for a link with two fixed pairs. -/

namespace CubicSafe
open Cubic Equiv Finset

variable {V : Type} [DecidableEq V] {m g : ℕ}

/-- All safe permutations form a nonempty family as soon as the number
of indices exceeds the bound on the number of excluded swaps. -/
theorem exists_safe_of_lt (E : Edges V) (L R : Fin m ↪ V)
    (hm : 2 * (3 * 2^g) < m)
    (hdeg : ∀ x, deg E x ≤ 3) (hl : ∀ i, deg E (L i) ≤ 2)
    (hr : ∀ i, deg E (R i) ≤ 2) (hd : ∀ i j, L i ≠ R j) :
    ∃ F : Finset (Perm (Fin m)), F.Nonempty ∧
      CubicSwitch.SafeSwaps F (3 * 2^g) ∧
      ∀ p ∈ F, Safe g E (matching L R p) := by
  classical
  let F := univ.filter fun p => Safe g E (matching L R p)
  have mem (p) : p ∈ F ↔ Safe g E (matching L R p) := by simp [F]
  refine ⟨F, ?_, ?_, fun p => (mem p).mp⟩
  · obtain ⟨p,hp⟩ := complete L R hm hdeg hl hr hd (List.nodup_finRange m)
    exact ⟨p,(mem p).mpr hp⟩
  · intro p hp a
    obtain ⟨B,hB,hgood⟩ := swaps hdeg hl hr hd ((mem p).mp hp) a
    exact ⟨B,hB,fun c hc => (mem _).mpr (hgood c hc)⟩

/-- Occurrence-sensitive version at the size used for routing. -/
theorem exists_safe_strong (E : Edges V) (L R : Fin m ↪ V)
    (_hg : 4 ≤ g) (hm : 1000 * 2^g ≤ m)
    (hdeg : ∀ x, deg E x ≤ 3) (hl : ∀ i, deg E (L i) ≤ 2)
    (hr : ∀ i, deg E (R i) ≤ 2) (hd : ∀ i j, L i ≠ R j) :
    ∃ F : Finset (Perm (Fin m)), F.Nonempty ∧
      CubicSwitch.SafeSwaps F (3 * 2^g) ∧
      ∀ p ∈ F, Safe g E (matching L R p) := by
  apply exists_safe_of_lt E L R _ hdeg hl hr hd
  have := Nat.two_pow_pos g
  omega

/-- Every short closed sublist after the addition was already in the base. -/
theorem exists_safe (E : Edges V) (L R : Fin m ↪ V)
    (hg : 4 ≤ g) (hm : 1000 * 2^g ≤ m)
    (hdeg : ∀ x, deg E x ≤ 3) (hl : ∀ i, deg E (L i) ≤ 2)
    (hr : ∀ i, deg E (R i) ≤ 2) (hd : ∀ i j, L i ≠ R j) :
    ∃ F : Finset (Perm (Fin m)), F.Nonempty ∧
      CubicSwitch.SafeSwaps F (3 * 2^g) ∧
      ∀ p ∈ F, ∀ C : Edges V, C.Sublist (E ++ matching L R p) →
        Closed C → C.length < g → C.Sublist E := by
  obtain ⟨F,hn,hs,h⟩ := exists_safe_strong E L R hg hm hdeg hl hr hd
  exact ⟨F,hn,hs,fun p hp _ => (h p hp).sublist⟩

/-- The two prescribed edges are already in E. L and R enumerate the
remaining endpoints. Only their positions participate in swaps. -/
theorem exists_safe_after_two (E : Edges V) (L R : Fin (m - 2) ↪ V)
    (hg : 4 ≤ g) (hm : 1024 * 2^g ≤ m)
    (hdeg : ∀ x, deg E x ≤ 3) (hl : ∀ i, deg E (L i) ≤ 2)
    (hr : ∀ i, deg E (R i) ≤ 2) (hd : ∀ i j, L i ≠ R j) :
    ∃ F : Finset (Perm (Fin (m - 2))), F.Nonempty ∧
      CubicSwitch.SafeSwaps F (3 * 2^g) ∧
      ∀ p ∈ F, Safe g E (matching L R p) := by
  have := Nat.two_pow_pos g
  exact exists_safe_strong E L R hg (by omega) hdeg hl hr hd

theorem Safe.high {E M : Edges V} (hs : Safe g E M) (he : High g E) :
    High g (E ++ M) := by
  intro C hc hcl hn
  by_contra! hlt
  exact hlt.not_ge (he C (hs.sublist hc hcl hlt) hcl hn)

end CubicSafe
