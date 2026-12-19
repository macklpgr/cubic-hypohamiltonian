import Tuple
import Potential

open Equiv Finset
namespace Cubic

/-- A matching carries each label to its new index. -/
def across {α : Type} (k : ℕ) (p : Perm α) : Perm (Fin k ↪ α) where
  toFun t := t.trans p.toEmbedding
  invFun t := t.trans p.symm.toEmbedding
  left_inv t := by ext j; exact p.symm_apply_apply (t j)
  right_inv t := by ext j; exact p.apply_symm_apply (t j)

/-- One history routes all inputs. The legal matching family may depend on the full
history. We assume nonemptiness, safety of distant switches in counting form,
the two cut permutations with the indicated shift, and the reachable-set update. -/
theorem route {S I α : Type} [Fintype α] [DecidableEq α]
    (g : ℕ) (hg : 4 ≤ g) (hm : 1024 * 2^g ≤ Fintype.card α)
    (links : S → Finset (Perm α)) (next : S → Perm α → S)
    (hlinks : ∀ x, (links x).Nonempty) (hsafe : ∀ x, CubicSwitch.SafeSwaps (links x) (3*2^g))
    (inputs : Finset I) (hcount : inputs.card ≤ 3 * Fintype.card α ^ 3)
    (k : I → ℕ) (hk : ∀ i ∈ inputs, k i ≤ 3)
    (reach : S → (i : I) → Finset (Fin (k i) ↪ α))
    (hne : ∀ x i, i ∈ inputs → (reach x i).Nonempty)
    (f₀ f₁ : S → (i : I) → Perm (Fin (k i) ↪ α))
    (hstep : ∀ x i, i ∈ inputs → ∀ l ∈ links x,
      reach (next x l) i =
        (reach x i).image ((across (k i) l).trans (f₀ x i)) ∪
        (reach x i).image ((across (k i) l).trans (f₁ x i)))
    (δ : α → α) (hd : ∀ x, δ x ≠ x)
    (hr : ∀ x i Y j, ∃ u, (f₀ x i).symm (f₁ x i Y) j = δ (Y u))
    (start : S) :
    ∃ x, Run links next start ⌈60 * Real.log (Fintype.card α)⌉₊ x ∧
      ∀ i ∈ inputs, reach x i = univ := by
  have hm0 : 3 < Fintype.card α := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hg
    omega
  apply universal (Fintype.card α) (by exact_mod_cast hm0) links next hlinks inputs
    (by exact_mod_cast hcount) (fun i => Fin (k i) ↪ α) _ reach hne
    (fun x l i => (across (k i) l).trans (f₀ x i))
    (fun x l i => (across (k i) l).trans (f₁ x i)) hstep _ start
  · intro i hi
    have h := Fintype.card_le_of_injective (fun t : Fin (k i) ↪ α => (t : Fin (k i) → α))
      (fun _ _ he => Function.Embedding.ext (congrFun he))
    rw [Fintype.card_fun, Fintype.card_fin] at h
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by omega) (hk i hi))
  · intro x i hi T ht t _
    exact CubicSwitch.ordered hg hm (hsafe x) hd
      (ρ := (f₁ x i).trans (f₀ x i).symm) (hr x i) t (by simpa using hk i hi) T ht
#print axioms route
end Cubic
