import SafeCore
import SafeBall

/-! A bad index has at least one endpoint in the union of the two balls.
Pick one such endpoint. Disjointness and injectivity make the choice injective. -/
namespace CubicSafe
open Cubic Equiv Finset

variable {V : Type} [DecidableEq V] {m g : ℕ}

private theorem count_hits (L R : Fin m ↪ V) (p : Perm (Fin m))
    (hd : ∀ i j, L i ≠ R j) (U : Finset V) :
    (univ.filter fun i => L i ∈ U ∨ R (p i) ∈ U).card ≤ U.card := by
  let pick (i : Fin m) := if L i ∈ U then L i else R (p i)
  apply card_le_card_of_injOn pick
  · intro i hi
    rcases (mem_filter.mp hi).2 with h | h
    · simp [pick, h]
    · simp only [pick]
      split <;> assumption
  · intro i _ j _ he
    unfold pick at he
    split at he <;> split at he
    · exact L.injective he
    · exact (hd _ _ he).elim
    · exact (hd _ _ he.symm).elim
    · exact p.injective (R.injective he)

theorem avoid (H : Edges V) (L R : Fin m ↪ V) (p : Perm (Fin m))
    (hd : ∀ i j, L i ≠ R j) (hdeg : ∀ x, deg H x ≤ 3) (a b : V) :
    ∃ B : Finset (Fin m), B.card ≤ 2 * (3 * 2^g) ∧
      ∀ c ∉ B, Apart g H a b (L c) (R (p c)) := by
  obtain ⟨X,hX,hx⟩ := ball H g hdeg a
  obtain ⟨Y,hY,hy⟩ := ball H g hdeg b
  refine ⟨_, (count_hits L R p hd (X ∪ Y)).trans ((card_union_le _ _).trans ?_), ?_⟩
  · omega
  intro c hc K hK hk
  have hL : L c ∉ X ∪ Y := fun h => hc (mem_filter.mpr ⟨mem_univ _, .inl h⟩)
  have hR : R (p c) ∉ X ∪ Y := fun h => hc (mem_filter.mpr ⟨mem_univ _, .inr h⟩)
  obtain ⟨f,hf,ha,hfx⟩ := hx K hK hk
  obtain ⟨q,hq,hb,hqy⟩ := hy K hK hk
  have hfalse (v : V) (hv : v ∉ X ∪ Y) : (f v || q v) = false := by
    have h₁ : f v ≠ true := fun h => hv (mem_union.mpr (.inl (hfx v h)))
    have h₂ : q v ≠ true := fun h => hv (mem_union.mpr (.inr (hqy v h)))
    simp [Bool.eq_false_iff.mpr h₁, Bool.eq_false_iff.mpr h₂]
  exact ⟨fun v => f v || q v, fun e he => by simp only [hf e he, hq e he],
    by simp [ha], by simp [hb], hfalse _ hL, hfalse _ hR⟩

end CubicSafe
