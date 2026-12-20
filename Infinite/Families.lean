import Catalogue
import FinishRing
import Rung
import LargeOrders

namespace Cubic
open CubicRing

theorem weaken {V : Type} [DecidableEq V] {P : Piece V} {k g : ℕ}
    (p : P.Good k) (e : g ≤ k) : P.Good g := by
  refine ⟨p.toValid,p.toFlexible,fun a s h n => e.trans (p.high a s h n),?_⟩
  intro a ha b hb ne ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.openPath a ha b hb ne ht
  exact ⟨h₁,e.trans h₂,e.trans h₃,fun p => e.trans (h₄ p)⟩

/-- Only the distinguished piece needs a short external return or extra rungs. -/
theorem supply (m t g : ℕ) (lo : 4 ≤ g) (width : 1024*2^(max g 8) ≤ m)
    (len : 3*(1+⌈60*Real.log m⌉₊)+3 ≤ t) (special : Bool) :
    ∃ (V : Type) (_ : DecidableEq V) (P : Piece V),
      P.Good g ∧ (special = true → P.Sharp g) ∧
      P.vs.length = 2*m*t - 2 + (if special then 2*(6-g) else 0) := by
  by_cases hg : 6 ≤ g
  · have w := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left g 8)
    obtain ⟨P,p,sh,ord⟩ := large_piece m t g hg (by omega) len
    refine ⟨_,inferInstance,P,p,fun _ => sh,?_⟩
    rw [ord,Nat.sub_eq_zero_of_le hg]
    simp
  · rw [max_eq_right (by omega : g ≤ 8)] at width
    obtain ⟨P,p,_,ord⟩ := large_piece m t 8 (by decide) width len
    cases special with
    | false => exact ⟨_,inferInstance,P,weaken p (by omega),by simp,ord⟩
    | true =>
      obtain ⟨W,d,Q,q,sh,h⟩ := rung (g := g) P p (by omega)
      exact ⟨W,d,Q,q,fun _ => sh,by rw [h,ord]; rfl⟩

/-- Cubic hypohamiltonian graphs of prescribed girth and order. -/
theorem prescribed (n g : ℕ) (hn : 2^64 ≤ n) (he : Even n) (lo : 4 ≤ g)
    (hg : (g : ℝ) ≤ CubicOrders.lg n - CubicOrders.lg (CubicOrders.lg n) - 24) :
    ExistsGraph n g :=
  general_of_pieces supply n g hn he lo hg

#print axioms everyEvenEight
#print axioms prescribed
end Cubic
