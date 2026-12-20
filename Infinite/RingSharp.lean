import RingFlex
import LeadContracts

namespace CubicRing
open Cubic
variable {m t d : ℕ} [NeZero m] {s u : Layer m} {ss : List (Layer m)}

/-- The prescribed cycle survives puncturing the layer at index 2. -/
theorem sharpEven (hp : Plant m t d) (hs : s.1 = 0)
    (sub : (bare m t ++ planted m d).Subperm (ring (s::u::ss))) :
    (piece s u ss 2).Sharp (2*d+4) := by
  obtain ⟨C,hc,cl,len⟩ := hp.oct
  have h : (remove (R 0 2) (L 0 2) (bare m t ++ planted m d)).Subperm (piece s u ss 2).es := by
    change List.Subperm _ (remove (R s.1 2) (L s.1 2) _)
    rw [hs]
    exact List.Subperm.filter _ sub
  obtain ⟨T,p,q⟩ := hc.subperm.trans h
  exact Or.inl ⟨T,q,fun v => by rw [degPerm p]; exact cl _,p.length_eq.trans len,
    fun e => by rw [←p.length_eq,e] at len; simp at len⟩

/-- Puncturing at index 0 leaves the required trace between the two
    specified ports. The external tree contributes four further edges. -/
theorem sharpOdd (hp : Plant m t d) (hs : s.1 = 0) (hu : u.1 = 1)
    (hz : s.2 0 = 0)
    (sub : (bare m t ++ planted m d).Subperm (ring (s::u::ss))) :
    (piece s u ss 0).Sharp (2*d+5) := by
  obtain ⟨C,hc,cl,len⟩ := hp.arc
  have h : (remove (R 0 0) (L 0 0) (bare m t ++ planted m d)).Subperm (piece s u ss 0).es := by
    change List.Subperm _ (remove (R s.1 0) (L s.1 0) _)
    rw [hs]
    exact List.Subperm.filter _ sub
  obtain ⟨T,p,q⟩ := hc.subperm.trans h
  refine Or.inr ⟨T,q,?_,by rw [p.length_eq,len]⟩
  have rot : finRotate m 0 = 1 := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact finRotate_apply_zero
  intro v
  simp only [instEq]
  change Even (deg T v + [L s.1 (finRotate m 0),R u.1 (s.2 0)].count v)
  rw [degPerm p,rot,hs,hu,hz]
  exact cl v

#print axioms sharpEven
#print axioms sharpOdd
end CubicRing
