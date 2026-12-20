import RingCaps
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {F : Action m} {X : Slots m 4} {i j x y : Fin m}

theorem quad_in {a b c d : Fin m} (h : Quad a b c d) (w : Fin m) :
    w ∈ Set.range h.slots ↔ w=a ∨ w=b ∨ w=c ∨ w=d := inside4

def CloseThrough (X : Slots m 4) (a b c d u v : Fin m) :=
  ∀ f : Fin m → Bool, f a = f b → f c = f u → f d = f v →
    ∀ w ∈ Set.range X, f w = f a

theorem two_choices {a b c d u v : Fin m}
    (h : Quad a b c d) (hX : Set.range h.slots = Set.range X)
    (hu : u ∈ Set.range X) (hv : v ∈ Set.range X)
    (cap : u=a ∨ u=b ∨ v=a ∨ v=b) :
    CloseThrough X a b c d u v ∨ CloseThrough X a b c d v u := by
  rw [←hX,quad_in] at hu hv
  unfold CloseThrough
  rw [←hX]
  simp only [quad_in]
  by_cases z : u = a ∨ u = b
  · by_cases z' : v=d
    · right
      intro f h1 h2 h3 w hw; grind
    · left
      intro f h1 h2 h3 w hw; grind
  · by_cases z' : u=d
    · left
      intro f h1 h2 h3 w hw; grind
    · right
      intro f h1 h2 h3 w hw; grind

theorem pickStart (hf : CutSpec F) (hm : 5 ≤ m) (t : ℕ)
    (hx : Quad i (finRotate m i) x y)
    (hX : Set.range hx.slots = Set.range X)
    {u v : Fin m} (hu : u ∈ Set.range X) (hv : v ∈ Set.range X) (hne : u ≠ v) :
    ∃ (a b c d r s : Fin m) (h : Quad a b c d), Set.range h.slots = Set.range X ∧
      Start t i a b c d r s ∧
      (CloseThrough X a b c d u v ∨ CloseThrough X a b c d v u) := by
  let j := finRotate m i
  have h : Quad j i x y := by change Quad i j x y at hx; unfold Quad at *; grind
  obtain ⟨a,b,r,s,h1,ha⟩ := starts hf hm t false (i:=i) h
  obtain ⟨c,d,p,q,h2,hc⟩ := starts hf hm t true (i:=i) hx
  have hA : Quad j a b i := by unfold Quad at h ⊢; grind
  have hB : Quad i c d j := by unfold Quad at h ⊢; grind
  have XA : Set.range hA.slots = Set.range X := by
    rw [←hX]
    apply Set.ext; intro w
    rw [quad_in,quad_in]
    change (_ ↔ w=i ∨ w=j ∨ w=x ∨ w=y)
    grind
  have XB : Set.range hB.slots = Set.range X := by
    rw [←hX]
    apply Set.ext; intro w
    rw [quad_in,quad_in]
    change (_ ↔ w=i ∨ w=j ∨ w=x ∨ w=y)
    grind
  by_cases z : u=j ∨ u=a ∨ v=j ∨ v=a
  · exact ⟨_,_,_,_,r,s,hA,XA,ha,two_choices hA XA hu hv z⟩
  · have y : u=i ∨ u=c ∨ v=i ∨ v=c := by
      rw [←XA,quad_in] at hu hv
      grind
    exact ⟨_,_,_,_,p,q,hB,XB,hc,two_choices hB XB hu hv y⟩

theorem pickFinish (hf : CutSpec F) (hm : 5 ≤ m) (t : ℕ)
    (hj : j ∈ Set.range X) (hj' : (finRotate m).symm j ∈ Set.range X) :
    ∃ (a b c d r s : Fin m) (h : Quad a b c d), Set.range h.slots = Set.range X ∧
      Finish t j a b c d r s := by
  obtain ⟨x,y,h,hx⟩ := ordered4 (pNe hm j) hj hj'
  obtain ⟨a,b,c,d,r,s,perm,hf⟩ := finishes hf t h
  have q : Quad a b c d := by unfold Quad at h ⊢; grind
  refine ⟨_,_,_,_,r,s,q,?_,hf⟩
  rw [←hx]
  apply Set.ext; intro w; rw [quad_in,quad_in]; grind

end CubicRing
