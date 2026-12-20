import RingFour
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {F : Action m} {X : Slots m 4} {i j x y : Fin m}

theorem Net.pairPerm {a b : EL m} {vs c d : VL m} {p q : EL m}
    (h : Net a vs c d p b) (perm : p.Perm q) : Net a vs c d q b := by
  refine ⟨h.sub,fun v => by rw [←degPerm perm]; exact h.dd v,?_⟩
  intro f hc
  obtain ⟨hc',hr⟩ := h.cc f hc
  refine ⟨constPerm perm hc',?_⟩
  intro v hv hz
  obtain ⟨e,he,he'⟩ := hr v hv hz
  exact ⟨e,perm.mem_iff.mp he,he'⟩

/-- A start cap connects the first two positions; the remainder connect to r,s. -/
def Start (t : ℕ) (i a b c d r s : Fin m) : Prop :=
  r ≠ s ∧ Local t [R t i] [(L t a,L t b),(R t r,L t c),(R t s,L t d)]
def Finish (t : ℕ) (j a b c d r s : Fin m) : Prop :=
  r ≠ s ∧ Local t [L t j] [(R t a,R t b),(R t c,L t r),(R t d,L t s)]

theorem starts (hf : CutSpec F) (hm : 5 ≤ m) (t : ℕ) (w : Bool)
    (h : Quad (shift (!w) i) (shift w i) x y) :
    ∃ b c r s, (b=x ∧ c=y ∨ b=y ∧ c=x) ∧
      Start t i (shift (!w) i) b c (shift w i) r s := by
  let p := (shift w).symm x
  let q := (shift w).symm y
  have hp : i ≠ p := fun eq => h.2.2.2.1 ((shift w).eq_symm_apply.mp eq)
  have hq : i ≠ q := fun eq => h.2.2.2.2.1 ((shift w).eq_symm_apply.mp eq)
  have hpq : p ≠ q := (shift w).symm.injective.ne h.2.2.2.2.2
  let W := three i p q hp hq hpq
  have a := fromCut hf (by decide : 1 ≤ 3) t w W
  have ep : shift w p = x := (shift w).apply_symm_apply _
  have eq : shift w q = y := (shift w).apply_symm_apply _
  have e0 : W 0 = i := rfl
  have e1 : W 1 = p := rfl
  have e2 : W 2 = q := rfl
  rcases rotateThree hf w W with ⟨z0,z1,z2⟩|⟨z0,z1,z2⟩
  · simp only [routePairs,labels3,z0,z1,z2,e0,e1,e2,ep,eq] at a
    obtain ⟨e,he,_⟩ := a.eraseR hm i (by simp [hp.symm,hq.symm])
    simp [rep,repl,hp.symm,hq.symm] at he
    exact ⟨x,y,p,q,Or.inl ⟨rfl,rfl⟩,hpq,e,he⟩
  · simp only [routePairs,labels3,z0,z1,z2,e0,e1,e2,ep,eq] at a
    obtain ⟨e,he,_⟩ := a.eraseR hm i (by simp [hp.symm,hq.symm])
    simp [rep,repl,hp.symm,hq.symm] at he
    exact ⟨y,x,q,p,Or.inr ⟨rfl,rfl⟩,hpq.symm,e,he.pairPerm (.cons _ (.swap _ _ []))⟩

theorem finishes (hf : CutSpec F) (t : ℕ)
    (h : Quad j ((finRotate m).symm j) x y) :
    ∃ a b c d r s, (a=y ∧ b=(finRotate m).symm j ∧ c=j ∧ d=x ∨
      a=x ∧ b=(finRotate m).symm j ∧ c=j ∧ d=y) ∧ Finish t j a b c d r s := by
  let W := three j x y h.2.1 h.2.2.1 h.2.2.2.2.2
  have a := fromCut hf (by decide : 1 ≤ 3) t false W
  have e0 : W 0 = j := rfl
  have e1 : W 1 = x := rfl
  have e2 : W 2 = y := rfl
  have h1 := h.2.1.symm
  have h2 := h.2.2.1.symm
  have h3 := h.2.2.2.2.2
  rcases rotateThree hf false W with ⟨z0,z1,z2⟩|⟨z0,z1,z2⟩
  · simp only [routePairs,labels3,z0,z1,z2,e0,e1,e2,shift,Bool.false_eq_true,
      ite_false,refl_apply] at a
    obtain ⟨e,he⟩ := a.eraseL (.refl _) j ⟨0,rfl⟩ (by simp [h1,h2]) rfl
    simp [rep,repl,h1,h2,shift] at he
    exact ⟨y,_,j,x,x,y,Or.inl ⟨rfl,rfl,rfl,rfl⟩,h3,e,
      he.pairPerm ((List.Perm.cons _ (.swap _ _ [])).trans (.swap _ _ [_]))⟩
  · simp only [routePairs,labels3,z0,z1,z2,e0,e1,e2,shift,Bool.false_eq_true,
      ite_false,refl_apply] at a
    obtain ⟨e,he⟩ := a.eraseL (.refl _) j ⟨0,rfl⟩ (by simp [h1,h2]) rfl
    simp [rep,repl,h1,h2,shift] at he
    exact ⟨x,_,j,y,y,x,Or.inr ⟨rfl,rfl,rfl,rfl⟩,h3.symm,e,
      he.pairPerm (.swap _ _ [_])⟩

end CubicRing
