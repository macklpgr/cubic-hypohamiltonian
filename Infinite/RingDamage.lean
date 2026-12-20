import RingSlots
namespace CubicRing
open Cubic Equiv
variable {m k t : ℕ} {F : Action m} {e p : EL m} {d : VL m} {b : Bool} {X : Slots m k}

@[simp] theorem RLne (i j : Fin m) (s t : ℕ) : R s i ≠ L t j := by simp [L,R]
@[simp] theorem LRne (i j : Fin m) (s t : ℕ) : L s i ≠ R t j := by simp [L,R]
@[simp] theorem Leq (i j : Fin m) (t : ℕ) : L t i = L t j ↔ i=j := by simp [L]
@[simp] theorem Req (i j : Fin m) (t : ℕ) : R t i = R t j ↔ i=j := by simp [R]

theorem Net.eraseR (h : Net (cycle m t) (layerVs m t) [] [] p (chosen t b X))
    (hm : 5 ≤ m) (i : Fin m) (hp : deg p (R t i) = 1) :
    ∃ e, Net (cycle m t) (layerVs m t) [] [R t i]
       (rep (R t i) (L t (shift (!b) i)) p) e ∧ e.Sublist (chosen t b X) :=
  h.peel' _ _ (RLne _ _ _ _) hp (by simp [layerR]) rfl (.inl (cEdge hm _ _ _ _))

theorem Net.eraseL (h : Net (cycle m t) (layerVs m t) [] d p e)
    (sub : e.Sublist (chosen t b X)) (j : Fin m) (hj : ∃ a, shift b (X a) = j)
    (hp : deg p (L t j) = 1) (hd : d.count (L t j) = 0) :
    ∃ e', Net (cycle m t) (layerVs m t) [] (L t j::d)
       (rep (L t j) (R t ((shift (!b)).symm j)) p) e' := by
  have hc : deg e (L t j) = 1 := by
    have := h.dd (L t j)
    simp [hp,hd,layerL] at this
    omega
  obtain ⟨a,ha,hor⟩ := deg1edge hc
  obtain ⟨x,c,rfl⟩ : ∃ x c, a = (R t x,L t (shift c x)) := by
    have h₁ := (List.mem_filter.mp (sub.subset ha)).1
    rcases List.mem_append.mp h₁ with hh|hh
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hh
      exact ⟨x,false,rfl⟩
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hh
      exact ⟨x,true,rfl⟩
  have eq : shift c x = j := by simpa using hor
  have n : c ≠ b := by
    rintro rfl
    obtain ⟨a,hj⟩ := hj
    have xx : X a = x := (shift c).injective (hj.trans eq.symm)
    have := (List.mem_filter.mp (sub.subset ha)).2
    simp only [Bool.not_eq_true',decide_eq_false_iff_not] at this
    exact this ⟨a,by rw [xx]⟩
  have cb : c = !b := by cases b <;> cases c <;> simp_all
  rw [cb] at eq
  have hz : (R t ((shift (!b)).symm j),L t j) ∈ e := by
    rw [←eq,symm_apply_apply,←cb]
    exact ha
  obtain ⟨e',h',_⟩ := h.peel _ _ (LRne _ _ _ _) hc hp (Or.inr hz)
  exact ⟨e',h'⟩

def Local (t : ℕ) (holes : VL m) (p : EL m) :=
  ∃ e, Net (cycle m t) (layerVs m t) [] holes p e

variable (hf : CutSpec F) (hm : 5 ≤ m)
include hf hm

theorem damageR2 (t : ℕ) (i x : Fin m) (h : i ≠ x) :
    Local t [R t i] [(L t (finRotate m i),L t x),(R t x,L t i)] := by
  have a := fromCut hf (by decide : 1 ≤ 2) t false (two i x h)
  obtain ⟨h0,h1⟩ := swapTwo hf false i x h
  simp only [routePairs,labels2,h0,h1] at a
  change Net _ _ _ _ [(R t i,L t x),(R t x,L t i)] _ at a
  obtain ⟨e,he,_⟩ := a.eraseR hm i (by simp [h.symm])
  exact ⟨e,by simpa [rep,repl,h.symm,shift] using he⟩

omit hm in theorem damageL2 (t : ℕ) (j y : Fin m) (h : j ≠ y) :
    Local t [L t j] [(R t j,L t y),(R t y,R t ((finRotate m).symm j))] := by
  have a := fromCut hf (by decide : 1 ≤ 2) t false (two j y h)
  obtain ⟨h0,h1⟩ := swapTwo hf false j y h
  simp only [routePairs,labels2,h0,h1] at a
  change Net _ _ _ _ [(R t j,L t y),(R t y,L t j)] _ at a
  obtain ⟨e,he⟩ := a.eraseL (.refl _) j ⟨0,rfl⟩ (by simp [h.symm]) rfl
  exact ⟨e,by simpa [rep,repl,h.symm,shift] using he⟩

theorem damageBoth (t : ℕ) (i j : Fin m) (b : Bool) (h : i ≠ j)
    (nn : shift (!b) i ≠ shift b j) :
    Local t [L t (shift b j),R t i]
      [(L t (shift (!b) i),R t ((shift (!b)).symm (shift b j))),(R t j,L t (shift b i))] := by
  have a := fromCut hf (by decide : 1 ≤ 2) t b (two i j h)
  obtain ⟨h0,h1⟩ := swapTwo hf b i j h
  simp only [routePairs,labels2,h0,h1] at a
  change Net _ _ _ _ [(R t i,L t (shift b j)),(R t j,L t (shift b i))] _ at a
  obtain ⟨e,he,hs⟩ := a.eraseR hm i (by simp [h.symm])
  simp only [rep,List.map_cons,List.map_nil,repl,ite_true,LRne,Req,h.symm,ite_false] at he
  obtain ⟨e',he'⟩ := he.eraseL hs (shift b j) ⟨1,rfl⟩ (by simp [nn,h]) (by simp)
  exact ⟨e',by simpa [rep,repl,nn,h] using he'⟩

theorem damageAdjacent (t : ℕ) (i : Fin m) (b : Bool) :
    Local t [L t (shift b i),R t i]
      [(L t (shift (!b) i),R t ((shift (!b)).symm (shift b i)))] := by
  have nn : shift (!b) i ≠ shift b i := by
    cases b
    · exact rNe hm i
    · exact (rNe hm i).symm
  have a := fromCut hf (by decide : 1 ≤ 1) t b (one i)
  simp only [routePairs,labels1,single hf] at a
  change Net _ _ _ _ [(R t i,L t (shift b i))] _ at a
  obtain ⟨e,he,hs⟩ := a.eraseR hm i (by simp)
  simp only [rep,List.map_cons,List.map_nil,repl,ite_true,LRne,ite_false] at he
  obtain ⟨e',he'⟩ := he.eraseL hs (shift b i) ⟨0,rfl⟩ (by simp [nn]) (by simp)
  exact ⟨e',by simpa [rep,repl,nn] using he'⟩
end CubicRing
