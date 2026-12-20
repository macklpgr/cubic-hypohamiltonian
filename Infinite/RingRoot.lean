import RingBoundary
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {F : Action m} {t : ℕ} {i p : Fin m}
variable {A e pairs : EL m} {vs holes : VL m}

theorem flipValue {u : V m} (h : deg e u = 0) (f : V m → Bool) (v : Bool)
    (hc : ConstOn e f) : ConstOn e (fun x => if x=u then v else f x) := by
  intro a ha
  obtain ⟨a1,a2⟩ := noIncident h a ha
  simp [a1,a2,hc a ha]

theorem Net.pluck (u : V m) (h : Net A vs [] holes ((u,u)::pairs) e)
    (hc : vs.count u = 1) (hp : deg pairs u = 0) :
    Net A vs [] (u::holes) pairs e := by
  have hd := h.dd u
  simp [hc,hp] at hd
  have zd : deg e u = 0 := by omega
  refine ⟨h.sub,?_,?_⟩
  · intro v
    have h1 := h.dd v
    simp only [degCons,List.count_cons,beq_iff_eq] at h1 ⊢
    omega
  · intro f hf
    refine ⟨((sameCons ..).mp (h.cc f hf).1).2,?_⟩
    intro w hw hz
    rw [List.mem_cons,not_or] at hz
    have a := (h.cc _ (flipValue zd f (!f w) hf)).2 w hw hz.2
    rw [reachCons] at a
    rcases a with eq|⟨p,hp',eq⟩
    · simp [hz.1] at eq
    · exact ⟨p,hp',by simpa [hz.1,(noIncident hp p hp').1] using eq⟩

theorem twin (hf : CutSpec F) (hm : 5 ≤ m) (t : ℕ)
    (h : i ≠ p) :
    Local t [L t i,R t i]
      [(L t (finRotate m i),L t p),(R t p,R t ((finRotate m).symm i))] := by
  have a := fromCut hf (by decide : 1 ≤ 2) t false (two i p h)
  obtain ⟨h0,h1⟩ := swapTwo hf false i p h
  simp only [routePairs,labels2,h0,h1] at a
  change Net _ _ _ _ [(R t i,L t p),(R t p,L t i)] _ at a
  obtain ⟨e,he,hs⟩ := a.eraseR hm i (by simp [h.symm])
  simp only [rep,List.map_cons,List.map_nil,repl,ite_true,LRne,Req,h.symm,ite_false] at he
  have h' : shift true i ≠ i := rNe hm i
  obtain ⟨e',he'⟩ := he.eraseL hs i ⟨0,rfl⟩ (by simp [h',h.symm]) (by simp)
  exact ⟨e',by simpa [rep,repl,h',h.symm] using he'⟩

theorem reversedTwin (hf : CutSpec F) (hm : 5 ≤ m) (t : ℕ)
    (h : i ≠ p) (h' : (finRotate m).symm i ≠ p) :
    Local t [L t i,R t i]
      [(R t ((finRotate m).symm i),L t (finRotate m p)),(R t p,L t (finRotate m i))] := by
  let j := (finRotate m).symm i
  have hj := pNe hm i
  let X := three i j p hj h h'
  have a := fromCut hf (by decide : 1 ≤ 3) t true X
  have z0 : X 0 = i := rfl
  have z1 : X 1 = j := rfl
  have z2 : X 2 = p := rfl
  have f0 : shift true i = finRotate m i := rfl
  have f1 : shift true j = i := apply_symm_apply _ _
  have f2 : shift true p = finRotate m p := rfl
  have nf : finRotate m p ≠ i := by
    intro e
    exact h' ((finRotate m).symm_apply_eq.mpr e.symm)
  have nn := rNe hm i
  have jn : j ≠ i := hj.symm
  rcases rotateThree hf true X with ⟨u,v,w⟩|⟨u,v,w⟩
  · simp only [routePairs,labels3,u,v,w,z0,z1,z2,f0,f1,f2] at a
    obtain ⟨e,he,_⟩ := a.eraseR hm i (by simp [h.symm,jn])
    simp [rep,repl,shift,h.symm,jn] at he
    exact ⟨e,he.pluck _ (layerL t i) (by simp [nf,nn])⟩
  · simp only [routePairs,labels3,u,v,w,z0,z1,z2,f0,f1,f2] at a
    obtain ⟨e,he,_⟩ := a.eraseR hm i (by simp [h.symm,jn])
    simp [rep,repl,shift,h.symm,jn] at he
    have hd := he.dd (L t i)
    simp [layerL,nf,nn] at hd
    have hz : deg e (L t i) = 0 := by omega
    have eq := (he.cc _ (flipValue hz (fun _ => false) true (by intro _ _; rfl))).1
    simp [nf] at eq
end CubicRing
