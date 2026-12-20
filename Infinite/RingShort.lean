import RingChoose
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {F : Action m} {s t : Layer m} {xs ys : List (Layer m)}
variable {X Y : Slots m 4} {i j a b c d e f g h r u v w : Fin m}

theorem sameApp {p q : EL m} {f : V m → Bool} :
    Same f (p ++ q) ↔ Same f p ∧ Same f q := constApp ..
theorem reachApp {p q : EL m} {f : V m → Bool} {x : V m} :
    Reaches f (p ++ q) x ↔ Reaches f p x ∨ Reaches f q x := by
  unfold Reaches
  simp only [List.mem_append]
  grind
theorem sameRoute {k : ℕ} {A B : Fin k → V m} {f : V m → Bool} :
    Same f (routePairs A B) ↔ ∀ i, f (A i) = f (B i) := by
  constructor
  · intro h i
    exact h _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  · intro h e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact h i

theorem through (nd : (vertices (both s xs t ys)).Nodup)
    {p q : EL m} {l n : Fin 4} (hU : Strip s xs t.1 X Y p)
    {vw : v ≠ w} {ru : r ≠ u}
    (hV : Strip t ys s.1 (two v w vw) (two r u ru) q)
    (hA : Quad a b c d) (hB : Quad e f g h)
    (hX : Set.range hA.slots = Set.range X) (hY : Set.range hB.slots = Set.range Y)
    (hs : Start s.1 i a b c d r u) (ht : Finish t.1 j e f g h v w)
    (gl : Y l = g) (hn : Y n = h)
    (hc : CloseThrough X a b c d (X l) (X n)) :
    Solved s xs t ys i j := by
  obtain ⟨_,sa,ha⟩ := hs
  obtain ⟨_,sb,hb⟩ := ht
  have hq := hV.net
  simp [routePairs,two] at hq
  apply joinTwo ha hU.net hb hq nd
  · intro x
    simp only [degApp,routePairs,deg_pairs]
    have lx : (labels fun j => L s.1 (X j)).count x =
        [L s.1 a,L s.1 b,L s.1 c,L s.1 d].count x :=
      (labelsRange hX.symm (L s.1)).count_eq x
    have ly : (labels fun j => R t.1 (Y j)).count x =
        [R t.1 e,R t.1 f,R t.1 g,R t.1 h].count x :=
      (labelsRange hY.symm (R t.1)).count_eq x
    simp only [List.count_append,lx,ly]
    simp only [degCons,degNil,List.count_cons,List.count_nil,beq_iff_eq]
    omega
  · intro z hz x y rx ry
    simp only [sameApp,sameRoute,sameCons,sameNil,and_true] at hz
    obtain ⟨⟨⟨⟨hab,hr,hu⟩,hs⟩,hef,hg,hh⟩,hvr,hwu⟩ := hz
    have lg : z (L s.1 (X l)) = z (R t.1 g) := gl ▸ hs l
    have nh : z (L s.1 (X n)) = z (R t.1 h) := hn ▸ hs n
    have all := hc (fun x => z (L s.1 x)) hab
      (hr.symm.trans (hvr.symm.trans (hg.symm.trans lg.symm)))
      (hu.symm.trans (hwu.symm.trans (hh.symm.trans nh.symm)))
    have val (k : Fin 4) : z (L s.1 (X k)) = z (L s.1 a) := all _ ⟨k,rfl⟩
    have out (k : Fin 4) : z (R t.1 (Y k)) = z (L s.1 a) := (hs k).symm.trans (val k)
    have right (w : Fin m) (hw : w ∈ Set.range hB.slots) : z (R t.1 w) = z (L s.1 a) := by
      rw [hY] at hw
      obtain ⟨k,rfl⟩ := hw
      exact out k
    have ze := right e ⟨0,rfl⟩
    have zg := right g ⟨2,rfl⟩
    have zh := right h ⟨3,rfl⟩
    have eq (w : V m)
        (h : Reaches z (routePairs (fun i => L s.1 (X i)) (fun i => R t.1 (Y i))) w) :
        z w = z (L s.1 a) := by
      obtain ⟨_,hw,hw'⟩ := h
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
      exact hw'.trans (val k)
    simp only [reachApp,reachCons,reachNil,or_false] at rx ry
    grind

/-- The forward run may be empty. Choose four positions covering the
    two forced positions at each end after transport by the links.
    The actual correspondence of paths can differ from that transport.
    Choose a start cap meeting one of the two unpaired far ends, then
    order the two return paths to join the entire circuit. -/
theorem shortCase (hf : CutSpec F) (hm : 5 ≤ m) (un : Universal F ys)
    (nd : (vertices (both s xs t ys)).Nodup) (i j : Fin m) : Solved s xs t ys i j := by
  let π := s.2.trans (transport xs)
  obtain ⟨x,y,h0,hj,hk⟩ := quadExists hm i (finRotate m i)
    (π.symm j) (π.symm ((finRotate m).symm j)) (rNe hm i).symm
  let X := h0.slots
  obtain ⟨Y,p,hp,r⟩ := plain_strip hf (by decide : 1 ≤ 4) s xs t.1 X
  have rt : ∀ j : Fin m, π.symm j ∈ Set.range X → j ∈ Set.range Y := by
    rintro v ⟨u,hu⟩
    rw [r]
    exact ⟨u,π.eq_symm_apply.mp hu⟩
  obtain ⟨e,f,g,h,v,w,hB,hY,ht⟩ := pickFinish hf hm t.1 (rt j hj) (rt _ hk)
  have sub : Set.range hB.slots ⊆ Set.range Y := hY.subset
  obtain ⟨l,gl⟩ := sub (show g ∈ Set.range hB.slots from ⟨2,rfl⟩)
  obtain ⟨n,hn⟩ := sub (show h ∈ Set.range hB.slots from ⟨3,rfl⟩)
  have ng : X l ≠ X n := X.injective.ne (fun eq =>
    hB.2.2.2.2.2 (gl.symm.trans ((congrArg Y eq).trans hn)))
  obtain ⟨a,b,c,d,r,u,hA,hX,hs,hc⟩ :=
    pickStart hf hm s.1 h0 (X:=X) rfl (u:=X l) (v:=X n) ⟨l,rfl⟩ ⟨n,rfl⟩ ng
  rcases hc with hcl|hcl
  · obtain ⟨q,hq⟩ := un.strip hf (by decide : 1 ≤ 2) (by decide)
      t s.1 (two v w ht.1) (two r u hs.1)
    exact through nd hp hq hA hB hX hY hs ht gl hn hcl
  · have hB' : Quad e f h g := by unfold Quad at hB ⊢; grind
    have hy' : Set.range hB'.slots = Set.range Y := by
      rw [←hY]; apply Set.ext; intro z; rw [quad_in,quad_in]; grind
    have ht' : Finish t.1 j e f h g w v := by
      obtain ⟨vw,es,u⟩ := ht
      exact ⟨vw.symm,es,u.pairPerm (.cons _ (.swap _ _ []))⟩
    obtain ⟨q,hq⟩ := un.strip hf (by decide : 1 ≤ 2) (by decide)
      t s.1 (two w v ht'.1) (two r u hs.1)
    exact through nd hp hq hA hB' hX hy' hs ht' hn gl hcl

end CubicRing
