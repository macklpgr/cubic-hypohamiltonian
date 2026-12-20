import RingSplit
import CatalogueBound

/- Removing the remaining root of a Hamiltonian cycle gives a spanning
path. The cut argument uses parity to keep its two ends together. -/
namespace CubicRing
open Cubic

variable {m : ℕ}

private theorem parity_ends {F : EL m} {a b : V m} {alive : VL m}
    (hd : ∀ v, deg F v + [a,b].count v = 2 * alive.count v)
    {f : V m → Bool} (hc : ConstOn F f) : f a = f b := by
  by_contra hne
  let w (v : V m) := if f v = f a then 0 else F.length + 1
  have lip : CGCat.Lip w F := by
    intro e he
    simp [w,hc e he]
  have hodd : ∀ v, w v < F.length+1 →
      (CGCat.count F v + CGCat.mark v a) % 2 = 0 := by
    intro v hv
    have hb : b ≠ v := by
      rintro rfl
      simp [w,Ne.symm hne] at hv
    have hh := hd v
    simp only [List.count_cons,List.count_nil,beq_iff_eq,hb,ite_false] at hh
    rw [CGCat.count_deg]
    simp only [CGCat.mark,eq_comm (a:=v) (b:=a)]
    omega
  have hh := CGCat.escape lip (F.length+1) F a (List.Subset.refl _) hodd
  simp [w] at hh
  omega

private theorem noEdgesAt {F : EL m} {x : V m}
    (h : ∀ e ∈ F, e.1 ≠ x ∧ e.2 ≠ x) : deg F x = 0 := by
  induction F with
  | nil => simp
  | cons e F ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb⟩ := h (a,b) (by simp)
    simp only at ha hb
    have hF := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp [ha,hb,hF]

private theorem forcedStar {x a b : V m} (ha : a ≠ x) (hb : b ≠ x)
    {T : EL m} (hs : T.Sublist [(x,a),(b,x)]) (hd : deg T x = 2) :
    T = [(x,a),(b,x)] := by
  rcases List.sublist_cons_iff.mp hs with h|⟨U,rfl,h⟩
  · rcases List.sublist_cons_iff.mp h with h|⟨Z,rfl,h⟩
    · simp at h; simp [h] at hd
    · simp at h; simp [h,hb] at hd
  · rcases List.sublist_cons_iff.mp h with h|⟨Z,rfl,h⟩
    · simp at h; simp [h,ha] at hd
    · simp at h; simp [h]

/-- x is present and y is absent. All edges outside the piece are
either the two prescribed contacts at x, or incident to y. -/
private theorem extractRoot {P : Piece (V m)} {a b : Port} {W : VL m}
    {E D : EL m} {x y : V m}
    (hh : Ham W E) (nd : W.Nodup) (hx : x ∈ W) (hy : y ∉ W)
    (px : ∀ j, P.port j ≠ x)
    (off : ∀ e ∈ P.es, e.1 ≠ x ∧ e.2 ≠ x)
    (hd : ∀ e ∈ D, e.1 = y ∨ e.2 = y)
    (perm : E.Perm (P.es ++ [(x,P.port a),(P.port b,x)] ++ D)) :
    P.Cover (W.erase x) [(a,b)] := by
  unfold Ham at hh
  simp only [instEq] at hh
  obtain ⟨H,hs,hdeg,hcut⟩ := hh
  obtain ⟨G,hg,sub⟩ := hs.subperm.trans perm.subperm
  have hp : H.Perm G := hg.symm
  have hgy : deg G y = 0 := by rw [←degPerm hp,hdeg,List.count_eq_zero.mpr hy]
  obtain ⟨S,T,rfl,hs',ht'⟩ := List.sublist_append_iff.mp sub
  have ht : T = [] := by
    cases T with
    | nil => rfl
    | cons e T =>
      have ne := noIncident hgy e (List.mem_append_right _ List.mem_cons_self)
      exact False.elim ((not_or.mpr ne) (hd e (ht'.subset List.mem_cons_self)))
  subst T
  rw [List.append_nil] at hp
  obtain ⟨F,U,rfl,hf,hu⟩ := List.sublist_append_iff.mp hs'
  have hfx := noEdgesAt (F:=F) (fun e he => off e (hf.subset he))
  have hux : deg U x = 2 := by
    have h := hdeg x
    rw [degPerm hp,degApp,hfx,countOne nd hx] at h
    simpa using h
  have hu' := forcedStar (px a) (px b) hu hux
  subst U
  have hfdeg (v : V m) : deg F v + [P.port a,P.port b].count v =
      2 * (W.erase x).count v := by
    have h := hdeg v
    rw [degPerm hp,degApp] at h
    simp only [degCons,degNil,List.count_erase,List.count_cons,
      List.count_nil, beq_iff_eq] at h ⊢
    by_cases hv : x=v
    · subst v
      simp only [ite_true] at h ⊢
      omega
    · simp only [hv,ite_false] at h ⊢
      omega
  unfold Piece.Cover
  simp only [instEq]
  refine ⟨F,hf,?_,?_⟩
  · exact hfdeg
  · intro f hc
    have hab := parity_ends hfdeg hc
    have hg' : ConstOn (F ++ [(x,P.port a),(P.port b,x)]) (f ∘ repl x (P.port a)) := by
      intro e he
      rcases List.mem_append.mp he with h|h
      · obtain ⟨h1,h2⟩ := noIncident hfx e h
        simpa [repl,h1,h2] using hc e h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl <;> simp [repl,px,hab]
    constructor
    · intro e he
      rw [List.mem_singleton] at he
      subst e
      exact hab
    · intro v hv
      obtain ⟨hne,hv'⟩ := nd.mem_erase_iff.mp hv
      refine ⟨a,by simp [pins,ends],?_⟩
      have eq := hcut _ (constPerm hp.symm hg') v hv' x hx
      simpa [repl,hne] using eq

theorem extract {s t : Layer m} {ss : List (Layer m)} {i : Fin m}
    (hv : (piece s t ss i).Valid) (nd : (vertices (s::t::ss)).Nodup)
    (hr : RingDeletions s t ss i)
    (perm : (ring (s::t::ss)).Perm ((piece s t ss i).es ++
      spokes (R s.1 i) (L s.1 i) (piece s t ss i).port)) :
    ∀ v ∈ (piece s t ss i).vs,
      (piece s t ss i).Cover ((piece s t ss i).vs.erase v)
        [Cubic.others ((piece s t ss i).col v)] := by
  let P := piece s t ss i
  let W := vertices (s::t::ss)
  let x := R s.1 i
  let y := L s.1 i
  have hx : x ∈ W := allRv s (t::ss) i
  have hy : y ∈ W := allLv s (t::ss) i
  have ne : x ≠ y := RLne _ _ _ _
  have live : ∀ v ∈ P.vs, v ≠ x ∧ v ≠ y := by
    intro v hv
    obtain ⟨n1,hv'⟩ := (nd.erase x).mem_erase_iff.mp hv
    exact ⟨(nd.mem_erase_iff.mp hv').1,n1⟩
  have port : ∀ j, P.port j ≠ x ∧ P.port j ≠ y := fun j => live _ (hv.mem j)
  have off (e) (he : e ∈ P.es) : e.1 ≠ x ∧ e.2 ≠ x ∧ e.1 ≠ y ∧ e.2 ≠ y :=
    of_decide_eq_true (List.mem_filter.mp he).2
  intro d hd
  have dd := live _ hd
  have ham := hr d hd
  cases hcol : d.2.1 with
  | false =>
    have hroot : otherRoot s i d = x := by simp [otherRoot,hcol,x]
    rw [hroot] at ham
    have pn : (ring (s::t::ss)).Perm
        (P.es ++ [(y,P.port 2),(P.port 3,y)] ++ [(x,y),(x,P.port 0),(P.port 1,x)]) := by
      rw [List.append_assoc]
      exact perm.trans (List.Perm.append_left _ (List.perm_append_comm
        (l₁ := [(x,y),(x,P.port 0),(P.port 1,x)]) (l₂ := [(y,P.port 2),(P.port 3,y)])))
    have root : y ∈ (W.erase x).erase d :=
      (List.mem_erase_of_ne dd.2.symm).mpr ((List.mem_erase_of_ne ne.symm).mpr hy)
    have absent : x ∉ (W.erase x).erase d := by
      intro hx'
      exact ((nd.mem_erase_iff.mp (List.mem_of_mem_erase hx')).1) rfl
    have eq : (P.vs.erase d) = ((W.erase x).erase d).erase y :=
      List.erase_comm _ _
    have out : others (P.col d) = (2,3) := by simp [P,piece,hcol,others]
    change P.Cover (P.vs.erase d) [others (P.col d)]
    rw [eq,out]
    apply extractRoot ham ((nd.erase x).erase d) root absent
      (fun j => (port j).2) (fun e he => (off e he).2.2) _ pn
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp
  | true =>
    have hroot : otherRoot s i d = y := by simp [otherRoot,hcol,y]
    rw [hroot] at ham
    have pn : (ring (s::t::ss)).Perm
        (P.es ++ [(x,P.port 0),(P.port 1,x)] ++ [(x,y),(y,P.port 2),(P.port 3,y)]) := by
      rw [List.append_assoc]
      exact perm.trans (List.Perm.append_left _ (List.perm_middle
        (l₁ := [(x,P.port 0),(P.port 1,x)]) (a := (x,y))
        (l₂ := [(y,P.port 2),(P.port 3,y)])).symm)
    have root : x ∈ (W.erase y).erase d :=
      (List.mem_erase_of_ne dd.1.symm).mpr ((List.mem_erase_of_ne ne).mpr hx)
    have absent : y ∉ (W.erase y).erase d := by
      intro hy'
      exact ((nd.mem_erase_iff.mp (List.mem_of_mem_erase hy')).1) rfl
    have eq : (P.vs.erase d) = ((W.erase y).erase d).erase x := by
      change ((W.erase x).erase y).erase d = _
      rw [List.erase_comm x y,List.erase_comm x d]
    have out : others (P.col d) = (0,1) := by simp [P,piece,hcol,others]
    change P.Cover (P.vs.erase d) [others (P.col d)]
    rw [eq,out]
    apply extractRoot ham ((nd.erase y).erase d) root absent
      (fun j => (port j).1) (fun e he => ⟨(off e he).1,(off e he).2.1⟩) _ pn
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp

#print axioms extract
end CubicRing
