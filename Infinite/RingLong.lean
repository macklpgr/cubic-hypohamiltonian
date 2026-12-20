import RingClose
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {F : Action m} {s t : Layer m} {xs ys : List (Layer m)}
abbrev both (s : Layer m) (xs : List (Layer m)) (t : Layer m) (ys : List (Layer m)) :=
  s :: (xs ++ t :: ys)
abbrev Solved (s : Layer m) (xs : List (Layer m)) (t : Layer m)
    (ys : List (Layer m)) (i j : Fin m) :=
  Ham (((vertices (both s xs t ys)).erase (R s.1 i)).erase (L t.1 j)) (ring (both s xs t ys))

theorem joinTwo {i j : Fin m} {a b c d p q r z : EL m} {u v : VL m}
    (ha : Net (cycle m s.1) (layerVs m s.1) [] [R s.1 i] p a)
    (hb : Net (seg s xs t.1) (vertices xs) u [] q b)
    (hc : Net (cycle m t.1) (layerVs m t.1) [] [L t.1 j] r c)
    (hd : Net (seg t ys s.1) (vertices ys) v [] z d)
    (nd : (vertices (both s xs t ys)).Nodup)
    (bal : ∀ x, deg (p ++ q ++ r ++ z) x = 2 * (u ++ v).count x)
    (cl : ∀ f, Same f (p ++ q ++ r ++ z) → ∀ x y, Reaches f (p ++ q ++ r ++ z) x →
        Reaches f (p ++ q ++ r ++ z) y → f x = f y) : Solved s xs t ys i j := by
  have w := ha.app (hb.app (hc.app hd))
  simp only [List.nil_append,List.cons_append,List.append_nil,
    ←seg_append,←ring_eq] at w
  have hvs : vertices (both s xs t ys) =
      layerVs m s.1 ++ (vertices xs ++ (layerVs m t.1 ++ vertices ys)) := by simp [both]
  rw [←hvs] at w
  have hL : L t.1 j ∈ vertices (both s xs t ys) := by
    rw [hvs]
    exact List.mem_append_right _ (List.mem_append_right _ (vertices_cons t ys ▸ allLv t ys j))
  apply w.ham _ _ (RLne _ _ _ _) (allRv ..) hL nd
  · simp
  · intro x
    simp only [List.append_assoc] at bal
    rw [bal x]
  · simpa only [List.append_assoc] using cl

theorem pNe (hm : 5 ≤ m) (x : Fin m) : x ≠ (finRotate m).symm x := by
  intro e
  exact rNe hm x ((congrArg (finRotate m) e).trans (apply_symm_apply _ _))

theorem escape (hm : 5 ≤ m) (a b c d : Fin m) :
    ∃ x : Fin m, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  have h : ¬ (Finset.univ : Finset (Fin m)) ⊆ {a,b,c,d} := by
    intro w
    have t := Finset.card_le_card w
    rw [Finset.card_univ,Fintype.card_fin] at t
    have s := Finset.card_insert_le a ({b,c,d} : Finset (Fin m))
    have u := Finset.card_insert_le b ({c,d} : Finset (Fin m))
    have v := Finset.card_insert_le c ({d} : Finset (Fin m))
    rw [Finset.card_singleton] at v
    omega
  obtain ⟨x,_,ne⟩ := Finset.not_subset.mp h
  exact ⟨x,by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using ne⟩

/-- A single path on the return run avoids the two forbidden indices
    at each end. The forward run then routes three prescribed paths. -/
theorem longCase (hf : CutSpec F) (hm : 5 ≤ m) (h : Universal F xs)
    (nd : (vertices (both s xs t ys)).Nodup) (i j : Fin m) : Solved s xs t ys i j := by
  let u := finRotate m i
  let v := (finRotate m).symm j
  let π := t.2.trans (transport ys)
  obtain ⟨y,yj,yv,py,pu⟩ := escape hm j v (π.symm i) (π.symm u)
  let x := π y
  have xi : x ≠ i := by exact fun e => py ((π.eq_symm_apply).mpr e)
  have xu : x ≠ u := by exact fun e => pu ((π.eq_symm_apply).mpr e)
  obtain ⟨d',d,hd,ran⟩ := plain_strip hf (by decide : 1 ≤ 1) t ys s.1 (one y)
  have eq : d' = one x := by
    apply Function.Embedding.ext; intro k
    have hh : d' k ∈ Set.range d' := ⟨k,rfl⟩
    rw [ran] at hh
    obtain ⟨_,hh⟩ := hh
    exact hh.symm
  rw [eq] at hd
  obtain ⟨a,ha⟩ := damageR2 hf hm s.1 i x xi.symm
  obtain ⟨c,hc⟩ := damageL2 hf t.1 j y yj.symm
  obtain ⟨b,hb⟩ := h.strip hf (by decide : 1 ≤ 3) (by decide) s t.1
    (three i u x (rNe hm i).symm xi.symm xu.symm)
    (three y j v yj yv (pNe hm j))
  have hb' := hb.net
  have hd' := hd.net
  simp [labels3,routePairs,three,u,v] at hb'
  simp [labels1,routePairs,one] at hd'
  apply joinTwo ha hb' hc hd' nd
  · intro w; simp only [List.cons_append,List.nil_append,degCons,degNil,List.count_cons,List.count_nil,beq_iff_eq]; omega
  · intro f hc r q hr hq
    simp at hc hr hq
    grind

end CubicRing
