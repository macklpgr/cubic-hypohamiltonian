import RingNet
namespace CubicRing
open Cubic Equiv
variable {m k : ℕ}
variable {A B p q e g : EL m} {vs ws c b d a : VL m}

theorem Net.app (h : Net A vs c d p e) (j : Net B ws b a q g) :
    Net (A ++ B) (vs ++ ws) (c ++ b) (d ++ a) (p ++ q) (e ++ g) := by
  refine ⟨subApp h.sub j.sub,?_,?_⟩
  · intro v
    simp only [degApp,List.count_append]
    have := h.dd v
    have := j.dd v
    omega
  · intro f hh
    obtain ⟨h1,h2⟩ := h.cc f ((constApp ..).mp hh).1
    obtain ⟨j1,j2⟩ := j.cc f ((constApp ..).mp hh).2
    constructor
    · exact (constApp ..).mpr ⟨h1,j1⟩
    intro v hv ha
    rw [List.mem_append,not_or] at ha
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨r,hr,eq⟩ := h2 v hv ha.1
      exact ⟨r,List.mem_append_left _ hr,eq⟩
    · obtain ⟨r,hr,eq⟩ := j2 v hv ha.2
      exact ⟨r,List.mem_append_right _ hr,eq⟩

@[simp] theorem sameCons (f : V m → Bool) (x y : V m) :
    Same f ((x,y)::p) ↔ f x = f y ∧ Same f p := by
  unfold Same
  rw [List.forall_mem_cons]

@[simp] theorem sameNil (f : V m → Bool) : Same f [] := by simp [Same]
@[simp] theorem reachCons (f : V m → Bool) (x y z : V m) :
    Reaches f ((x,y)::p) z ↔ f z = f x ∨ Reaches f p z := by
  unfold Reaches
  simp only [List.mem_cons]
  grind
@[simp] theorem reachNil (f : V m → Bool) (x : V m) : ¬ Reaches f [] x := by simp [Reaches]

theorem beqs {α : Type} (a b : BEq α) [@LawfulBEq α a] [@LawfulBEq α b] : a = b := by
  have h : @BEq.beq α a = @BEq.beq α b := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    exact (@beq_iff_eq α a _ x y).trans (@beq_iff_eq α b _ x y).symm
  cases a; cases b; congr

theorem instEq : @instBEqOfDecidableEq (V m) _ = (inferInstance : BEq (V m)) := beqs _ _

theorem countOne {vs : VL m} {v : V m} (h : vs.Nodup) (a : v ∈ vs) : vs.count v = 1 := by
  rw [h.count,if_pos a]

theorem Net.ham (h : Net A vs c d p e) (x y : V m) (hxy : x ≠ y)
    (hv : x ∈ vs) (hw : y ∈ vs) (nd : vs.Nodup)
    (hd : ∀ v ∈ d, v = x ∨ v = y)
    (bal : ∀ v, deg p v + 2 * d.count v = 2 * c.count v + 2 * [x,y].count v)
    (cl : ∀ f, Same f p → ∀ r s, Reaches f p r → Reaches f p s → f r = f s) :
    Ham ((vs.erase x).erase y) A := by
  unfold Ham; simp only [instEq]
  obtain ⟨u,hp,hs⟩ := h.sub
  refine ⟨u,hs,?_,?_⟩
  · intro v
    rw [degPerm hp]
    have hh := h.dd v
    have bb := bal v
    have xx := countOne nd hv
    have yy := countOne nd hw
    simp only [List.count_cons,List.count_nil,List.count_erase,beq_iff_eq] at *
    by_cases ax : x=v
    · subst v; simp [hxy.symm] at *; omega
    by_cases ay : y=v
    · subst v; simp [hxy] at *; omega
    simp [ax,ay] at *
    omega
  · intro f hf r hr s hs
    obtain ⟨hp',hc⟩ := h.cc f (constPerm hp hf)
    have ne : ∀ v ∈ (vs.erase x).erase y, v ∉ d := by
      intro v hv'
      have av := List.count_pos_iff.mpr hv'
      have hv1 : vs.count v ≤ 1 := by rw [nd.count]; split <;> decide
      intro hmem
      simp only [List.count_erase,beq_iff_eq] at av
      rcases hd v hmem with rfl|rfl <;> simp at av <;> omega
    exact cl f hp' _ _ (hc r (List.mem_of_mem_erase (List.mem_of_mem_erase hr)) (ne r hr))
      (hc s (List.mem_of_mem_erase (List.mem_of_mem_erase hs)) (ne s hs))

theorem Net.lift (h : Net A vs c d p e) (perm : A.Perm B) (perm' : vs.Perm ws) :
    Net B ws c d p e := by
  refine ⟨h.sub.trans perm.subperm,?_,?_⟩
  · intro v
    rw [←perm'.count_eq]
    exact h.dd v
  · intro f hc
    obtain ⟨x,y⟩ := h.cc f hc
    exact ⟨x,fun v hv => y v (perm'.mem_iff.mpr hv)⟩

theorem Net.peel' (h : Net A vs c d p e) (u w : V m) (ne : u ≠ w)
    (hp : deg p u = 1) (hv : vs.count u + c.count u = 1) (hd : d.count u = 0)
    (he : (u,w) ∈ e ∨ (w,u) ∈ e) :
    ∃ e', Net A vs c (u::d) (rep u w p) e' ∧ e'.Sublist e := by
  have := h.dd u
  exact h.peel u w ne (by omega) hp he

theorem layerL (t : ℕ) (x : Fin m) : (layerVs m t).count (L t x) = 1 := by
  rw [layerVs,List.count_append,countOne
    ((List.nodup_finRange m).map (show Function.Injective (L t : Fin m → V m) from
      fun _ _ h => congrArg (fun e : V m => e.2.2) h)) (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)]
  simp [List.count_eq_zero_of_not_mem (show L t x ∉ (List.finRange m).map (R t) by simp [L,R])]

theorem layerR (t : ℕ) (x : Fin m) : (layerVs m t).count (R t x) = 1 := by
  rw [layerVs,List.count_append,countOne
    ((List.nodup_finRange m).map (show Function.Injective (R t : Fin m → V m) from
      fun _ _ h => congrArg (fun e : V m => e.2.2) h)) (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)]
  simp [List.count_eq_zero_of_not_mem (show R t x ∉ (List.finRange m).map (L t) by simp [L,R])]

theorem deg1edge (h : deg e u = 1) : ∃ r ∈ e, r.1 = u ∨ r.2 = u := by
  have hv := List.count_pos_iff.mp (show 0 < (e.flatMap ends).count u by
    rw [countEq _ (@instBEqOfDecidableEq _ _)]
    unfold deg at h
    omega)
  obtain ⟨r,hr,hu⟩ := List.mem_flatMap.mp hv
  exact ⟨r,hr,by simpa [ends,eq_comm] using hu⟩
end CubicRing
