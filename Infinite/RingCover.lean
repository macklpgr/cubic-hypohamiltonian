import RingRoot
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {s t : Layer m} {ss : List (Layer m)}
variable {c d : VL m} {p e : EL m} {i : Fin m}

theorem Net.cover
    (h : Net (ring (s::t::ss)) (vertices (s::t::ss)) c d p e)
    (nd : (vertices (s::t::ss)).Nodup)
    (ps : Edges Port)
    (hd : ∀ v ∈ d, v = R s.1 i ∨ v = L s.1 i)
    (bal : ∀ z, deg p z + 2 * d.count z = 2 * c.count z +
       ((pins ps).map (rootPort s t (ss.getLastD t) i)).count z +
       2 * [R s.1 i,L s.1 i].count z)
    (cut : ∀ f, Same f p →
       (∀ e ∈ ps, f (rootPort s t (ss.getLastD t) i e.1) =
         f (rootPort s t (ss.getLastD t) i e.2)) ∧
       ∀ z, Reaches f p z → ∃ a ∈ pins ps, f z = f (rootPort s t (ss.getLastD t) i a)) :
    (piece s t ss i).Cover (piece s t ss i).vs ps := by
  have dd (z : V m) : deg e z + ((pins ps).map (rootPort s t (ss.getLastD t) i)).count z =
      2 * (((vertices (s::t::ss)).erase (R s.1 i)).erase (L s.1 i)).count z := by
    have b := bal z
    have de := h.dd z
    have h1 := countOne nd (allRv s (t::ss) i)
    have h2 := countOne nd (allLv s (t::ss) i)
    simp only [List.count_erase,List.count_cons,List.count_nil,beq_iff_eq] at b ⊢
    by_cases hr : R s.1 i = z
    · subst z; simp [-vertices_cons] at b ⊢; omega
    by_cases hl : L s.1 i = z
    · subst z; simp [-vertices_cons] at b ⊢; omega
    simp [hr,hl,-vertices_cons] at b ⊢
    omega
  have live (z : V m) (hz : z ∈ (piece s t ss i).vs) : z ≠ R s.1 i ∧ z ≠ L s.1 i := by
    have hx := List.count_pos_iff.mpr hz
    have n : (vertices (s::t::ss)).count z ≤ 1 := by rw [nd.count]; split <;> decide
    simp only [piece,List.count_erase,beq_iff_eq] at hx
    constructor <;> intro eq <;> subst z <;> simp [-vertices_cons] at hx <;> omega
  have zeroR : deg e (R s.1 i) = 0 := by
    have := dd (R s.1 i)
    simp only [List.count_erase,beq_iff_eq,ite_true,countOne nd (allRv s (t::ss) i)] at this
    omega
  have zeroL : deg e (L s.1 i) = 0 := by
    have := dd (L s.1 i)
    simp only [List.count_erase,beq_iff_eq,ite_true,countOne nd (allLv s (t::ss) i)] at this
    omega
  have er : remove (R s.1 i) (L s.1 i) e = e := by
    unfold remove
    apply List.filter_eq_self.mpr
    intro x hx
    exact decide_eq_true ⟨(noIncident zeroR x hx).1,(noIncident zeroR x hx).2,
      (noIncident zeroL x hx).1,(noIncident zeroL x hx).2⟩
  have sub : (remove (R s.1 i) (L s.1 i) e).Subperm (piece s t ss i).es :=
    List.Subperm.filter _ h.sub
  rw [er] at sub
  obtain ⟨a,ha,hs⟩ := sub
  refine ⟨a,hs,?_,?_⟩
  · intro v
    rw [degPerm ha]
    simp only [instEq]
    exact dd v
  · intro f hf
    obtain ⟨h0,h1⟩ := h.cc f (constPerm ha hf)
    obtain ⟨h2,h3⟩ := cut f h0
    refine ⟨h2,?_⟩
    intro v hv
    have hn := live v hv
    exact h3 v (h1 v (List.mem_of_mem_erase (List.mem_of_mem_erase hv))
      (fun he => (not_or.mpr hn) (hd v he)))

abbrev Cov (s t : Layer m) (ss : List (Layer m)) (i : Fin m) (ps : Edges Port) :=
  (piece s t ss i).Cover (piece s t ss i).vs ps

theorem glueRoot {a b : EL m} {e' : EL m}
    (ha : Net (cycle m s.1) (layerVs m s.1) [] [L s.1 i,R s.1 i] a e)
    (hb : Net (seg s (t::ss) s.1) (vertices (t::ss)) c d b e') :
    Net (ring (s::t::ss)) (vertices (s::t::ss)) c (L s.1 i::R s.1 i::d)
      (a ++ b) (e ++ e') := by
  rw [ring_eq,vertices_cons]
  simpa only [List.nil_append,List.cons_append] using ha.app hb

end CubicRing
