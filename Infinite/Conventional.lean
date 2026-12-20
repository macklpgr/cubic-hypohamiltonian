import ConventionalPath

namespace Cubic
open Conventional

variable {V : Type} [DecidableEq V] {E F : Edges V} {vs c : List V} {n g : ℕ}

private theorem high_sub (h : High g E) (s : F.Sublist E) : High g F :=
  fun G hG => h G (hG.trans s)

omit [DecidableEq V] in
private theorem selection_ne (h : SimpleCycle E c) (len : F.length = c.length) :
    F ≠ [] := by
  have := h.2.1
  intro eq
  rw [eq,List.length_nil] at len
  omega

/-- Any cyclic vertex order yields a connected, degree-two edge selection. -/
theorem Hamiltonian.ham (h : Hamiltonian vs E) : Ham vs E := by
  obtain ⟨l,p,cy⟩ := h
  obtain ⟨F,s,_,sp⟩ := selection cy
  refine ⟨F,s,?_,?_⟩
  · intro x
    rw [sp.degree,p.count_eq]
  · intro f hf x hx y hy
    exact sp.connected f hf x (p.symm.subset hx) y (p.symm.subset hy)

/-- In a nonempty vertex set, the cut certificate forces any cycle
    in its selected edges to visit every vertex. -/
theorem Ham.hamiltonian (h : Ham vs E) (nd : vs.Nodup) (ne : vs ≠ [])
    (hh : High g E) (hg : 4 ≤ g) : Hamiltonian vs E := by
  obtain ⟨F,s,d,con⟩ := h
  have sp : Spanning vs F := ⟨nd,d,con⟩
  have fn : F ≠ [] := by
    have eg : ∃ x, x ∈ vs := by
      cases vs with
      | nil => contradiction
      | cons x l => exact ⟨x,by simp⟩
    obtain ⟨x,hx⟩ := eg
    intro eq
    have hd := d x
    simp [eq,nd.count,hx] at hd
  obtain ⟨loop,un,rev⟩ := simple_of_high (high_sub hh s) hg
  obtain ⟨l,cy⟩ := cycle_exists (even_spanning sp) fn loop un rev
  obtain ⟨G,t,len,sp'⟩ := selection cy
  obtain ⟨T,p⟩ := t.exists_perm_append
  have full := saturated sp t (even_spanning sp') (selection_ne cy len)
  refine ⟨l,?_,enlarge cy s.subset⟩
  apply (List.perm_ext_iff_of_nodup cy.1 nd).mpr
  intro v
  constructor
  · intro hv
    have eq := d v
    rw [degree_perm p,degree_append,sp'.degree] at eq
    have pos := List.count_pos_iff.mpr hv
    exact List.count_pos_iff.mp (by omega)
  · intro hv
    have pos := full v hv
    rw [sp'.degree] at pos
    exact List.count_pos_iff.mp (by omega)

/-- The degree-parity lower bound applies to every simple cycle. -/
theorem High.lower (h : High g E) (cy : SimpleCycle E c) : g ≤ c.length := by
  obtain ⟨F,s,len,sp⟩ := selection cy
  rw [←len]
  exact h F s (even_spanning sp) (selection_ne cy len)

/-- Extract a simple cycle inside a minimum nonempty even selection.
    The lower bound forces equality of lengths. -/
theorem Exact.shortest (h : Exact g E) (hg : 4 ≤ g) :
    ∃ c, SimpleCycle E c ∧ c.length = g := by
  obtain ⟨hh,F,s,cl,len,ne⟩ := h
  obtain ⟨loop,nd,rev⟩ := simple_of_high (high_sub hh s) hg
  obtain ⟨c,cy⟩ := cycle_exists cl ne loop nd rev
  obtain ⟨G,t,le,_⟩ := selection cy
  have lo := (high_sub hh s).lower cy
  have hi := t.length_le
  exact ⟨c,enlarge cy s.subset,by omega⟩

/-- Convert all certificates for the *same* graph. The vertex and
    edge lists are unchanged. -/
theorem Witness.conventional (h : Witness n g vs E) (hg : 4 ≤ g) :
    ConventionalWitness n g vs E := by
  have hh := h.girth.1
  obtain ⟨loop,nd,rev⟩ := simple_of_high hh hg
  have verts : ∀ e ∈ E, e.1 ∈ vs ∧ e.2 ∈ vs := by
    intro e he
    obtain ⟨a,b⟩ := incident he
    rw [h.cubic] at a b
    exact ⟨List.count_pos_iff.mp (by omega),List.count_pos_iff.mp (by omega)⟩
  refine ⟨h.distinct,h.order,verts,loop,nd,rev,?_,h.girth.shortest hg,
    fun _ => hh.lower,fun hc => h.nonham hc.ham,?_⟩
  · intro x hx
    rw [h.cubic,h.distinct.count,if_pos hx]
  · intro x hx
    apply (h.deletions x hx).hamiltonian (h.distinct.erase x) _ hh hg
    have dx := h.cubic x
    rw [h.distinct.count,if_pos hx] at dx
    have pos : 0 < deg E x := by omega
    obtain ⟨e,he,_⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp pos)
    obtain ⟨ha,hb⟩ := verts e he
    have other : ∃ v, v ∈ vs.erase x := by
      by_cases hax : e.1 = x
      · have hbx : e.2 ≠ x := fun hbx => loop e he (hax.trans hbx.symm)
        exact ⟨e.2,(List.mem_erase_of_ne hbx).mpr hb⟩
      · exact ⟨e.1,(List.mem_erase_of_ne hax).mpr ha⟩
    obtain ⟨v,hv⟩ := other
    intro eq
    simp [eq] at hv

theorem ExistsGraph.conventional (h : ExistsGraph n g) (hg : 4 ≤ g) :
    ConventionalGraph n g := by
  obtain ⟨V,d,vs,es,w⟩ := h
  exact ⟨V,d,vs,es,w.conventional hg⟩

#print axioms ExistsGraph.conventional
end Cubic
