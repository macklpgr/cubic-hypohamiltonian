import ConventionalDefs

namespace Cubic
namespace Conventional
variable {V : Type} [DecidableEq V]
variable {E F : Edges V} {x y : V} {l : List V}

omit [DecidableEq V] in
private theorem edge_of_adj (h : Adj E x y) :
    ∃ e ∈ E, e = (x,y) ∨ e = (y,x) := by
  rcases h with h|h
  · exact ⟨_,h,.inl rfl⟩
  · exact ⟨_,h,.inr rfl⟩

private theorem edge_degree {e : V × V} (h : e = (x,y) ∨ e = (y,x)) (v : V) :
    deg (e::F) v = deg F v + (if x=v then 1 else 0) + (if y=v then 1 else 0) := by
  rcases h with rfl|rfl <;> rw [degree_cons]; omega

omit [DecidableEq V] in
private theorem edge_eq {e : V × V} (h : e = (x,y) ∨ e = (y,x)) (f : V → Bool)
    (hf : f e.1 = f e.2) : f x = f y := by
  rcases h with rfl|rfl
  · exact hf
  · exact hf.symm

/-- Trace a vertex order in the stored orientations of its edges.
    Each internal vertex contributes two incidences. -/
private theorem trace (h : List.IsChain (Adj E) ((x::l) ++ [y])) :
    ∃ F : Edges V, F ⊆ E ∧ F.length = l.length + 1 ∧
      (∀ v, deg F v = 2 * l.count v + (if x=v then 1 else 0) + (if y=v then 1 else 0)) ∧
      ∀ f : V → Bool, ConstOn F f → ∀ z ∈ x::l, f x = f z := by
  induction l generalizing x with
  | nil =>
    obtain ⟨e,he,ho⟩ := edge_of_adj (List.isChain_cons_cons.mp h).1
    refine ⟨[e],?_,rfl,?_,?_⟩
    · intro u hu
      simpa only [List.mem_singleton.mp hu] using he
    · intro v
      rw [edge_degree ho]
      simp
    · intro f _ z hz
      rw [List.mem_singleton.mp hz]
  | cons a l ih =>
    rw [List.cons_append,List.cons_append,List.isChain_cons_cons] at h
    obtain ⟨e,he,ho⟩ := edge_of_adj h.1
    obtain ⟨G,sub,len,d,con⟩ := ih h.2
    refine ⟨e::G,?_,by simp [len],?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact he
      · exact sub hu
    · intro v
      simp only [edge_degree ho,d,List.count_cons,beq_iff_eq]
      omega
    · intro f hf z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · rfl
      · have hxa := edge_eq ho f (hf e (by simp))
        exact hxa.trans (con f (fun u hu => hf u (List.mem_cons_of_mem _ hu)) _ hz)

/-- A simple cycle has a genuine sublist of edges, even if input
    edges have arbitrary orientations and order. -/
theorem selection (h : SimpleCycle E l) :
    ∃ F : Edges V, F.Sublist E ∧ F.length = l.length ∧ Spanning l F := by
  obtain ⟨nd,hl,x,xs,rfl,hc⟩ := h
  obtain ⟨G,sub,len,d,con⟩ := trace hc
  have span : Spanning (x::xs) G := by
    refine ⟨nd,?_,?_⟩
    · intro v
      simp only [d,List.count_cons,beq_iff_eq]
      omega
    · intro f hf u hu v hv
      exact (con f hf u hu).symm.trans (con f hf v hv)
  obtain ⟨F,p,s⟩ := List.subperm_of_subset (no_repeated_edge span hl) sub
  refine ⟨F,s,p.length_eq.trans len,nd,?_,?_⟩
  · intro v
    rw [degree_perm p,span.degree]
  · intro f hf
    exact span.connected f (fun e he => hf e (p.symm.subset he))

omit [DecidableEq V] in
theorem enlarge (h : SimpleCycle F l) (s : F ⊆ E) : SimpleCycle E l := by
  obtain ⟨nd,hl,x,xs,eq,hc⟩ := h
  refine ⟨nd,hl,x,xs,eq,hc.imp ?_⟩
  intro a b ha
  exact Or.imp (fun h => s h) (fun h => s h) ha

private theorem adj_of_degree (hd : 0 < deg F x) : ∃ y, Adj F x y := by
  obtain ⟨⟨a,b⟩,he,hx⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp hd)
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,.inl he⟩
  · exact ⟨a,.inr he⟩

private theorem other_neighbor (he : Adj F x y) (hne : x ≠ y)
    (cl : Closed F) (nd : F.Nodup) (rev : ∀ e ∈ F, (e.2,e.1) ∉ F) :
    ∃ z, Adj F x z ∧ z ≠ y := by
  obtain ⟨e,em,eo⟩ := edge_of_adj he
  have h := Nat.even_iff.mp (cl x)
  rw [degree_perm (List.perm_cons_erase em),edge_degree eo] at h
  simp only [ite_true,if_neg hne.symm] at h
  obtain ⟨z,hz⟩ := adj_of_degree (show 0 < deg (F.erase e) x by omega)
  have sub : F.erase e ⊆ F := List.erase_subset
  refine ⟨z,Or.imp (fun h => sub h) (fun h => sub h) hz,?_⟩
  rintro rfl
  rcases eo with rfl|rfl
  · exact hz.elim nd.not_mem_erase (fun h => rev _ em (sub h))
  · exact hz.elim (fun h => rev _ em (sub h)) nd.not_mem_erase

omit [DecidableEq V] in
private theorem support (h : Adj F x y) : x ∈ F.flatMap ends ∧ y ∈ F.flatMap ends := by
  obtain ⟨e,em,eo⟩ := edge_of_adj h
  rcases eo with rfl|rfl <;> constructor <;> exact List.mem_flatMap.mpr ⟨_,em,by simp [ends]⟩

/-- Extend a simple path at its head without backtracking. Returning
    to a previous vertex closes a simple cycle of length at least 3.
    The number of endpoint occurrences bounds path growth. -/
private theorem grow (cl : Closed F)
    (loop : ∀ e ∈ F, e.1 ≠ e.2) (nd : F.Nodup) (rev : ∀ e ∈ F, (e.2,e.1) ∉ F)
    (fuel : ℕ)
    (hpath : List.IsChain (Adj F) (x::y::l))
    (hd : (x::y::l).Nodup) (hs : x::y::l ⊆ F.flatMap ends)
    (bound : (F.flatMap ends).length < (x::y::l).length + fuel) :
    ∃ c, SimpleCycle F c := by
  induction fuel generalizing x y l with
  | zero =>
    have := (List.subperm_of_subset hd hs).length_le
    omega
  | succ fuel ih =>
    have hxy := (List.isChain_cons_cons.mp hpath).1
    have hne : x ≠ y := fun h => (List.nodup_cons.mp hd).1 (by simp [h])
    obtain ⟨z,hz,hzy⟩ := other_neighbor hxy hne cl nd rev
    have hzx : z ≠ x := by
      rcases hz with h|h
      · exact Ne.symm (loop _ h)
      · exact loop _ h
    have chain : List.IsChain (Adj F) (z::x::y::l) :=
      List.IsChain.cons_cons (Or.symm hz) hpath
    by_cases zin : z ∈ l
    · obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp zin
      have hd' : (x::y::p).Nodup ∧ (z::q).Nodup ∧
          ∀ a ∈ x::y::p, ∀ b ∈ z::q, a ≠ b := List.nodup_append.mp hd
      refine ⟨z::x::y::p,List.nodup_cons.mpr ⟨?_,hd'.1⟩,by simp,z,x::y::p,?_,?_⟩
      · intro h
        exact hd'.2.2 _ h z (by simp) rfl
      · rfl
      · apply chain.prefix
        exact ⟨q,by simp⟩
    · apply ih chain (List.nodup_cons.mpr ⟨by simp [hzx,hzy,zin],hd⟩)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact (support hz).2
        · exact hs hv
      · simp only [List.length_cons] at bound ⊢
        omega

theorem cycle_exists (cl : Closed F) (ne : F ≠ [])
    (loop : ∀ e ∈ F, e.1 ≠ e.2) (nd : F.Nodup) (rev : ∀ e ∈ F, (e.2,e.1) ∉ F) :
    ∃ c, SimpleCycle F c := by
  have eg : ∃ e, e ∈ F := by
    cases F with
    | nil => contradiction
    | cons e l => exact ⟨e,by simp⟩
  obtain ⟨⟨x,y⟩,he⟩ := eg
  have hxy : Adj F x y := Or.inl he
  have hne : x ≠ y := loop _ he
  apply grow (x:=x) (y:=y) (l:=[]) cl loop nd rev (F.flatMap ends).length
  · exact List.IsChain.cons_cons hxy (by simp)
  · simp [hne]
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (support hxy).1
    · exact (support hxy).2
  · simp

end Conventional
end Cubic
