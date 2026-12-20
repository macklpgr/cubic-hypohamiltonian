import Base
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic

namespace Cubic
variable {V : Type}

/-- An undirected edge may be stored in either orientation. -/
def Adj (es : Edges V) (x y : V) : Prop := (x,y) ∈ es ∨ (y,x) ∈ es

/-- A cycle lists each vertex once. The extra copy of the initial
    vertex in the adjacency test checks the closing edge. -/
def SimpleCycle (es : Edges V) (c : List V) : Prop :=
  c.Nodup ∧ 3 ≤ c.length ∧
    ∃ x xs, c = x :: xs ∧ List.IsChain (Adj es) (c ++ [x])

def Hamiltonian (vs : List V) (es : Edges V) : Prop :=
  ∃ c, c.Perm vs ∧ SimpleCycle es c

variable [DecidableEq V]
/-- Undirected simple cubic graph, exact girth and hypohamiltonicity
    expressed using cyclic vertex orders. -/
structure ConventionalWitness (n g : ℕ) (vs : List V) (es : Edges V) : Prop where
  distinct : vs.Nodup
  order : vs.length = n
  endpoints : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs
  loopless : ∀ e ∈ es, e.1 ≠ e.2
  unique : es.Nodup
  no_reverse : ∀ e ∈ es, (e.2,e.1) ∉ es
  cubic : ∀ x ∈ vs, deg es x = 3
  shortest : ∃ c, SimpleCycle es c ∧ c.length = g
  lower : ∀ c, SimpleCycle es c → g ≤ c.length
  nonham : ¬ Hamiltonian vs es
  deletions : ∀ x ∈ vs, Hamiltonian (vs.erase x) es

def ConventionalGraph (n g : ℕ) : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (vs : List V) (es : Edges V),
    ConventionalWitness n g vs es

/-- Certificate on a fixed edge selection, before checking its
    inclusion in the ambient edge list. -/
structure Spanning (vs : List V) (F : Edges V) : Prop where
  distinct : vs.Nodup
  degree : ∀ v, deg F v = 2 * vs.count v
  connected : ∀ f : V → Bool, ConstOn F f → ∀ x ∈ vs, ∀ y ∈ vs, f x = f y

namespace Conventional
variable {F G : Edges V} {vs : List V} {x y : V} {g : ℕ}

@[simp] theorem degree_nil (v : V) : deg [] v = 0 := by simp [deg]
@[simp] theorem degree_cons (x y v : V) (F : Edges V) :
    deg ((x,y)::F) v = deg F v + (if x=v then 1 else 0) + (if y=v then 1 else 0) := by
  simp [deg,ends,List.count_cons]
  omega
@[simp] theorem degree_append (F G : Edges V) (v : V) :
    deg (F ++ G) v = deg F v + deg G v := by simp [deg]
theorem degree_perm (p : F.Perm G) (v : V) : deg F v = deg G v :=
  List.Perm.count_eq (p.flatMap (f:=ends) (g:=ends) (fun _ _ => .refl _)) v

theorem incident {e : V × V} (h : e ∈ F) : 0 < deg F e.1 ∧ 0 < deg F e.2 := by
  constructor <;> apply List.count_pos_iff.mpr <;>
    exact List.mem_flatMap.mpr ⟨e,h,by simp [ends]⟩

theorem endpoints (h : Spanning vs F) {e : V × V} (he : e ∈ F) :
    e.1 ∈ vs ∧ e.2 ∈ vs := by
  obtain ⟨a,b⟩ := incident he
  rw [h.degree] at a b
  exact ⟨List.count_pos_iff.mp (by omega),List.count_pos_iff.mp (by omega)⟩

theorem even_spanning (h : Spanning vs F) : Closed F := by
  intro v
  rw [h.degree]
  rw [Nat.even_iff]; omega

/-- A nonempty even selection inside a connected 2-regular graph
    uses every vertex. Its support has no edges to its complement. -/
theorem saturated (h : Spanning vs F) (s : G.Sublist F) (cl : Closed G) (ne : G ≠ []) :
    ∀ v ∈ vs, 0 < deg G v := by
  obtain ⟨T,p⟩ := s.exists_perm_append
  let f := fun v => decide (0 < deg G v)
  have tzero (v : V) (hv : 0 < deg T v) : deg G v = 0 := by
    have d := h.degree v
    rw [degree_perm p,degree_append,h.distinct.count] at d
    have e := Nat.even_iff.mp (cl v)
    split at d <;> omega
  have hf : ConstOn F f := by
    intro e he
    rcases List.mem_append.mp (p.subset he) with hg|ht
    · obtain ⟨a,b⟩ := incident hg
      simp [f,a,b]
    · obtain ⟨a,b⟩ := incident ht
      simp [f,tzero _ a,tzero _ b]
  have eg : ∃ e, e ∈ G := by
    cases G with
    | nil => contradiction
    | cons e l => exact ⟨e,by simp⟩
  obtain ⟨e,he⟩ := eg
  have hv := (endpoints h (s.subset he)).1
  intro v hm
  have hf' := h.connected f hf v hm e.1 hv
  simpa [f,(incident he).1] using hf'

theorem pair_closed (x y : V) : Closed [(x,y),(x,y)] := by
  intro v
  simp only [degree_cons,degree_nil,Nat.even_iff]
  omega

/-- Reusing one edge twice would give an even subgraph supported
    on at most two vertices. -/
theorem no_repeated_edge (h : Spanning vs F) (hl : 3 ≤ vs.length) : F.Nodup := by
  apply List.nodup_iff_sublist.mpr
  rintro ⟨x,y⟩ he
  have d := saturated h he (pair_closed x y) (by simp)
  have sub : vs ⊆ [x,y] := by
    intro z hz
    have dz := d z hz
    by_contra hne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hne
    simp [Ne.symm hne.1,Ne.symm hne.2] at dz
  have := (List.subperm_of_subset h.distinct sub).length_le
  simp only [List.length_cons,List.length_nil] at this
  omega

theorem simple_of_high (hh : High g F) (hg : 4 ≤ g) :
    (∀ e ∈ F, e.1 ≠ e.2) ∧ F.Nodup ∧ (∀ e ∈ F, (e.2,e.1) ∉ F) := by
  have loop : ∀ e ∈ F, e.1 ≠ e.2 := by
    rintro ⟨x,y⟩ hxy (h : x = y)
    subst y
    have cl : Closed [(x,x)] := by
      intro v
      simp only [degree_cons,degree_nil,Nat.even_iff]
      omega
    have := hh _ (List.singleton_sublist.mpr hxy) cl (by simp)
    simp only [List.length_cons,List.length_nil] at this
    omega
  refine ⟨loop,List.nodup_iff_sublist.mpr ?_,?_⟩
  · rintro ⟨x,y⟩ hxy
    have := hh _ hxy (pair_closed x y) (by simp)
    simp only [List.length_cons,List.length_nil] at this
    omega
  · rintro ⟨x,y⟩ hxy hyx
    have hne : x ≠ y := loop _ hxy
    have nd : [(x,y),(y,x)].Nodup := by simp [hne]
    have sub : [(x,y),(y,x)] ⊆ F := by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl <;> assumption
    obtain ⟨S,p,s⟩ := List.subperm_of_subset nd sub
    have cl : Closed S := by
      intro v
      rw [degree_perm p]
      simp only [degree_cons,degree_nil,Nat.even_iff]
      omega
    have len := p.length_eq
    simp only [List.length_cons,List.length_nil] at len
    have := hh S s cl (by intro h; simp [h] at len)
    omega

end Conventional
end Cubic
