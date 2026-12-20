import CatalogueWalk

/- Insert a flexible inner piece B into a fixed outer piece A with four
additional stubs q. The sum type keeps all vertex sets disjoint. -/
open Cubic
namespace CGCat
variable {U V : Type} [DecidableEq U] [DecidableEq V]
local instance (priority := high) : BEq (U ⊕ V) := instBEqOfDecidableEq

def routedEdges (i : U → V) (E : Edges U) : Edges V :=
  E.map fun e => (i e.1,i e.2)

def joinV (A : List U) (B : List V) : List (U ⊕ V) :=
  A.map Sum.inl ++ B.map Sum.inr

def joinE (q : Port → U) (p : Port → V) (A : Edges U) (B : Edges V) (s : List Port) :
    Edges (U ⊕ V) :=
  routedEdges Sum.inl A ++ routedEdges Sum.inr B ++
    s.map (fun i => (Sum.inl (q i),Sum.inr (p i)))

def plug (A : Piece U) (q : Port → U) (B : Piece V) : Piece (U ⊕ V) :=
  ⟨joinV A.vs B.vs, joinE q B.port A.es B.es ports, Sum.elim A.col B.col,
    fun i => Sum.inl (A.port i)⟩

structure Shell (A : Piece U) (q : Port → U) : Prop where
  distinct : A.vs.Nodup
  inj : Function.Injective A.port
  mem : ∀ i, A.port i ∈ A.vs
  colour : ∀ i, A.col (A.port i) = side i
  balanced : (A.vs.map A.col).count false = (A.vs.map A.col).count true
  bip : ∀ e ∈ A.es, A.col e.1 ≠ A.col e.2
  cubic : ∀ v, deg A.es v + (ports.map q).count v +
    (ports.map A.port).count v = 3 * A.vs.count v
  qinj : Function.Injective q
  qcol : ∀ i, A.col (q i) ≠ side i
  high : High 8 A.es
  wide : Wide A
  oct : ∃ F, F.Sublist A.es ∧ Closed F ∧ F.length = 8 ∧ F ≠ []

variable {q : Port → U} {p : Port → V} {A : Piece U} {B : Piece V}

private theorem deg_app (F G : Edges U) (u : U) :
    deg (F ++ G) u = deg F u + deg G u := by
  simp [deg]

theorem counts_join (F : Edges U) (G : Edges V) (s : List Port)
    (q : Port → U) (p : Port → V) :
    (∀ u, deg (joinE q p F G s) (.inl u) = deg F u + (s.map q).count u) ∧
    (∀ v, deg (joinE q p F G s) (.inr v) = deg G v + (s.map p).count v) := by
  have hleft (F : Edges U) :
      (∀ u, deg (routedEdges (Sum.inl : U → U ⊕ V) F) (.inl u) = deg F u) ∧
      (∀ v, deg (routedEdges (Sum.inl : U → U ⊕ V) F) (.inr v) = 0) := by
    induction F with
    | nil => simp [routedEdges, deg]
    | cons e F ih =>
      obtain ⟨h1,h2⟩ := ih
      unfold routedEdges deg at *
      simp [ends, List.count_cons] at h1 h2 ⊢
      exact ⟨h1,h2⟩
  have hright (G : Edges V) :
      (∀ v, deg (routedEdges (Sum.inr : V → U ⊕ V) G) (.inr v) = deg G v) ∧
      (∀ u, deg (routedEdges (Sum.inr : V → U ⊕ V) G) (.inl u) = 0) := by
    induction G with
    | nil => simp [routedEdges, deg]
    | cons e G ih =>
      obtain ⟨h1,h2⟩ := ih
      unfold routedEdges deg at *
      simp [ends, List.count_cons] at h1 h2 ⊢
      exact ⟨h1,h2⟩
  unfold joinE
  simp only [deg_app, (hleft F).1, (hleft F).2, (hright G).1, (hright G).2,
    Nat.add_zero,Nat.zero_add,Nat.add_left_cancel_iff]
  induction s with
  | nil => simp [deg]
  | cons i s ih =>
    obtain ⟨h1,h2⟩ := ih
    unfold deg at *
    simp [ends,List.count_cons] at h1 h2 ⊢
    exact ⟨h1,h2⟩

theorem count_joinV (a : List U) (b : List V) :
    (∀ u, (joinV a b).count (.inl u) = a.count u) ∧
    (∀ v, (joinV a b).count (.inr v) = b.count v) := by
  have hl (a : List U) :
      (∀ u, (a.map (Sum.inl : U → U ⊕ V)).count (.inl u) = a.count u) ∧
      (∀ v, (a.map (Sum.inl : U → U ⊕ V)).count (.inr v) = 0) := by
    induction a with
    | nil => simp
    | cons i a ih => simp [List.count_cons,ih.1,ih.2]
  have hr (b : List V) :
      (∀ v, (b.map (Sum.inr : V → U ⊕ V)).count (.inr v) = b.count v) ∧
      (∀ u, (b.map (Sum.inr : V → U ⊕ V)).count (.inl u) = 0) := by
    induction b with
    | nil => simp
    | cons i b ih => simp [List.count_cons,ih.1,ih.2]
  simp [joinV,(hl a).1,(hl a).2,(hr b).1,(hr b).2]

theorem count_ports (s : List Port) (A : Piece U) (q : Port → U) (B : Piece V) :
    (∀ u, (s.map (plug A q B).port).count (.inl u) = (s.map A.port).count u) ∧
    (∀ v, (s.map (plug A q B).port).count (.inr v) = 0) := by
  have eq : s.map (plug A q B).port = joinV (s.map A.port) ([] : List V) := by
    simp [plug,joinV,Function.comp_def]
  rw [eq]
  simpa only [List.count_nil] using count_joinV (s.map A.port) ([] : List V)

omit [DecidableEq U] [DecidableEq V] in
theorem lengths (A : Piece U) (q : Port → U) (B : Piece V) :
    (plug A q B).vs.length = A.vs.length + B.vs.length := by simp [plug,joinV]

theorem plug_valid (ha : Shell A q) (hb : B.Valid) : (plug A q B).Valid := by
  constructor
  · refine List.nodup_append.mpr ⟨ha.distinct.map Sum.inl_injective,
      hb.distinct.map Sum.inr_injective,?_⟩
    intro u hu v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    simp
  · exact fun _ _ h => ha.inj (Sum.inl.inj h)
  · intro i
    exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem (ha.mem i)))
  · exact ha.colour
  · simp [plug,joinV,Function.comp_def,ha.balanced,hb.balanced]
  · intro e he
    simp only [plug,joinE,routedEdges,List.mem_append,List.mem_map] at he
    rcases he with (⟨_,hp,rfl⟩|⟨_,hp,rfl⟩)|⟨i,_,rfl⟩
    · exact ha.bip _ hp
    · exact hb.bip _ hp
    · change A.col (q i) ≠ B.col (B.port i)
      rw [hb.colour]
      exact ha.qcol i
  · intro v
    cases v with
    | inl u =>
      rw [(count_ports ports A q B).1]
      change deg (joinE _ _ _ _ _) _ + _ = 3 * (joinV _ _).count _
      rw [(counts_join _ _ _ _ _).1, (count_joinV _ _).1]
      exact ha.cubic u
    | inr v =>
      rw [(count_ports ports A q B).2, Nat.add_zero]
      change deg (joinE _ _ _ _ _) _ = 3 * (joinV _ _).count _
      rw [(counts_join _ _ _ _ _).2, (count_joinV _ _).2]
      exact hb.cubic v

end CGCat
