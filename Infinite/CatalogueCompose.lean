import CatalogueSafety

/- Each outer route comes with a requested inner pairing, selected edges in the
outer shell and a list of walks using the virtual edges of the pairing. -/
open Cubic
namespace CGCat
variable {U V : Type} [DecidableEq U] [DecidableEq V]
local instance (priority := high) : BEq (U ⊕ V) := instBEqOfDecidableEq
variable {q : Port → U} {A : Piece U} {B : Piece V}

abbrev Row (U : Type) := Edges Port × Edges U × List (List U)

def accepted (r : Edges Port) : Prop :=
  r = [(0,2)] ∨ r = [(0,3)] ∨ r = [(1,2)] ∨ r = [(1,3)] ∨ r = [(0,1),(2,3)]

theorem frozen (hb : B.Flexible) {r : Edges Port} (h : accepted r) :
    B.Cover B.vs r := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact hb.path 0 2 rfl rfl
  · exact hb.path 0 3 rfl rfl
  · exact hb.path 1 2 rfl rfl
  · exact hb.path 1 3 rfl rfl
  · exact hb.same

def Checks (A : Piece U) (q : Port → U) (alive : List U)
    (ps : Edges Port) (r : Row U) : Prop :=
  let R := r.1
  let F := r.2.1
  (pins R).Sublist ports ∧
  F.Sublist A.es ∧
  (∀ i ∈ pins R, q i ∈ alive) ∧
  (∀ v, deg F v + ((pins R).map q).count v + ((pins ps).map A.port).count v =
    2 * alive.count v) ∧
  routed (F ++ routedEdges q R) A.port alive ps r.2.2 = true

theorem realize {alive : List U} {inner : List V} {ps : Edges Port} {r : Row U}
    (ha : Checks A q alive ps r) (hb : B.Cover inner r.1) :
    (plug A q B).Cover (joinV alive inner) ps := by
  obtain ⟨R,F,rows⟩ := r
  change B.Cover inner R at hb
  obtain ⟨hsub,hf,hmem,hd,hroute⟩ := ha
  obtain ⟨G,hg,hdeg,hcut⟩ := hb
  let H := joinE q B.port F G (pins R)
  refine ⟨H,join_sub hf hg hsub,?_,?_⟩
  · intro x
    have eq := counts_join F G (pins R) q B.port
    have ep := count_ports (pins ps) A q B
    dsimp only [H]
    cases x with
    | inl u =>
      rw [eq.1,ep.1,(count_joinV _ _).1]
      exact hd u
    | inr v =>
      rw [eq.2,ep.2,Nat.add_zero,(count_joinV _ _).2]
      exact hdeg v
  · intro f hconst
    have cg : ConstOn G (fun v => f (.inr v)) := by
      intro e he
      apply hconst (.inr e.1,.inr e.2)
      exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inr (List.mem_map.mpr ⟨e,he,rfl⟩))))
    have bridge : ∀ i ∈ pins R, f (.inl (q i)) = f (.inr (B.port i)) := by
      intro i hi
      exact hconst _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
    obtain ⟨gp,gv⟩ := hcut _ cg
    have cf : ConstOn (F ++ routedEdges q R) (fun u => f (.inl u)) := by
      intro e he
      rcases List.mem_append.mp he with h|h
      · exact hconst (.inl e.1,.inl e.2) (List.mem_append.mpr (.inl
          (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,h,rfl⟩)))))
      · obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp h
        have hi : i ∈ pins R := List.mem_flatMap.mpr ⟨(i,j),hij,by simp [ends]⟩
        have hj : j ∈ pins R := List.mem_flatMap.mpr ⟨(i,j),hij,by simp [ends]⟩
        exact (bridge i hi).trans ((gp _ hij).trans (bridge j hj).symm)
    obtain ⟨fp,fv⟩ := routed_cut cf hroute
    refine ⟨fp,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact fv u hu
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,hi,hvi⟩ := gv v hv
      obtain ⟨j,hj,hij⟩ := fv (q i) (hmem i hi)
      exact ⟨j,hj,hvi.trans ((bridge i hi).symm.trans hij)⟩

structure Plans (A : Piece U) (q : Port → U) : Prop where
  single : ∀ i j, side i = false → side j = true →
    ∃ r, accepted r.1 ∧ Checks A q A.vs [(i,j)] r
  same : ∃ r, accepted r.1 ∧ Checks A q A.vs [(0,1),(2,3)] r
  cross : ∃ r, accepted r.1 ∧ Checks A q A.vs [(0,2),(1,3)] r
  shell : ∀ u ∈ A.vs, ∃ r, accepted r.1 ∧ Checks A q (A.vs.erase u) [others (A.col u)] r
  inner : ∀ c, ∃ r, r.1 = [others c] ∧ Checks A q A.vs [others c] r

theorem plug_flex (ha : Plans A q) (hb : B.Flexible) :
    (plug A q B).Flexible := by
  constructor
  · intro i j hi hj
    obtain ⟨r,hr,hf⟩ := ha.single i j hi hj
    exact realize hf (frozen hb hr)
  · obtain ⟨r,hr,hf⟩ := ha.same
    exact realize hf (frozen hb hr)
  · obtain ⟨r,hr,hf⟩ := ha.cross
    exact realize hf (frozen hb hr)
  · intro x hx
    change x ∈ joinV A.vs B.vs at hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨r,hr,hf⟩ := ha.shell u hu
      have eq : (plug A q B).vs.erase (.inl u) = joinV (A.vs.erase u) B.vs := by
        unfold plug joinV
        dsimp only
        rw [List.erase_append_left _ h,List.map_erase Sum.inl_injective]
      rw [eq]
      exact realize hf (frozen hb hr)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨r,hr,hf⟩ := ha.inner (B.col v)
      have eq : (plug A q B).vs.erase (.inr v) = joinV A.vs (B.vs.erase v) := by
        unfold plug joinV
        dsimp only
        rw [List.erase_append_right _ (by simp),List.map_erase Sum.inr_injective]
      rw [eq]
      exact realize hf (show B.Cover (B.vs.erase v) r.1 by rw [hr]; exact hb.deletion _ hv)

theorem grow (ha : Shell A q) (hp : Plans A q) (hb : B.Good 8) (w : Wide B) :
    (plug A q B).Good 8 ∧ Wide (plug A q B) ∧ (plug A q B).Sharp 8 := by
  have wide := plug_wide ha w
  exact ⟨⟨plug_valid ha hb.toValid, plug_flex hp hb.toFlexible,
      wide_bound (plug_high ha hb.high w) wide⟩,wide,plug_sharp ha B⟩

end CGCat
