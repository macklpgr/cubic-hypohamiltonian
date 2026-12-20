import CataloguePlug

open Cubic
namespace CGCat
variable {U V : Type} [DecidableEq U] [DecidableEq V]
local instance (priority := high) : BEq (U ⊕ V) := instBEqOfDecidableEq
variable {q : Port → U} {A : Piece U} {B : Piece V}

omit [DecidableEq U] [DecidableEq V] in
theorem join_sub {F : Edges U} {G : Edges V} {s : List Port}
    (hf : F.Sublist A.es) (hg : G.Sublist B.es) (hs : s.Sublist ports) :
    (joinE q B.port F G s).Sublist (plug A q B).es :=
  ((hf.map _).append (hg.map _)).append (hs.map _)

omit [DecidableEq U] [DecidableEq V] in
theorem split_sub {H : Edges (U ⊕ V)} (h : H.Sublist (plug A q B).es) :
    ∃ F G s, F.Sublist A.es ∧ G.Sublist B.es ∧ s.Sublist ports ∧
      H = joinE q B.port F G s := by
  obtain ⟨D,L,rfl,hD,hL⟩ := List.sublist_append_iff.mp h
  obtain ⟨D1,D2,rfl,h1,h2⟩ := List.sublist_append_iff.mp hD
  obtain ⟨F,hf,rfl⟩ := List.sublist_map_iff.mp h1
  obtain ⟨G,hg,rfl⟩ := List.sublist_map_iff.mp h2
  obtain ⟨s,hs,rfl⟩ := List.sublist_map_iff.mp hL
  exact ⟨F,G,s,hf,hg,hs,rfl⟩

theorem split_trace {F : Edges U} {G : Edges V} {s b : List Port}
    (h : (plug A q B).Trace (joinE q B.port F G s) b) :
    (∀ u, Even (deg F u + (s.map q).count u + (b.map A.port).count u)) ∧
    B.Trace G s := by
  have eq := counts_join F G s q B.port
  have ep := count_ports b A q B
  constructor
  · intro u
    have he := h (.inl u)
    rw [eq.1,ep.1] at he
    exact he
  · intro v
    have he := h (.inr v)
    rw [eq.2,ep.2,Nat.add_zero] at he
    exact he

theorem sub_ports {s : List Port} (hs : s.Sublist ports) : s.Nodup :=
  List.Nodup.sublist hs (show ports.Nodup by decide)

theorem atLeastTwo {P : Piece U} {b : List Port} {F : Edges U}
    (hp : Function.Injective P.port) (hs : F.Sublist P.es)
    (hd : b.Nodup) (hn : b ≠ []) (ht : P.Trace F b) :
    2 ≤ b.length := by
  cases b with
  | nil => contradiction
  | cons i b =>
    cases b with
    | cons j b => simp
    | nil =>
      have abs := trace_bound hp hs hd ht i (by simp) (fun _ => 0) (F.length+1)
        rfl (by intro e _; simp) (by simp)
      omega

theorem plug_high (ha : Shell A q) (hb : High 8 B.es) (w : Wide B) :
    High 8 (plug A q B).es := by
  intro H hs hc hn
  obtain ⟨F,G,s,hf,hg,hsub,rfl⟩ := split_sub hs
  have ht : (plug A q B).Trace (joinE q B.port F G s) [] := by
    intro v
    simpa using hc v
  obtain ⟨hu,hv⟩ := split_trace ht
  simp only [List.map_nil,List.count_nil,Nat.add_zero] at hu
  simp only [joinE,routedEdges,List.length_append,List.length_map]
  by_cases sz : s = []
  · subst s
    have cl : Closed F := by simpa [Closed] using hu
    have cr : Closed G := by simpa [Closed,Piece.Trace] using hv
    by_cases fz : F = []
    · have nz : G ≠ [] := by rintro rfl; simp [fz,joinE,routedEdges] at hn
      have := hb G hg cr nz
      omega
    · have := ha.high F hf cl fz
      omega
  obtain ⟨hl,hg5⟩ := w _ hg s (sub_ports hsub) sz hv
  have fz : F ≠ [] := by
    rintro rfl
    cases s with
    | nil => contradiction
    | cons i s =>
      have h := Nat.even_iff.mp (hu (q i))
      have hl' := List.nodup_iff_count_le_one.mp ((sub_ports hsub).map ha.qinj) (q i)
      simp [deg] at h hl'
      omega
  have := List.length_pos_iff.mpr fz
  omega

theorem plug_wide (ha : Shell A q) (w : Wide B) :
    Wide (plug A q B) := by
  intro H hs b hd hn ht
  have hi : Function.Injective (plug A q B).port :=
    fun _ _ h => ha.inj (Sum.inl.inj h)
  refine ⟨atLeastTwo hi hs hd hn ht,?_⟩
  obtain ⟨F,G,s,hf,hg,hsub,rfl⟩ := split_sub hs
  obtain ⟨hu,hv⟩ := split_trace ht
  simp only [joinE,routedEdges,List.length_append,List.length_map]
  by_cases sz : s = []
  · subst s
    have hA : A.Trace F b := by simpa [Piece.Trace] using hu
    have := (ha.wide F hf b hd hn hA).2
    omega
  · have := (w _ hg s (sub_ports hsub) sz hv).2
    omega

theorem plug_sharp (ha : Shell A q) (B : Piece V) : (plug A q B).Sharp 8 := by
  obtain ⟨F,hf,hc,hl,_⟩ := ha.oct
  let H := joinE q B.port F [] []
  have he : H.length = 8 := by simp [H,joinE,routedEdges,hl]
  refine Or.inl ⟨H, join_sub hf (List.nil_sublist _) (List.nil_sublist _),?_,he,?_⟩
  · intro x
    have eq := counts_join F [] [] q B.port
    cases x with
    | inl u => simpa only [H,eq.1,List.map_nil,List.count_nil,Nat.add_zero] using hc u
    | inr v =>
      rw [show H = _ from rfl, eq.2]
      simp [deg]
  · intro hx
    simp [hx] at he

end CGCat
