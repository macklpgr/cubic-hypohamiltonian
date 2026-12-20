import CatalogueBound

open Cubic
namespace CGCat
variable {V : Type} [DecidableEq V]

/-- A walk specified by the vertices after the starting vertex, including
the final vertex. Both orientations are allowed. -/
def follow (E : Edges V) (b : V) : V → List V → Bool
  | a, [] => a == b
  | a, x::xs => ((E.contains (a,x)) || (E.contains (x,a))) && follow E b x xs

def trails (E : Edges V) (p : Port → V) : Edges Port → List (List V) → Bool
  | [], [] => true
  | (i,j)::ps, (a::xs)::rs =>
    a == p i && follow E (p j) a xs && trails E p ps rs
  | _, _ => false

def routed (E : Edges V) (p : Port → V) (alive : List V) (ps : Edges Port)
    (rs : List (List V)) : Bool :=
  trails E p ps rs && alive.all (fun v => rs.flatten.contains v)

theorem follow_cut {E : Edges V} {f : V → Bool} (h : ConstOn E f)
    {a b : V} {xs : List V} (check : follow E b a xs = true) :
    f a = f b ∧ ∀ v ∈ xs, f v = f a := by
  induction xs generalizing a with
  | nil => simp [follow] at check; simp [check]
  | cons x xs ih =>
    simp only [follow, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff] at check
    have ha : f a = f x := by
      rcases check.1 with e|e
      · exact h _ e
      · exact (h _ e).symm
    obtain ⟨hb,hv⟩ := ih check.2
    refine ⟨ha.trans hb,?_⟩
    intro v hm
    rcases List.mem_cons.mp hm with rfl|hmem
    · exact ha.symm
    · exact (hv v hmem).trans ha.symm

theorem trails_cut {E : Edges V} {f : V → Bool} (h : ConstOn E f)
    {p : Port → V} {ps : Edges Port} {rs : List (List V)}
    (check : trails E p ps rs = true) :
    (∀ e ∈ ps, f (p e.1) = f (p e.2)) ∧
    ∀ v ∈ rs.flatten, ∃ i ∈ pins ps, f v = f (p i) := by
  induction ps generalizing rs with
  | nil =>
    cases rs with
    | nil => simp
    | cons r rs => cases r <;> contradiction
  | cons e ps ih =>
    obtain ⟨i,j⟩ := e
    cases rs with
    | nil => contradiction
    | cons r rs =>
      cases r with
      | nil => contradiction
      | cons a xs =>
        simp only [trails,Bool.and_eq_true,beq_iff_eq] at check
        obtain ⟨⟨rfl',hh⟩,hc⟩ := check
        subst a
        obtain ⟨hij,hxs⟩ := follow_cut h hh
        obtain ⟨hp,hr⟩ := ih hc
        constructor
        · intro e he
          rcases List.mem_cons.mp he with rfl|h'
          · exact hij
          · exact hp _ h'
        · intro v hv
          simp only [List.flatten_cons,List.mem_append,List.mem_cons] at hv
          rcases hv with (rfl|hm)|ht
          · exact ⟨i,by simp [pins,ends],rfl⟩
          · exact ⟨i,by simp [pins,ends],hxs _ hm⟩
          · obtain ⟨l,hl,he⟩ := hr _ ht
            exact ⟨l,by simp [pins,ends] at hl ⊢; exact Or.inr (Or.inr hl), he⟩

theorem routed_cut {E : Edges V} {f : V → Bool} (h : ConstOn E f)
    {p : Port → V} {alive : List V} {ps : Edges Port} {rs : List (List V)}
    (check : routed E p alive ps rs = true) :
    (∀ e ∈ ps, f (p e.1) = f (p e.2)) ∧
    ∀ v ∈ alive, ∃ i ∈ pins ps, f v = f (p i) := by
  obtain ⟨hc,ha⟩ := Bool.and_eq_true _ _ |>.mp check
  obtain ⟨hp,hr⟩ := trails_cut h hc
  exact ⟨hp,fun v hv => hr v (List.contains_iff.mp (List.all_eq_true.mp ha v hv))⟩

theorem cover_of_table (P : Piece V) (alive : List V) (ps : Edges Port)
    (F : Edges V) (rs : List (List V)) (hs : F.Sublist P.es)
    (hd : ∀ v, deg F v + ((pins ps).map P.port).count v = 2 * alive.count v)
    (hr : routed F P.port alive ps rs = true) :
    P.Cover alive ps :=
  ⟨F,hs,hd,fun _ hf => routed_cut hf hr⟩

theorem bound_table {P : Piece V} (hi : Function.Injective P.port)
    (fs : List (V → Nat)) (ds : Port → V → Nat)
    (h1 : separated P.es fs = true) (h2 : portCheck P 3 ds) : P.Bound 8 := by
  refine ⟨highOfSep h1,?_⟩
  intro F hs b hd hn ht
  obtain ⟨hl,h3,h4⟩ := port_bounds hi h2 hs hd hn ht
  exact ⟨hl,by omega,by omega,fun h => by have := h4 h; omega⟩

theorem wide_table {P : Piece V} (hi : Function.Injective P.port)
    (ds : Port → V → Nat) (h : portCheck P 5 ds) : Wide P := by
  intro F hs b hd hn ht
  obtain ⟨hl,h5,_⟩ := port_bounds hi h hs hd hn ht
  exact ⟨hl,h5⟩

theorem exact_table {P : Piece V} (F : Edges V)
    (h : F.Sublist P.es) (hc : ∀ v, deg F v % 2 = 0)
    (hl : F.length = 8) : P.Sharp 8 := by
  exact .inl ⟨F,h,fun v => Nat.even_iff.mpr (hc v),hl, by intro hx; simp [hx] at hl⟩

end CGCat
