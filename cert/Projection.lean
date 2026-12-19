import Std

/- A connected spanning 2-regular subgraph is encoded by a list of its edges,
   oriented arbitrarily and written in any order. The degree condition says
   that its endpoint multiset contains each vertex twice. The cut condition
   expresses connectedness. A Hamilton cycle always supplies such a list.
   The vertex type V and the sizes and internal edges of the bags are arbitrary. -/
namespace Bag

abbrev Pair := Nat × Nat
abbrev Marked := Pair × Bool

def ends {V : Type} (e : V × V) : List V := [e.1,e.2]
def live (E : List Marked) := (E.filter Prod.snd).map Prod.fst
def flags (P : Pair → Bool) (E : List Marked) :=
  (E.filter (fun e => P e.1)).map Prod.snd
def incident (a : Nat) (e : Pair) := e.1 == a || e.2 == a
def crossing (S : List Nat) (e : Pair) := S.contains e.1 != S.contains e.2
def deg (a : Nat) (E : List Marked) := (flags (incident a) E).count true
def hits (S : List Nat) (E : List Marked) := (flags (crossing S) E).contains true

-- P pairs color classes into bags. An unpaired label denotes one vertex.
-- E lists all external edges, marked by their selection in C.
-- I lists just the selected internal edges, after mapping to labels.
structure Realizes {V : Type} (n : Nat) (P : List Pair) (E : List Marked)
    (vs : List V) (lab : V → Nat) (C : List (V × V)) (I : List Pair) : Prop where
  cover : ∀ i, i < n → i ∈ vs.map lab
  single : ∀ i, i < n → P.any (incident i) = false → (vs.map lab).count i = 1
  balanced : ∀ p ∈ P, (vs.map lab).count p.1 = (vs.map lab).count p.2
  simple : ∀ t ∈ E, t.1.1 ≠ t.1.2
  internal : ∀ t ∈ I, t ∈ P
  shape : C.map (fun e => (lab e.1,lab e.2)) = live E ++ I
  twice : (C.flatMap ends).Perm (vs ++ vs)
  connected : ∀ f : V → Bool, ∀ u ∈ vs, ∀ v ∈ vs, f u ≠ f v →
    ∃ e ∈ C, f e.1 ≠ f e.2

structure Necessary (n : Nat) (P : List Pair) (E : List Marked) : Prop where
  single : ∀ i, i < n → P.any (incident i) = false → deg i E = 2
  balance : ∀ p ∈ P,
    (∀ q ∈ P, incident p.1 q = incident p.2 q) → deg p.1 E = deg p.2 E
  cut : ∀ S, ∀ i, i < n → ∀ j, j < n → S.contains i ≠ S.contains j →
    P.any (crossing S) = false → hits S E = true

theorem liveDegree (i : Nat) (E : List Marked)
    (nd : ∀ t ∈ E, t.1.1 ≠ t.1.2) :
    ((live E).flatMap ends).count i = deg i E := by
  induction E with
  | nil => rfl
  | cons t ts ih =>
    have h := nd t (by simp)
    have k := ih (by intro s hs; exact nd s (by simp [hs]))
    rcases t with ⟨⟨x,y⟩,b⟩
    change x ≠ y at h
    unfold deg live flags at *
    cases b <;> by_cases hx : x = i <;> by_cases hy : y = i <;>
      simp [incident, hx, hy, ends, k] at * <;> try omega

theorem internalDegree (i j : Nat) (I : List Pair)
    (nd : ∀ t ∈ I, t.1 ≠ t.2)
    (same : ∀ t ∈ I, incident i t = incident j t) :
    (I.flatMap ends).count i = (I.flatMap ends).count j := by
  induction I with
  | nil => rfl
  | cons t ts ih =>
    have h := nd t (by simp)
    have hc := same t (by simp)
    have k := ih (by intro s hs; exact nd s (by simp [hs]))
      (by intro s hs; exact same s (by simp [hs]))
    rcases t with ⟨x,y⟩
    simp [incident] at h hc
    simp only [List.flatMap_cons, List.count_append, k]
    simp [ends, List.count_cons]
    grind

theorem project {V : Type} {n : Nat} {P : List Pair} {E : List Marked}
    {vs : List V} {lab : V → Nat} {C : List (V × V)} {I : List Pair}
    (h : Realizes n P E vs lab C I) (nd : ∀ t ∈ P, t.1 ≠ t.2) :
    Necessary n P E := by
  have count : ∀ i, deg i E + (I.flatMap ends).count i =
      (vs.map lab).count i + (vs.map lab).count i := by
    intro i
    have h1 := (List.Perm.map lab h.twice).count_eq i
    rw [List.map_append, List.count_append, List.map_flatMap] at h1
    rw [← liveDegree i E h.simple, ← List.count_append, ← List.flatMap_append,
        ← h.shape, List.flatMap_map]
    exact h1
  constructor
  · intro i hi notin
    have hz : i ∉ I.flatMap ends := by
      intro hm
      obtain ⟨p,hp,hi'⟩ := List.mem_flatMap.mp hm
      have he : P.any (incident i) = true := by
        refine List.any_eq_true.mpr ⟨p,h.internal p hp,?_⟩
        simp [ends] at hi'
        simp [incident]
        grind
      simp [notin] at he
    have a := count i
    rw [List.count_eq_zero.mpr hz, h.single i hi notin] at a
    omega
  · intro p hp proper
    have eq := internalDegree p.1 p.2 I (fun t ht => nd t (h.internal t ht))
      (fun t ht => proper t (h.internal t ht))
    have a := count p.1
    have b := count p.2
    have c := h.balanced p hp
    omega
  · intro S i hi j hj sep closed
    obtain ⟨u,hu,lu⟩ := List.mem_map.mp (h.cover i hi)
    obtain ⟨v,hv,lv⟩ := List.mem_map.mp (h.cover j hj)
    obtain ⟨e,he,ce⟩ := h.connected (fun x => S.contains (lab x)) u hu v hv
      (by simpa [lu,lv] using sep)
    have hm : (lab e.1, lab e.2) ∈ C.map (fun t => (lab t.1,lab t.2)) := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [h.shape] at hm
    rcases List.mem_append.mp hm with ext | int
    · obtain ⟨t,ht,te⟩ := List.mem_map.mp ext
      obtain ⟨ht,hb⟩ := List.mem_filter.mp ht
      unfold hits flags
      refine List.contains_iff_mem.mpr (List.mem_map.mpr ⟨t,?_,hb⟩)
      refine List.mem_filter.mpr ⟨ht,?_⟩
      simpa [crossing,te] using ce
    · have he' : P.any (crossing S) = true := by
        exact List.any_eq_true.mpr ⟨_,h.internal _ int,by simpa [crossing] using ce⟩
      simp [closed] at he'

#print axioms project
end Bag
