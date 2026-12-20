import Combine
namespace Eight
open Bag

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

private def link (x y : Nat) (e : Pair) := e = (x,y) ∨ e = (y,x)

/-- The order x :: t followed by a. Edge orientations agree with the stored graph. -/
private inductive Trace (a : Nat) : Nat → List Nat → List Pair → Prop
  | last {x e} : link x a e → Trace a x [] [e]
  | step {x y t e E} : link x y e → Trace a y t E → Trace a x (y :: t) (e :: E)

private theorem actualEdge {x y : Nat} (hx : x < n) (hy : y ∈ adj x) :
    ∃ e ∈ edges124, link x y e := by
  have h := (sameGraph x hx).mem_iff.mp hy
  unfold adj124 at h
  obtain ⟨⟨u,v⟩,inE,eq⟩ := List.mem_filterMap.mp h
  refine ⟨(u,v),inE,?_⟩
  dsimp at eq
  split at eq
  · simp_all [link]
  · split at eq
    · simp_all [link]
    · contradiction

private theorem tracing (a x : Nat) (t : List Nat) (hx : x < n)
    (h : follows a x t = true) : ∃ E ⊆ edges124, Trace a x t E := by
  induction t generalizing x with
  | nil =>
    obtain ⟨e,he,ok⟩ := actualEdge hx (y := a) (by simpa [follows] using h)
    exact ⟨[e], by simpa, .last ok⟩
  | cons y t ih =>
    simp only [follows, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨e,he,ok⟩ := actualEdge hx h.1
    obtain ⟨E,hs,w⟩ := ih y ((simpleCubic x hx).2.2.2 y h.1).1 h.2
    exact ⟨e::E, List.cons_subset.mpr ⟨he,hs⟩, .step ok w⟩

private theorem endpoint {a x t E} (p : Trace a x t E)
    (e : Pair) (he : e ∈ E) (v : Nat) (hv : v ∈ ends e) :
    v = x ∨ v ∈ t ∨ v = a := by
  induction p with
  | last h => simp [link, ends] at *; grind
  | step h _ ih =>
    rcases List.mem_cons.mp he with rfl|hm
    · simp [link, ends] at *; grind
    · have := ih hm
      simp only [List.mem_cons]
      grind

private theorem distinct {a x t E} (p : Trace a x t E)
    (nd : (x::t).Nodup) (ha : a ∉ t) (len : x = a → 2 ≤ t.length) :
    E.Nodup := by
  induction p with
  | last => simp
  | @step x y t e E h q ih =>
    simp only [List.nodup_cons] at nd
    simp only [List.mem_cons, not_or] at ha
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mpr nd.2) ha.2 (by intro eq; exact (ha.1 eq.symm).elim)⟩
    intro he
    have hx : x ∈ ends e := by rcases h with rfl|rfl <;> simp [ends]
    have hy : y ∈ ends e := by rcases h with rfl|rfl <;> simp [ends]
    have eq : x = a := by
      rcases endpoint q e he x hx with rfl|mem|eq
      · exact (nd.1 (by simp)).elim
      · exact (nd.1 (List.mem_cons_of_mem y mem)).elim
      · exact eq
    cases q with
    | last => have := len eq; simp at this
    | @step _ z zs f F h' q' =>
      rcases List.mem_cons.mp he with rfl|hm
      · simp [link, ends, List.mem_cons] at *; grind
      · have := endpoint q' e hm y hy
        simp [List.mem_cons] at *
        grind

private theorem incidence {a x t E} (p : Trace a x t E) :
    (E.flatMap ends).Perm ((x::t) ++ (a::t)) := by
  induction p with
  | @last x e h =>
    rcases h with rfl|rfl
    · exact List.Perm.refl _
    · exact List.Perm.swap x a []
  | @step x y t e E h q ih =>
    have first : (ends e).Perm [x,y] := by
      rcases h with rfl|rfl
      · exact List.Perm.refl _
      · exact List.Perm.swap x y []
    rw [List.flatMap_cons]
    refine (first.append ih).trans ?_
    apply List.Perm.cons x
    apply List.Perm.cons y
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (List.perm_middle (a := y) (l₁ := t ++ [a]) (l₂ := t)).symm

private theorem monoColor {a x t E} (p : Trace a x t E) (f : Nat → Bool)
    (h : ∀ e ∈ E, f e.1 = f e.2) (u : Nat) (hu : u ∈ x::t) : f u = f x := by
  induction p with
  | last => simp at hu; rw [hu]
  | @step x y t e E he q ih =>
    rcases List.mem_cons.mp hu with rfl|ht
    · rfl
    · have hxy := h e (by simp)
      have hh := ih (fun g hg => h g (List.mem_cons_of_mem e hg)) ht
      rcases he with rfl|rfl
      · exact hh.trans hxy.symm
      · exact hh.trans hxy

private theorem countOnce {s : List Pair} (nd : s.Nodup) {e : Pair} (h : e ∈ s) :
    s.count e = 1 := by
  rw [(List.perm_cons_erase h).count_eq, List.count_cons_self,
    List.count_eq_zero.mpr (nd.not_mem_erase)]

private theorem selection {E : List Pair} (sub : E ⊆ edges124) (nd : E.Nodup) :
    (edges124.filter E.contains).Perm E := by
  have graph : edges124.Nodup := by decide +kernel
  have clean : (edges124.filter E.contains).Nodup :=
    List.Nodup.sublist List.filter_sublist graph
  apply List.perm_iff_count.mpr
  intro e
  by_cases h : e ∈ E
  · have he : e ∈ edges124.filter E.contains :=
      List.mem_filter.mpr ⟨sub h,List.contains_iff_mem.mpr h⟩
    rw [countOnce clean he, countOnce nd h]
  · rw [List.count_eq_zero.mpr h]
    exact List.count_eq_zero.mpr (by simp [h])

theorem noClosedPermutation : ¬ ∃ l, closed l = true ∧ l.Perm (List.range n) := by
  rintro ⟨l,h,hp⟩
  cases l with
  | nil => contradiction
  | cons x t =>
    have nd := hp.nodup_iff.mpr List.nodup_range
    have hx := List.mem_range.mp (hp.mem_iff.mp (List.mem_cons_self ..))
    obtain ⟨E,sub,p⟩ := tracing x x t hx h
    have len := hp.length_eq
    rw [List.length_cons, List.length_range] at len
    change t.length + 1 = 124 at len
    have eq := selection sub (distinct p nd (List.nodup_cons.mp nd).1 (by omega))
    apply nonHamiltonian124 E.contains
    · exact (eq.flatMap_right ends).trans ((incidence p).trans (hp.append hp))
    · intro f u hu v hv ne
      apply Classical.byContradiction
      intro hbad
      have same : ∀ e ∈ E, f e.1 = f e.2 := by
        intro e he
        apply Classical.byContradiction
        intro hneq
        exact hbad ⟨e,eq.mem_iff.mpr he,hneq⟩
      exact ne ((monoColor p f same u (hp.mem_iff.mpr hu)).trans
        (monoColor p f same v (hp.mem_iff.mpr hv)).symm)

/-- Follow the tail of a simple cycle, including the closing step.
The previous vertex may be the root only when a further vertex remains. -/
private theorem returnTail (x p q : Nat) (ys : List Nat) (budget : Nat)
    (path : follows x q ys = true) (nd : (q :: ys).Nodup)
    (fresh : x ∉ q :: ys) (back : p ∉ ys) (last : ys = [] → x ≠ p)
    (room : ys.length + 1 ≤ budget) : Returns x p q budget := by
  induction ys generalizing p q budget with
  | nil =>
    have edge : x ∈ adj q := by simpa [follows] using path
    cases budget with
    | zero => simp at room
    | succ k => exact .step edge (last rfl) (.stop q k)
  | cons y ys ih =>
    have head : y ∈ adj q ∧ follows x y ys = true := by simpa [follows] using path
    have nx : x ≠ q := fun h => fresh (List.mem_cons.mpr (.inl h))
    have tail : x ∉ y :: ys := fun h => fresh (List.mem_cons.mpr (.inr h))
    have ny : y ≠ p := fun h => back (List.mem_cons.mpr (.inl h.symm))
    obtain ⟨nq,nd'⟩ := List.nodup_cons.mp nd
    cases budget with
    | zero => omega
    | succ k =>
      apply Returns.step head.1 ny
      exact ih q y k head.2 nd' tail (fun h => nq (List.mem_cons.mpr (.inr h)))
        (fun _ => nx) (by simp only [List.length_cons] at room; omega)

/-- A closed list of at least three distinct vertices cannot have length
less than eight. Its first edge would leave at most six steps to return. -/
theorem cycleLower (c : List Nat) (nd : c.Nodup) (len : 3 ≤ c.length)
    (inside : c.all (· < n) = true) (cycle : closed c = true) : 8 ≤ c.length := by
  match c with
  | [] => simp at len
  | [_] => simp at len
  | x :: y :: ys =>
    have hx : x < n := of_decide_eq_true (List.all_eq_true.mp inside x (List.mem_cons_self ..))
    have start : y ∈ adj x ∧ follows x y ys = true := by simpa [closed,follows] using cycle
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    apply Nat.le_of_not_gt
    intro small
    apply noShorter x hx y start.1
    simp only [List.length_cons] at len small
    exact returnTail x x y ys 6 start.2 tail fresh
      (fun h => fresh (List.mem_cons.mpr (.inr h))) (by intro h; subst ys; simp at len) (by omega)

#print axioms cycleLower

/-- A cubic hypohamiltonian graph on 124 vertices of girth exactly eight.
    The same closed-permutation model is used before and after deletion. -/
theorem hypohamiltonian124 :
    n = 124 ∧
    (∀ x, x < n → vertexOK x) ∧
    (octagon.Nodup ∧ octagon.length = 8 ∧ octagon.all (· < n) = true ∧
      closed octagon = true) ∧
    (∀ x, x < n → ∀ y ∈ adj x, ¬ Returns x x y 6) ∧
    (∀ c : List Nat, c.Nodup → 3 ≤ c.length → c.all (· < n) = true →
      closed c = true → 8 ≤ c.length) ∧
    (¬ ∃ l, closed l = true ∧ l.Perm (List.range n)) ∧
    (∀ x, x < n → ∃ l, closed l = true ∧ l.Perm ((List.range n).erase x)) :=
  ⟨rfl, simpleCubic, exactEight, noShorter, cycleLower, noClosedPermutation, everyDeletion⟩

#print axioms noClosedPermutation
#print axioms hypohamiltonian124
end Eight
