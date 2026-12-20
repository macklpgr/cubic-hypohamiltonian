import Base
open Cubic
namespace CGCat
variable {V : Type} [DecidableEq V]

def mark (x y : V) : Nat := if x = y then 1 else 0

def count : List (V × V) → V → Nat
  | [], _ => 0
  | (a,b)::es, v => mark v a + mark v b + count es v

def Lip (f : V → Nat) (es : List (V × V)) : Prop :=
  ∀ e ∈ es, f e.1 ≤ f e.2 + 1 ∧ f e.2 ≤ f e.1 + 1

theorem peel {x : V} {F : List (V × V)} (h : count F x ≠ 0) :
    ∃ y G, G.length + 1 = F.length ∧ (G : List (V × V)) ⊆ F ∧
      ((x,y) ∈ F ∨ (y,x) ∈ F) ∧
      ∀ v, count F v = mark v x + mark v y + count G v := by
  induction F with
  | nil => simp [count] at h
  | cons e F ih =>
    obtain ⟨a,b⟩ := e
    by_cases ha : x = a
    · subst a
      exact ⟨b, F, rfl, List.subset_cons_of_subset _ (List.Subset.refl _),
        Or.inl (by simp), fun v => rfl⟩
    by_cases hb : x = b
    · subst b
      exact ⟨a, F, rfl, List.subset_cons_of_subset _ (List.Subset.refl _),
        Or.inr (by simp), fun v => by simp [count,Nat.add_comm]⟩
    simp [count,mark,ha,hb] at h
    obtain ⟨y,G,hlen,hs,he,hd⟩ := ih h
    refine ⟨y, (a,b)::G, by simp [hlen], ?_, ?_, ?_⟩
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | h'
      · simp
      · exact List.mem_cons.mpr (.inr (hs h'))
    · simp only [List.mem_cons]
      exact he.elim (fun hy => .inl (.inr hy)) (fun hy => .inr (.inr hy))
    · intro v
      simp only [count,hd]
      omega

/-- From one odd vertex, a subgraph needs enough edges to leave every region
whose other vertices all have even degree. -/
theorem escape {es : List (V × V)} {f : V → Nat} (lip : Lip f es)
    (k : Nat) (F : List (V × V)) (x : V)
    (hs : F ⊆ es)
    (h : ∀ v, f v < k → (count F v + mark v x) % 2 = 0) :
    k ≤ f x + F.length := by
  by_cases hlt : f x < k
  · have hh := h x hlt
    simp [mark] at hh
    obtain ⟨y,G,hlen,sub,he,hd⟩ := peel (F := F) (x := x) (by omega)
    have hdist : f y ≤ f x + 1 := by
      rcases he with a|b
      · exact (lip _ (hs a)).2
      · exact (lip _ (hs b)).1
    have hG : ∀ v, f v < k → (count G v + mark v y) % 2 = 0 := by
      intro v hv
      have hv' := h v hv
      rw [hd] at hv'
      omega
    have step := escape lip k G y (fun _ h' => hs (sub h')) hG
    omega
  · omega
termination_by F.length
decreasing_by omega


theorem count_deg (F : Edges V) (v : V) : count F v = deg F v := by
  induction F with
  | nil => simp [count,deg]
  | cons e F ih =>
    obtain ⟨a,b⟩ := e
    unfold deg at *
    simp only [count, ih, List.flatMap_cons, ends, List.count_append,
      List.count_cons, List.count_nil, mark, beq_iff_eq]
    simp only [eq_comm (a := a) (b := v), eq_comm (a := b) (b := v)]
    omega

def lipCheck (f : V → Nat) (E : Edges V) : Bool :=
  E.all fun e => f e.1 ≤ f e.2 + 1 && f e.2 ≤ f e.1 + 1

omit [DecidableEq V] in
theorem lip_true {f : V → Nat} {E : Edges V} (h : lipCheck f E = true) :
    Lip f E := by
  simpa [lipCheck, Lip] using h

/-- One potential per edge. Only the later edges are needed to exclude
an even subgraph starting at this edge. -/
def separated : Edges V → List (V → Nat) → Bool
  | [], _ => true
  | _, [] => false
  | (a,b)::es, f::fs =>
    (f a == 0) && (7 ≤ f b) && lipCheck f es && separated es fs

theorem highOfSep {E : Edges V} {fs : List (V → Nat)} (h : separated E fs = true) :
    High 8 E := by
  intro F hf hc hn
  induction E generalizing F fs with
  | nil => simp_all
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    cases fs with
    | nil => contradiction
    | cons f fs =>
      simp only [separated,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨⟨⟨ha,hb⟩,lip⟩,hs⟩ := h
      rcases List.sublist_cons_iff.mp hf with keep|⟨L,rfl,hl⟩
      · exact ih hs _ keep hc hn
      have hb' : ∀ v, f v < 7 → (count L v + mark v a)%2 = 0 := by
        intro v hv
        have hvb : v ≠ b := by rintro rfl; omega
        have hv' := Nat.even_iff.mp (hc v)
        rw [← count_deg,count,show mark v b = 0 by simp [mark,hvb]] at hv'
        omega
      have := escape (lip_true lip) 7 L a hl.subset hb'
      simp only [List.length_cons]
      omega

/-- Lower bound for any nonempty set of boundary pins, with stronger
bounds when all other active pins are far away. -/
theorem trace_bound {P : Piece V} {F : Edges V} {b : List Port}
    (hi : Function.Injective P.port)
    (hs : F.Sublist P.es) (hd : b.Nodup) (ht : P.Trace F b)
    (i : Port) (hmem : i ∈ b)
    (f : V → Nat) (k : Nat) (h0 : f (P.port i) = 0)
    (hlip : Lip f P.es)
    (far : ∀ j ∈ b, j ≠ i → k ≤ f (P.port j)) :
    k ≤ F.length := by
  have hh : ∀ v, f v < k → (count F v + mark v (P.port i)) % 2 = 0 := by
    intro v hv
    have ht' := Nat.even_iff.mp (ht v)
    rw [count_deg]
    by_cases he : v = P.port i
    · subst v
      have pos : 0 < (b.map P.port).count (P.port i) :=
        List.count_pos_iff.mpr (List.mem_map_of_mem hmem)
      have le := List.nodup_iff_count_le_one.mp (hd.map hi) (P.port i)
      simp only [mark,if_true]
      omega
    · have hnone : v ∉ b.map P.port := by
        intro hv'
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
        have hne : j ≠ i := fun hij => he (congrArg P.port hij)
        exact Nat.not_le.mpr hv (far j hj hne)
      rw [List.count_eq_zero.mpr hnone] at ht'
      simpa [mark,he] using ht'
  simpa [h0] using escape hlip k F (P.port i) hs.subset hh

def portCheck (P : Piece V) (d : Nat) (fs : Port → V → Nat) : Prop :=
  ∀ i, fs i (P.port i) = 0 ∧ lipCheck (fs i) P.es = true ∧
    ∀ j : Port, j ≠ i → d ≤ fs i (P.port j) ∧
      (i.val % 2 = j.val % 2 → 4 ≤ fs i (P.port j))

def Wide (P : Piece V) : Prop :=
  ∀ F, F.Sublist P.es → ∀ b : List Port, b.Nodup → b ≠ [] →
    P.Trace F b → 2 ≤ b.length ∧ 5 ≤ F.length

theorem port_bounds {P : Piece V} {d : Nat} {fs : Port → V → Nat}
    (hi : Function.Injective P.port) (hx : portCheck P d fs)
    {F : Edges V} (hs : F.Sublist P.es) {b : List Port} (hd : b.Nodup)
    (hn : b ≠ []) (ht : P.Trace F b) :
    2 ≤ b.length ∧ d ≤ F.length ∧
    ((b.Perm [0,2] ∨ b.Perm [1,3]) → 4 ≤ F.length) := by
  have hit : ∀ i ∈ b, ∀ k, (∀ j ∈ b, j ≠ i → k ≤ fs i (P.port j)) → k ≤ F.length :=
    fun i h k hf => trace_bound hi hs hd ht i h _ k (hx i).1 (lip_true (hx i).2.1) hf
  cases b with
  | nil => contradiction
  | cons i b =>
    have use := hit i (by simp)
    refine ⟨?_,use d (fun j _ hn' => ((hx i).2.2 j hn').1),?_⟩
    · cases b with
      | nil =>
        have := use (F.length+1) (by simp)
        omega
      | cons j b => simp
    · intro h
      apply use
      intro j hj hne
      apply ((hx i).2.2 j hne).2
      have hmem : i ∈ i::b := by simp
      rcases h with h|h
      · have u := h.mem_iff.mp hmem
        have v := h.mem_iff.mp hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at u v
        rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> decide
      · have u := h.mem_iff.mp hmem
        have v := h.mem_iff.mp hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at u v
        rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> decide

theorem wide_bound {P : Piece V} (h : High 8 P.es) (w : Wide P) :
    P.Bound 8 := by
  refine ⟨h,?_⟩
  intro F hs b hd hn ht
  obtain ⟨hl,h5⟩ := w F hs b hd hn ht
  exact ⟨hl, by omega, by omega, fun _ => by omega⟩

end CGCat
