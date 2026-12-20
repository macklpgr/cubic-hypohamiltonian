import Base
import Switch

/-! Finite neighborhoods in the edge-list model. Deleting the root lowers the
degree of each neighbor, so the recursive calls have at most two branches.
The second conclusion localizes any sublist without choosing a shortest path. -/

namespace CubicSafe
open Cubic

variable {V : Type} [DecidableEq V]

private def touch (a : V) (e : V × V) : Bool := e.1 == a || e.2 == a

private def away (a : V) (E : Edges V) := E.filter fun e => !(touch a e)

private def neighbors (E : Edges V) (a : V) : Finset V :=
  ((E.filter (touch a)).map fun e => if e.1 = a then e.2 else e.1).toFinset

private theorem neighbors_le (E : Edges V) (a : V) : (neighbors E a).card ≤ deg E a := by
  unfold neighbors
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  induction E with
  | nil => simp [deg]
  | cons e E ih =>
    rcases e with ⟨x,y⟩
    unfold deg at *
    by_cases hx : x = a <;> by_cases hy : y = a <;>
      simp [touch, hx, hy, ends] <;> omega

private theorem away_split (E : Edges V) (a v : V) :
    deg (away a E) v + deg (E.filter (touch a)) v = deg E v := by
  unfold deg away
  induction E with
  | nil => rfl
  | cons e E ih =>
    cases he : touch a e <;>
      simp only [List.filter_cons, he, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_false, if_true, List.flatMap_cons, List.count_append] <;> omega

private theorem neighbor_drop {E : Edges V} {a b : V} (hb : b ∈ neighbors E a) :
    deg (away a E) b < deg E b := by
  have hs := away_split E a b
  suffices 0 < deg (E.filter (touch a)) b by omega
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  refine List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
  split <;> simp [ends]

private theorem both_neighbors {x y : V} {E : Edges V} (h : (x,y) ∈ E) :
    y ∈ neighbors E x ∧ x ∈ neighbors E y := by
  constructor
  · refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x,y), ?_, ?_⟩)
    · simp [touch,h]
    · simp
  · refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x,y), ?_, ?_⟩)
    · simp [touch,h]
    · by_cases hxy : x = y <;> simp [hxy]

private def Captures (E : Edges V) (g : ℕ) (a : V) (B : Finset V) : Prop :=
  ∀ K : Edges V, K ⊆ E → K.length ≤ g →
    ∃ f : V → Bool, ConstOn K f ∧ f a = true ∧ ∀ v, f v = true → v ∈ B

private theorem capture_step {E : Edges V} {g : ℕ} {a : V} {B : V → Finset V}
    (hB : ∀ b, Captures (away a E) g b (B b)) :
    Captures E (g+1) a (insert a ((neighbors E a).biUnion B)) := by
  classical
  intro K hK hk
  by_cases h : (away a K).length ≤ g
  · have hs : away a K ⊆ away a E := List.filter_subset _ hK
    choose f hc hr hm using fun b => hB b (away a K) hs h
    let q := fun v => decide (v = a ∨ ∃ b ∈ neighbors E a, f b v = true)
    have qa : q a = true := by simp [q]
    have qn (b) (hb : b ∈ neighbors E a) : q b = true :=
      decide_eq_true (Or.inr ⟨b,hb,hr b⟩)
    refine ⟨q, ?_, qa, ?_⟩
    · rintro ⟨x,y⟩ he
      change q x = q y
      by_cases hx : x = a
      · subst x
        exact qa.trans (qn y (both_neighbors (hK he)).1).symm
      by_cases hy : y = a
      · subst y
        exact (qn x (both_neighbors (hK he)).2).trans qa.symm
      have he' : (x,y) ∈ away a K := by simp [away,touch,he,hx,hy]
      have hf (b) : f b x = f b y := hc b (x,y) he'
      simp [q,hx,hy,hf]
    · intro v hv
      apply Finset.mem_insert.mpr
      rcases of_decide_eq_true hv with h | ⟨b,hb,hv⟩
      · exact Or.inl h
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨b,hb,hm b v hv⟩)
  · refine ⟨fun v => decide (v = a), ?_, by simp, ?_⟩
    · intro e he
      have hnt : (!(touch a e)) = true := by
        by_contra hno
        have hlt : (away a K).length < K.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨e,he,hno⟩
        omega
      simp [touch] at hnt
      simp [hnt.1,hnt.2]
    · intro v hv
      exact Finset.mem_insert.mpr (Or.inl (of_decide_eq_true hv))

private theorem ball_aux (E : Edges V) (g : ℕ) (hdeg : ∀ v, deg E v ≤ 3) (a : V) :
    ∃ B : Finset V, B.card ≤ deg E a * (2^g - 1) + 1 ∧ Captures E g a B := by
  induction g generalizing E a with
  | zero =>
    refine ⟨{a}, by simp, ?_⟩
    intro K _ hk
    have : K = [] := List.length_eq_zero_iff.mp (by omega)
    subst K
    exact ⟨fun v => decide (v = a), by simp [ConstOn], by simp, by simp⟩
  | succ g ih =>
    have hd (v : V) : deg (away a E) v ≤ 3 := by
      have := away_split E a v
      have := hdeg v
      omega
    choose B hb hc using fun b => ih (away a E) hd b
    refine ⟨_, ?_, capture_step hc⟩
    have hlim (b : V) (h : b ∈ neighbors E a) : (B b).card ≤ 2^(g+1) - 1 := by
      have h₁ := neighbor_drop h
      have h₂ := hdeg b
      have h₃ := (hb b).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right (2^g - 1) (show deg (away a E) b ≤ 2 by omega)) _)
      rw [Nat.pow_succ]
      have : 0 < 2^g := Nat.pow_pos (by decide)
      omega
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (Finset.card_biUnion_le_card_mul _ _ _ hlim).trans
      (Nat.mul_le_mul_right _ (neighbors_le E a))

/-- One small set works for every selection of at most g edges. Inside it
there is a union of components of the selection containing the root. -/
theorem ball (E : Edges V) (g : ℕ) (hdeg : ∀ v, deg E v ≤ 3) (a : V) :
    ∃ B : Finset V, B.card < 3 * 2^g ∧ ∀ K : Edges V, K ⊆ E → K.length ≤ g →
      ∃ f : V → Bool, ConstOn K f ∧ f a = true ∧ ∀ v, f v = true → v ∈ B := by
  obtain ⟨B, hb, hc⟩ := ball_aux E g hdeg a
  refine ⟨B,hb.trans_lt ?_,hc⟩
  have := Nat.mul_le_mul_right (2^g - 1) (hdeg a)
  have : 0 < 2^g := Nat.pow_pos (by decide)
  omega

end CubicSafe
