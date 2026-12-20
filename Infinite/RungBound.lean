import RungCore
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Cubic.Rung
open List WithPair

variable {V : Type} [DecidableEq V]
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

-- The boundary of an edge set has even cardinality.
theorem parity {P : Piece V} {F : Edges V} {B : List Port}
    (h : P.Trace F B) : Even B.length := by
  have even : 2 ∣ (F.flatMap ends ++ B.map P.port).length := by
    rw [← List.sum_toFinset_count_eq_length]
    apply Finset.dvd_sum
    intro x _
    rw [List.count_append]
    exact even_iff_two_dvd.mp (h x)
  have length (L : Edges V) : (L.flatMap ends).length = 2 * L.length := by
    induction L with
    | nil => rfl
    | cons e t ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have h2 : (ends e).length = 2 := rfl
      omega
  rw [List.length_append,List.length_map,length] at even
  rw [Nat.even_iff]
  omega

theorem smallBound (P : Piece V) {g : ℕ} (hg : g ≤ 5) (valid : P.Valid)
    (hi : High g P.es) : P.Bound g := by
  refine ⟨hi,?_⟩
  intro F _ B nd non t
  have ev := Nat.even_iff.mp (parity t)
  have pos : 0 < B.length := List.length_pos_iff.mpr non
  have long : F ≠ [] := by
    intro eq; subst F
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil B non
    have cnt : (B.map P.port).count (P.port p) = 1 := by
      rw [(nd.map valid.inj).count,if_pos (List.mem_map_of_mem hp)]
    have h := Nat.even_iff.mp (t (P.port p))
    simp [cnt,deg] at h
  have := List.length_pos_iff.mpr long
  exact ⟨by omega,by omega,by omega,fun _ => by omega⟩

theorem paritySpan {R : Edges Tip} {s : Bool} (h : R <+ span s)
    (ev : ∀ c : Bool, Even ((z (R.flatMap ends)).count c)) : R = [] ∨ R = span s := by
  unfold span at h
  have x0 := Nat.even_iff.mp (ev false)
  have x1 := Nat.even_iff.mp (ev true)
  rcases List.sublist_cons_iff.mp h with h1|⟨_,rfl,h1⟩
  all_goals rcases List.sublist_cons_iff.mp h1 with h2|⟨_,rfl,h2⟩
  all_goals rcases List.sublist_cons_iff.mp h2 with h3|⟨_,rfl,h3⟩
  all_goals
    rw [List.sublist_nil] at h3
    subst_vars
    first | exact .inl rfl | exact .inr rfl | simp [z,freshSide,ends,x,y] at x0 x1

variable (P : Piece V)

theorem span_closed {s : Bool} {F : Edges V} :
    Closed (graft P (span s) F) ↔ P.Trace F [0,a s] := by
  have atOld (v : V) : deg (graft P (span s) F) (old v) =
      deg F v + ([0,a s].map P.port).count v := by
    rw [oDeg]
    have eq : (o ((span s).flatMap ends)).Perm [0,a s] := .swap 0 _ []
    rw [(eq.map P.port).count_eq, Nat.add_comm]
  constructor
  · intro cl v; rw [← atOld]; exact cl _
  · rintro ht (c|v)
    · rw [zDeg,Nat.even_iff]
      cases s <;> cases c <;> decide
    · rw [atOld]; exact ht _

theorem span_high {g k : ℕ} (s : Bool) (h : P.Bound g) (le : k ≤ g)
    (gap : g = 8 ∧ k = 5 ∨ g = 5 ∧ k = 4) : High k (extend P s).es := by
  intro C hs cl ne
  change C <+ graft P (span s) P.es at hs
  obtain ⟨A,B,rfl,sa,sb⟩ := List.sublist_append_iff.mp hs
  obtain ⟨R,sr,rfl⟩ := List.sublist_map_iff.mp sa
  obtain ⟨F,sf,rfl⟩ := List.sublist_map_iff.mp sb
  change Closed (graft P R F) at cl
  change k ≤ (graft P R F).length
  rw [size]
  have ev : ∀ c, Even ((z (R.flatMap ends)).count c) :=
    fun c => by rw [← zDeg P R F]; exact cl _
  rcases paritySpan sr ev with rfl|rfl
  · have closed : Closed F := by
      intro v
      have e := cl (old v)
      rw [oDeg] at e
      simpa [o] using e
    have nf : F ≠ [] := by intro eq; subst F; exact ne rfl
    exact le.trans (by simpa using h.high F sf closed nf)
  · have trace := (span_closed P).mp cl
    have nd : [0,a s].Nodup := by cases s <;> decide
    obtain ⟨_,a1,a2,_⟩ := h.openPath F sf _ nd (by simp) trace
    change k ≤ 3 + F.length
    omega

theorem xyTrace (s : Bool) : ∃ F, F <+ (extend P s).es ∧ (extend P s).Trace F [0,2] ∧ F.length = 1 := by
  have sub1 : [(x,y)] <+ span s := by cases s <;> decide
  refine ⟨graft P [(x,y)] [],sub P sub1 (List.nil_sublist _),?_,rfl⟩
  rintro (c|v)
  · rw [zDeg,zPins,Nat.even_iff]
    cases s <;> cases c <;> decide
  · rw [oDeg,oPins,Nat.even_iff]
    rfl

theorem fourSharp {U : Type} [DecidableEq U] (Q : Piece U)
    (edge : ∃ F, F <+ Q.es ∧ Q.Trace F [0,2] ∧ F.length = 1) :
    (extend Q false).Sharp 4 := by
  obtain ⟨F,sf,trace,len⟩ := edge
  have sl : (graft Q (span false) F).length = 4 := by rw [size,len]; rfl
  exact .inl ⟨_,sub Q (Sublist.refl _) sf,(span_closed Q).mpr trace,sl,
    fun e => by rw [e] at sl; contradiction⟩

end Cubic.Rung
