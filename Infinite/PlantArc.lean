import LeadContracts
import RingNet

namespace CubicRing
open Cubic Equiv

variable {m t d k : ℕ} [NeZero m]

/-- The two edges added at step k join R(1,k) to R(1,k+1) via L(1,k+1).
    The list order only records the selected edges, not their traversal. -/
private def arcEdges (m : ℕ) [NeZero m] : ℕ → List (E m)
  | 0 => []
  | k+1 => (R 1 (Fin.ofNat m k), L 1 (Fin.ofNat m (k+1))) ::
      (R 1 (Fin.ofNat m (k+1)), L 1 (Fin.ofNat m (k+1))) :: arcEdges m k

private theorem arcLength : (arcEdges m d).length = 2*d := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [arcEdges,List.length_cons,ih]; omega

private theorem arcDegrees (v : V m) :
    Even (deg (arcEdges m d) v + (if R 1 0=v then 1 else 0)
       + (if R 1 (Fin.ofNat m d)=v then 1 else 0)) := by
  induction d with
  | zero =>
    have h0 : Fin.ofNat m 0 = 0 := by apply Fin.ext; simp
    simp only [arcEdges,degNil,h0,Nat.even_iff]
    omega
  | succ k ih =>
    simp only [arcEdges,degCons,Nat.even_iff] at ih ⊢
    omega

private theorem arcMem {e : E m} (h : e ∈ arcEdges m d) :
    ∃ k < d, e = (R 1 (Fin.ofNat m k), L 1 (Fin.ofNat m (k+1))) ∨
      e = (R 1 (Fin.ofNat m (k+1)), L 1 (Fin.ofNat m (k+1))) := by
  induction d with
  | zero => simp [arcEdges] at h
  | succ k ih =>
    simp only [arcEdges,List.mem_cons] at h
    rcases h with h|h|h
    · exact ⟨k,by omega,.inl h⟩
    · exact ⟨k,by omega,.inr h⟩
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩

private theorem arcNodup (hm : d < m) : (arcEdges m d).Nodup := by
  induction d with
  | zero => exact .nil
  | succ k ih =>
    have hnew (a : Fin m) : (R 1 a,L 1 (Fin.ofNat m (k+1))) ∉ arcEdges m k := by
      intro h
      obtain ⟨j,hj,h|h⟩ := arcMem h <;>
        have he := congrArg (fun e : E m => e.2.2.2.val) h <;>
        change (Fin.ofNat m (k+1)).val = (Fin.ofNat m (j+1)).val at he <;>
        rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt hm,
            Nat.mod_eq_of_lt (by omega : j+1 < m)] at he <;> omega
    rw [arcEdges,List.nodup_cons,List.nodup_cons]
    refine ⟨?_,hnew _,ih (by omega)⟩
    rw [List.mem_cons]
    rintro (h|h)
    · have he := congrArg (fun e : E m => e.1.2.2.val) h
      change (Fin.ofNat m k).val = (Fin.ofNat m (k+1)).val at he
      rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt hm,
          Nat.mod_eq_of_lt (by omega : k < m)] at he
      omega
    · exact hnew _ h

private theorem arcRotate (hm : k+1 < m) :
    finRotate m (Fin.ofNat m k) = Fin.ofNat m (k+1) := by
  cases m with
  | zero => omega
  | succ m =>
    apply Fin.ext
    have hk1 : (Fin.ofNat (m+1) (k+1)).val = k+1 := Nat.mod_eq_of_lt hm
    rw [coe_finRotate,hk1]
    have hk : (Fin.ofNat (m+1) k).val = k := Nat.mod_eq_of_lt (by omega)
    split
    · next e => rw [e,Fin.val_last] at hk; omega
    · omega

omit [NeZero m] in
private theorem bareSide (ht : k < t) (b : Bool) (i : Fin m) :
    (R k i,L k (shift b i)) ∈ bare m t :=
  List.mem_flatMap.mpr ⟨k,List.mem_range.mpr ht,
    List.mem_append.mpr (by cases b
                            · exact .inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
                            · exact .inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))⟩

private theorem arcSubset (ht : 3 ≤ t) (hm : d < m) : arcEdges m d ⊆ bare m t := by
  intro e he
  obtain ⟨k,hk,rfl|rfl⟩ := arcMem he
  · have h := bareSide (by omega : 1 < t) true (Fin.ofNat m k)
    change (R 1 _,L 1 (finRotate m (Fin.ofNat m k))) ∈ _ at h
    rw [arcRotate (by omega : k+1 < m)] at h
    exact h
  · exact bareSide (by omega : 1 < t) false _

private theorem arcRetained (i : Fin m) :
    remove (R 0 i) (L 0 i) (arcEdges m d) = arcEdges m d := by
  unfold remove
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨k,_,rfl|rfl⟩ := arcMem he <;> simp [L,R]

private theorem arcConstants (hm : 2 < m) :
    (0 : Fin m) ≠ 1 ∧ (0 : Fin m) ≠ 2 ∧ (1 : Fin m) ≠ 2 := by
  have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < m)
  have h2 : (2 : Fin m).val = 2 := Nat.mod_eq_of_lt hm
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have he := congrArg Fin.val h <;>
    simp only [Fin.val_zero,h1,h2] at he <;> omega

/-- Removing the roots at index 0 leaves the second planted edge, followed
    by the segment of the cycle of layer 1 back to index 0. -/
theorem plantArc (hd : 1 ≤ d) (ht : 3 ≤ t) (hm : 2*d+8 ≤ m) :
    ∃ C, List.Sublist C (remove (R 0 0) (L 0 0) (bare m t ++ planted m d)) ∧
      (∀ v, Even (deg C v + [L 0 (1 : Fin m),R 1 0].count v)) ∧ C.length = 2*d+1 := by
  let P : List (E m) := [(L 0 1,R 1 (Fin.ofNat m d))]
  have hP : P.Sublist (planted m d) := List.Sublist.cons _ (.refl _)
  have hsub := subApp (List.subperm_of_subset (arcNodup (by omega : d < m))
      (arcSubset ht (by omega))) hP.subperm
  have h : (remove (R 0 0) (L 0 0) (arcEdges m d ++ P)).Subperm
      (remove (R 0 0) (L 0 0) (bare m t ++ planted m d)) := List.Subperm.filter _ hsub
  have h0 := (arcConstants (by omega : 2 < m)).1.symm
  have he : remove (R 0 0) (L 0 0) (arcEdges m d ++ P) = arcEdges m d ++ P := by
    unfold remove
    rw [List.filter_append]
    have er := arcRetained (d:=d) (0 : Fin m)
    unfold remove at er
    rw [er]
    simp [P,L,R,h0]
  rw [he] at h
  obtain ⟨C,p,s⟩ := h
  refine ⟨C,s,?_,by simp [p.length_eq,P,arcLength]⟩
  intro v
  rw [degPerm p]
  have hdv := arcDegrees (d:=d) v
  simp only [P,degApp,degCons,degNil,List.count_cons,List.count_nil,beq_iff_eq,
    Nat.even_iff] at hdv ⊢
  omega

/-- Removing the roots at index 2 preserves the cycle through the planted
    edges, the arc in layer 1 and the two-edge turn through R(0,0). -/
theorem plantOct (hd : 1 ≤ d) (ht : 3 ≤ t) (hm : 2*d+8 ≤ m) :
    ∃ C, List.Sublist C (remove (R 0 2) (L 0 2) (bare m t ++ planted m d)) ∧
      Closed C ∧ C.length = 2*d+4 := by
  let A : E m := (R 0 (0 : Fin m), L 0 0)
  let B : E m := (R 0 (0 : Fin m), L 0 1)
  obtain ⟨h01,h02,h12⟩ := arcConstants (by omega : 2 < m)
  have hnew (i : Fin m) : (R 0 0,L 0 i) ∉ arcEdges m d := by
    intro h
    obtain ⟨k,_,h|h⟩ := arcMem h <;> simp [R] at h
  have nd : (A :: B :: arcEdges m d).Nodup := by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨not_or.mpr ⟨by simp [A,B,L,h01],hnew _⟩,hnew _,arcNodup (by omega)⟩
  have sub : A :: B :: arcEdges m d ⊆ bare m t := by
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact bareSide (by omega : 0 < t) false _
    · have hz : finRotate m 0 = 1 := by
        cases m with
        | zero => omega
        | succ m => exact finRotate_apply_zero
      have h := bareSide (by omega : 0 < t) true (0 : Fin m)
      change (R 0 0,L 0 (finRotate m 0)) ∈ _ at h
      rw [hz] at h
      exact h
    · exact arcSubset ht (by omega : d < m) he
  let S := (A :: B :: arcEdges m d) ++ planted m d
  have hsub : S.Subperm (bare m t ++ planted m d) :=
    subApp (List.subperm_of_subset nd sub) (.refl _)
  have h : (remove (R 0 2) (L 0 2) S).Subperm
      (remove (R 0 2) (L 0 2) (bare m t ++ planted m d)) := List.Subperm.filter _ hsub
  have he : remove (R 0 2) (L 0 2) S = S := by
    have er := arcRetained (d:=d) (2 : Fin m)
    unfold remove at er ⊢
    simp only [S,List.filter_append,List.filter_cons,er]
    simp [A,B,planted,L,R,h02,h12]
  rw [he] at h
  obtain ⟨C,p,s⟩ := h
  refine ⟨C,s,?_,by simp [p.length_eq,S,planted,arcLength]⟩
  intro v
  rw [degPerm p]
  have hdv := arcDegrees (d:=d) v
  simp only [S,A,B,planted,degApp,degCons,degNil,Nat.even_iff] at hdv ⊢
  omega

#print axioms plantOct
#print axioms plantArc
end CubicRing
