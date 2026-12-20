import AssemblyCore

/- Finite lemma used for the girth. If a nonempty external selection is even
   at each tree vertex, and no piece has a single external incidence, then it
   uses at least four edges. With exactly four it visits either two pieces
   or two same-row ports of one piece. The exhaustive check prunes a branch
   as soon as a tree vertex has odd degree with no incident edges left. -/
namespace Cubic.Assembly
open List Node

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def evenTree (R : Edges Node) := ∀ t, Even (deg R (tree t))
def sameRow (b : List Port) :=
  b == [0,2] || b == [2,0] || b == [1,3] || b == [3,1]

def goodEnd (R : Edges Node) : Bool :=
  R.isEmpty ||
  ports.any (fun i => (boundary R i).length == 1) ||
  (decide (4 ≤ R.length) &&
    ports.any (fun i => !((boundary R i).isEmpty) &&
      (decide (5 ≤ R.length) || sameRow (boundary R i) ||
       ports.any (fun j => j != i && !((boundary R j).isEmpty)))))

def can (A W : Edges Node) : Node → Bool
  | tree t => deg A (tree t) % 2 == 0 || deg W (tree t) != 0
  | pin _ _ => true

def stopLong (A : Edges Node) :=
  decide (5 ≤ A.length) && ports.any (fun i => !((boundary A i).isEmpty))

def scan (A : Edges Node) : Edges Node → Bool
  | [] => goodEnd A
  | e::W =>
    if stopLong A then true
    else
      (!(can A W e.1 && can A W e.2) || scan A W) &&
      (!(can (A ++ [e]) W e.1 && can (A ++ [e]) W e.2) || scan (A ++ [e]) W)

theorem can_sound {A Z W : Edges Node} (h : Z <+ W) (ev : evenTree (A ++ Z)) (x : Node) :
    can A W x = true := by
  cases x with
  | pin => rfl
  | tree t =>
    have e := Nat.even_iff.mp (ev t)
    unfold deg at e
    rw [flatMap_append,count_append] at e
    have le : deg Z (tree t) ≤ deg W (tree t) := by
      apply List.Sublist.count_le
      clear e ev
      induction h with
      | slnil => exact Sublist.refl _
      | cons a _ ih =>
        rw [flatMap_cons]
        exact ih.trans (sublist_append_right _ _)
      | cons₂ a _ ih =>
        rw [flatMap_cons,flatMap_cons]
        exact (Sublist.refl _).append ih
    simp only [can,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
    unfold deg at *
    omega

theorem long_sound {A : Edges Node} (h : stopLong A = true) (Z : Edges Node) :
    goodEnd (A ++ Z) = true := by
  simp only [stopLong,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
  obtain ⟨len,i,hi,non⟩ := h
  have le : 5 ≤ (A ++ Z).length := by rw [length_append]; omega
  have n : boundary (A ++ Z) i ≠ [] := by
    unfold boundary at *
    rw [flatMap_append,filterMap_append]
    exact fun h => non (List.append_eq_nil_iff.mp h).1
  unfold goodEnd
  rw [Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (by omega),List.any_eq_true.mpr ⟨i,hi,?_⟩⟩
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,decide_eq_true_eq]
  exact ⟨n,.inl (.inl le)⟩

theorem scan_sound (W A Z : Edges Node) (s : scan A W = true) (h : Z <+ W)
    (ev : evenTree (A ++ Z)) : goodEnd (A ++ Z) = true := by
  induction W generalizing A Z with
  | nil =>
    simp at h
    simpa [h] using (show goodEnd A = true from s)
  | cons e W ih =>
    rw [scan] at s
    split at s
    · exact long_sound (by assumption) Z
    · rw [Bool.and_eq_true] at s
      rcases List.sublist_cons_iff.mp h with sub|⟨T,rfl,sub⟩
      · have a := can_sound sub ev e.1
        have b := can_sound sub ev e.2
        exact ih A Z (by simpa only [a,b,Bool.and_self,Bool.not_true,Bool.false_or]
          using s.1) sub ev
      · have ev' : evenTree ((A ++ [e]) ++ T) := by simpa using ev
        have a := can_sound sub ev' e.1
        have b := can_sound sub ev' e.2
        have g : scan (A ++ [e]) W = true := by
          simpa only [a,b,Bool.and_self,Bool.not_true,Bool.false_or]
            using s.2
        simpa using ih (A ++ [e]) T g sub ev'

theorem checked : scan [] wiring = true := by decide +kernel

theorem shape {R : Edges Node} (hr : R <+ wiring) (ev : evenTree R) (hn : R ≠ [])
    (noone : ∀ i, boundary R i ≠ [] → 2 ≤ (boundary R i).length) :
    4 ≤ R.length ∧ ∃ i, boundary R i ≠ [] ∧
      (5 ≤ R.length ∨ (boundary R i).Perm [0,2] ∨ (boundary R i).Perm [1,3] ∨
        ∃ j, j ≠ i ∧ boundary R j ≠ []) := by
  have h : goodEnd R = true := scan_sound wiring [] R checked hr ev
  simp only [goodEnd,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff,
    List.any_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff,beq_iff_eq,
    bne_iff_ne] at h
  rcases h with (empty|⟨i,_,one⟩)|⟨len,i,_,n,alt⟩
  · contradiction
  · have := noone i (by intro z; simp [z] at one)
    omega
  · refine ⟨len,i,n,?_⟩
    rcases alt with (long|row)|⟨j,_,ne,non⟩
    · exact .inl long
    · simp only [sameRow,Bool.or_eq_true,beq_iff_eq] at row
      rcases row with ((a|a)|a)|a
      · rw [a]; exact .inr (.inl (.refl _))
      · rw [a]; exact .inr (.inl (.swap _ _ _))
      · rw [a]; exact .inr (.inr (.inl (.refl _)))
      · rw [a]; exact .inr (.inr (.inl (.swap _ _ _)))
    · exact .inr (.inr (.inr ⟨j,ne,non⟩))

#print axioms shape
end Cubic.Assembly
