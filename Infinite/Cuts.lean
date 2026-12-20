import CutsAction
import RingStrip

namespace CubicCuts
open CubicRing Cubic Equiv
local notation "σ" => CubicRing.shift

variable {m k : ℕ}

private def edge (t : ℕ) (b : Bool) (x : Fin m) : E m := (R t x, L t (σ b x))

private theorem edge_inj (t : ℕ) (b : Bool) :
    Function.Injective (edge (m := m) t b) :=
  fun _ _ h => congrArg (fun e => e.1.2.2) h

private theorem opposite (hm : 2 ≤ m) (t : ℕ) (b : Bool) (x y : Fin m) :
    edge t (!b) x ≠ edge t b y := by
  intro h
  have e : x = y := congrArg (fun a : E m => a.1.2.2) h
  subst y
  have r : σ (!b) x = σ b x := congrArg (fun a : E m => a.2.2.2) h
  cases b
  · exact rotate_ne hm x r
  · exact rotate_ne hm x r.symm

private theorem mem_cycle (t : ℕ) (b : Bool) (x : Fin m) :
    edge t b x ∈ cycle m t := by
  have h : edge t b x ∈ CubicRing.side m t b :=
    List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩
  cases b
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

private theorem cycle_nodup (hm : 2 ≤ m) (t : ℕ) : (cycle m t).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange m).map (edge_inj t false),
    (List.nodup_finRange m).map (edge_inj t true), ?_⟩
  intro a ha c hc
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hc
  exact opposite hm t true x y

/-- The complement of the chosen sublist consists of exactly the marked
    edges, once each. This uses the two sides being distinct. -/
private theorem partition (hm : 2 ≤ m) (t : ℕ) (X : Slots m k) (b : Bool) :
    (chosen t b X ++ labels (fun j => edge t b (X j))).Perm (cycle m t) := by
  let test := fun e : E m => decide (∃ j, e = (R t (X j), L t (σ b (X j))))
  have eq : (labels (fun j => edge t b (X j))).Perm ((cycle m t).filter test) := by
    apply (List.perm_ext_iff_of_nodup
      ((List.nodup_finRange k).map ((edge_inj t b).comp X.injective))
      ((cycle_nodup hm t).filter test)).mpr
    intro e
    constructor
    · intro he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      exact List.mem_filter.mpr ⟨mem_cycle _ _ _, decide_eq_true ⟨i,rfl⟩⟩
    · intro he
      obtain ⟨i,hi⟩ := of_decide_eq_true (List.mem_filter.mp he).2
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,hi.symm⟩
  exact List.perm_append_comm.trans ((eq.append_right _).trans
    (List.filter_append_perm test (cycle m t)))

private theorem label_perm {α : Type} {f g : Fin k → α} (hf : Function.Injective f)
    (hg : Function.Injective g) (h : Set.range f = Set.range g) :
    (labels f).Perm (labels g) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hf)
    ((List.nodup_finRange _).map hg)).mpr
  intro a
  simpa only [List.mem_map, List.mem_finRange, true_and, Set.mem_range] using Set.ext_iff.mp h a

private theorem L_inj (t : ℕ) : Function.Injective (L (m := m) t) :=
  fun _ _ h => congrArg (fun v => v.2.2) h

private theorem side_degree (m t : ℕ) (b : Bool) (v : V m) :
    deg (CubicRing.side m t b) v = (layerVs m t).count v := by
  have hp : (labels (fun i : Fin m => L t (σ b i))).Perm (labels (L t)) := by
    apply label_perm ((L_inj t).comp (σ b).injective) (L_inj t)
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ b i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(σ b).symm i, congrArg (L t) (apply_symm_apply _ _)⟩
  change deg (labels fun i => (R t i,L t (σ b i))) v =
    (labels (L t) ++ labels (R t)).count v
  rw [deg_pairs, hp.count_eq, List.count_append, Nat.add_comm]

/-- Removing each marked edge leaves one degree deficit at each of its ends. -/
theorem degree (hm : 2 ≤ m) (t : ℕ) (X : Slots m k) (b : Bool) (v : V m) :
    deg (chosen t b X) v + (labels fun i => R t (X i)).count v +
      (labels fun i => L t (action m k b X i)).count v = 2 * (layerVs m t).count v := by
  have hp : (labels (fun i => L t (action m k b X i))).Perm
      (labels (fun i => L t (σ b (X i)))) := by
    apply label_perm ((L_inj t).comp (action m k b X).injective)
      ((L_inj t).comp ((σ b).injective.comp X.injective))
    rw [Set.range_comp, Set.range_comp (L t), action_range]
    rfl
  have h := degPerm (partition hm t X b) v
  unfold edge cycle at h
  rw [degApp, deg_pairs, degApp, side_degree, side_degree] at h
  rw [hp.count_eq, Nat.add_assoc, h, Nat.two_mul]

/-- Follow the intact side for one edge, then switch sides at every
    unmarked index until the endpoint of the gap. -/
private theorem along {t : ℕ} {b : Bool} {X : Slots m k} {f : V m → Bool}
    (full : ∀ x, f (R t x) = f (L t (σ b (step m b x))))
    (part : ∀ x, x ∉ Set.range X → f (R t x) = f (L t (σ b x)))
    {x y : Fin m} (h : Gap (step m b) (Set.range X) x y) :
    f (R t x) = f (L t (σ b y)) := by
  induction h with
  | one x => exact full x
  | more h _ ih => exact (full _).trans ((part _ h).symm.trans ih)

/-- Every label reaches its assigned output. Every vertex lies in a component
    containing a marked input. -/
theorem cut (hm : 2 ≤ m) (hk : 1 ≤ k) (t : ℕ) (X : Slots m k) (b : Bool)
    (f : V m → Bool) (hf : ConstOn (chosen t b X) f) :
    (∀ i, f (R t (X i)) = f (L t (action m k b X i))) ∧
    ∀ v ∈ layerVs m t, ∃ i, f v = f (R t (X i)) := by
  have intact (a : Bool) (x : Fin m) (h : ∀ j, edge t a x ≠ edge t b (X j)) :
      f (R t x) = f (L t (σ a x)) := by
    apply hf (edge t a x)
    refine List.mem_filter.mpr ⟨mem_cycle _ _ _, ?_⟩
    have nh : ¬∃ j, edge t a x = (R t (X j), L t (σ b (X j))) := by
      rintro ⟨j,hj⟩
      exact h j hj
    simp only [decide_eq_false nh, Bool.not_false]
  have full (x : Fin m) : f (R t x) = f (L t (σ b (step m b x))) := by
    rw [shift_step]
    exact intact (!b) x (fun j => opposite hm _ _ _ _)
  have part (x : Fin m) (hx : x ∉ Set.range X) : f (R t x) = f (L t (σ b x)) :=
    intact b x fun j e => hx ⟨j,(edge_inj t b e).symm⟩
  constructor
  · exact fun i => along full part (next_gap b X i)
  · let P := fun x => ∃ i, f (R t x) = f (R t (X i))
    have advance (x) (h : P x) : P (step m b x) := by
      by_cases hx : step m b x ∈ Set.range X
      · obtain ⟨j,hj⟩ := hx
        exact ⟨j, by rw [hj]⟩
      obtain ⟨i,hi⟩ := h
      exact ⟨i, (part _ hx).trans ((full x).symm.trans hi)⟩
    let j : Fin k := ⟨0,hk⟩
    have cover (x) : P x := step_all b P advance (X j) x ⟨j,rfl⟩
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      let x := (σ (!b)).symm i
      obtain ⟨l,hl⟩ := cover x
      have eq := full x
      rw [shift_step, show σ (!b) x = i from apply_symm_apply _ _] at eq
      exact ⟨l,eq.symm.trans hl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact cover i

theorem spec (hm : 5 ≤ m) : CutSpec (action m) where
  range := action_range
  noFixed := action_noFixed
  degree := fun _ => degree (by omega)
  cut := cut (by omega)

end CubicCuts
