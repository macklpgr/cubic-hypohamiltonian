import Safe

/-! Lift a matching on the unused positions to a full permutation. -/
namespace CubicSafe
open Cubic Equiv

variable {V : Type} [DecidableEq V] {m g : ℕ}

/-- Start with a permutation q and keep its values on the prescribed indices f.
Match the remaining indices s to the unused values of q. -/
theorem complete_prescribed (E : Edges V) (L R : Fin m ↪ V)
    (q : Perm (Fin m)) (f s : List (Fin m))
    (hpart : (List.finRange m).Perm (f ++ s)) (hm : 2 * (3 * 2^g) < s.length)
    (hdeg : ∀ x, deg E x ≤ 3) (hl : ∀ i, deg E (L i) ≤ 2)
    (hr : ∀ i, deg E (R i) ≤ 2) (hd : ∀ i j, L i ≠ R j) :
    ∃ (p : Perm (Fin m)) (M : Edges V), (∀ i ∈ f, p i = q i) ∧
      (matching L R p).Perm (pairs L R q f ++ M) ∧ Safe g (E ++ pairs L R q f) M := by
  classical
  obtain ⟨hf,hs,hdis⟩ := List.nodup_append.mp (hpart.nodup (List.nodup_finRange m))
  let u : Fin s.length ↪ Fin m := ⟨s.get,List.nodup_iff_injective_get.mp hs⟩
  let l := u.trans L
  let r := (u.trans q.toEmbedding).trans R
  have hfree (i : Fin s.length) : u i ∉ f := fun hi => hdis (u i) hi (u i) (s.get_mem i) rfl
  have clean (x : V) (hL : ∀ i ∈ f, L i ≠ x) (hR : ∀ i ∈ f, R (q i) ≠ x) :
      deg (E ++ pairs L R q f) x = deg E x := by
    have hn : x ∉ f.map L := by
      intro h
      obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact hL i hi he
    have hn' : x ∉ f.map (R ∘ q) := by
      intro h
      obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact hR i hi he
    have hz : deg (pairs L R q f) x = 0 := by
      refine (deg_pairs f L (R ∘ q) x).trans ?_
      rw [List.count_eq_zero.mpr hn, List.count_eq_zero.mpr hn']
    simp only [deg, List.flatMap_append, List.count_append] at hz ⊢
    rw [hz, Nat.add_zero]
  have hleft (i) : deg (E ++ pairs L R q f) (l i) ≤ 2 := by
    change deg _ (L (u i)) ≤ 2
    rw [clean (L (u i)) (fun j hj he => hfree i (L.injective he ▸ hj))
      (fun j _ he => hd _ _ he.symm)]
    exact hl _
  have hright (i) : deg (E ++ pairs L R q f) (r i) ≤ 2 := by
    change deg _ (R (q (u i))) ≤ 2
    rw [clean (R (q (u i))) (fun j _ => hd _ _) (fun j hj he => hfree i (q.injective (R.injective he) ▸ hj))]
    exact hr _
  have hsub := subcubic_pairs L R q hf hdeg hl hr hd
  obtain ⟨_,⟨b,hb⟩,_,good⟩ := exists_safe_of_lt _ l r hm hsub hleft hright (fun _ _ => hd _ _)
  let e := Equiv.ofInjective u u.injective
  let p := q * b.extendDomain e
  have fixed (i) (hi : i ∈ f) : p i = q i := by
    have h : i ∉ Set.range u := by
      rintro ⟨j,rfl⟩
      exact hfree j hi
    exact congrArg q (b.extendDomain_apply_not_subtype e h)
  have free (i) : p (u i) = q (u (b i)) := congrArg q (b.extendDomain_apply_image e i)
  refine ⟨p,matching l r b,fixed,?_,good b hb⟩
  have hfix : pairs L R p f = pairs L R q f :=
    List.map_congr_left fun i hi => by simp only [fixed i hi]
  have hrest : pairs L R p s = matching l r b := by
    have he : (List.finRange s.length).map u = s := (List.ofFn_eq_map.symm.trans (List.ofFn_get s))
    unfold pairs
    conv_lhs => arg 2; rw [← he]
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    change (L (u i), R (p (u i))) = (L (u i), R (q (u (b i))))
    rw [free]
  have hp : (matching L R p).Perm (pairs L R p f ++ pairs L R p s) := by
    unfold matching pairs
    rw [← List.map_append]
    exact hpart.map _
  rwa [hfix,hrest] at hp

end CubicSafe
