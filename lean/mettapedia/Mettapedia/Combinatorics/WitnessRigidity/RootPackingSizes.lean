import Mettapedia.Combinatorics.WitnessRigidity.RootPackingFrontier

/-!
# The allocation theorem with arbitrary lower and upper sizes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ}
variable [Fintype X] [Fintype I]

omit [Fintype I] [Fintype X] in
theorem System.start (G : System I X) :
    Pack G (fun _ => 1) (fun i => {G.root i}) := by
  refine ⟨G.seed,?_,fun _ => card_singleton _⟩
  intro i j x hi hj
  exact G.inj ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj))

omit [Fintype X] in
theorem increased (t : I → ℕ) (i : I) :
    ∑ j, Increases t i j = (∑ j, t j) + 1 := by
  unfold Increases
  rw [sum_update_of_mem (mem_univ i),← add_sum_erase univ t (mem_univ i),
    ← sdiff_singleton_eq_erase]
  omega

/-- Starting with achievable counts, one can increase the individual
sizes up to any caps until all caps are met or the ground set is exhausted.
The identity of a root is preserved. Its nonroot companions may change. -/
theorem Expands.allocate {u : I → ℕ} (he : Expands G) (p : Pack G t P) (hu : t ≤ u) :
    ∃ Q s, Pack G s Q ∧ t ≤ s ∧ s ≤ u ∧
      (s = u ∨ ∑ i, s i = Fintype.card X) := by
  let sz := fun Q : Parts I X => fun i => (Q i).card
  let L := univ.filter (fun Q => Pack G (sz Q) Q ∧ t ≤ sz Q ∧ sz Q ≤ u)
  have heq : sz P = t := funext p.size
  obtain ⟨Q,hq,hm⟩ := L.exists_max_image tally
    ⟨P,mem_filter.mpr ⟨mem_univ _,by rw [heq]; exact ⟨p,le_rfl,hu⟩⟩⟩
  obtain ⟨q,h₀,h₁⟩ := (mem_filter.mp hq).2
  refine ⟨Q,sz Q,q,h₀,h₁,?_⟩
  by_cases h : sz Q = u
  · exact .inl h
  right
  have hc : ∑ i, sz Q i ≤ Fintype.card X := q.card ▸ card_le_univ _
  by_contra hn
  obtain ⟨i,hi⟩ : ∃ i, sz Q i < u i := by
    by_contra! h₂
    exact h (le_antisymm h₁ h₂)
  obtain ⟨V,v⟩ := he.grow q (lt_of_le_of_ne hc hn) i
  have hv : sz V = Increases (sz Q) i := funext v.size
  have hh : V ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hv]
    refine ⟨v,fun j => ?_,fun j => ?_⟩
    · by_cases hj : j = i
      · subst j
        simpa [Increases] using (h₀ i).trans (Nat.le_succ _)
      · simpa [Increases,hj] using h₀ j
    · by_cases hj : j = i
      · subst j
        simpa [Increases] using hi
      · simpa [Increases,hj] using h₁ j
  have hm' : ∑ i, sz V i ≤ ∑ i, sz Q i := hm _ hh
  rw [hv,increased] at hm'
  omega

theorem Expands.exact_sizes (he : Expands G) (hp : ∀ i, 0 < t i)
    (ht : ∑ i, t i ≤ Fintype.card X) : ∃ P, Pack G t P := by
  obtain ⟨Q,s,q,_,hs,h⟩ := he.allocate G.start (show (fun _ => 1) ≤ t from hp)
  have heq : s = t := by
    rcases h with ht'|hs'
    · exact ht'
    funext j
    by_contra hn
    have hh := sum_lt_sum (s := univ) (f := s) (g := t)
      (fun i _ => hs i) ⟨j,mem_univ _,lt_of_le_of_ne (hs j) hn⟩
    omega
  exact ⟨Q,heq ▸ q⟩

theorem Expands.cover (he : Expands G) (hp : ∀ i, 0 < t i)
    (ht : Fintype.card X ≤ ∑ i, t i) :
    ∃ P s, Pack G s P ∧ s ≤ t ∧ univ.biUnion P = univ := by
  obtain ⟨Q,s,q,_,hs,h⟩ := he.allocate G.start (show (fun _ => 1) ≤ t from hp)
  refine ⟨Q,s,q,hs,eq_of_subset_of_card_le (subset_univ _) ?_⟩
  rw [q.card,card_univ]
  rcases h with h|h
  · rwa [h]
  · exact h.ge

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
