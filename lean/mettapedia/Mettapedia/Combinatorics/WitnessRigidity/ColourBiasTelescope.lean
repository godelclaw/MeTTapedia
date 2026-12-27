import Mettapedia.Combinatorics.WitnessRigidity.ColourBiasCompare

/-!
# Additive control of a change to any subset of input coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourBias
open Finset DynamicCover Profile
open scoped Classical

variable {V Ω : Type*}

theorem telescope (F : (V → Ω) → ℝ) (s : Finset V) (w : V → ℝ)
    (pos : ∀ x, 0 ≤ F x) (cost : ∀ i ∈ s, 0 ≤ w i)
    (step : ∀ i ∈ s, ∀ x y, (∀ j, j ≠ i → x j = y j) → Near (w i) (F x) (F y))
    {x y : V → Ω} (same : ∀ i ∉ s, x i = y i) :
    Near (∑ i ∈ s, w i) (F x) (F y) := by
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    have eq : x = y := funext (fun i => same i (notMem_empty _))
    rw [eq,sum_empty]
    exact Near.refl _
  | @insert i t out ih =>
    let z := Function.update x i (y i)
    have h := step i (mem_insert_self _ _) x z (by
      intro j ne
      simp [z,ne])
    have cost' : ∀ j ∈ t, 0 ≤ w j := fun j hj => cost j (mem_insert_of_mem hj)
    have k : Near (∑ j ∈ t, w j) (F z) (F y) := by
      refine ih cost' (fun j hj => step j (mem_insert_of_mem hj)) ?_
      intro j hj
      by_cases eq : j = i
      · simp [eq,z]
      simp [z,eq,same j (by simp [eq,hj])]
    rw [sum_insert out]
    exact h.chain k (pos _) (pos _) (cost i (mem_insert_self _ _))
      (sum_nonneg cost')

theorem telescope_all (S : Finset V) (F : (V → Ω) → ℝ) (w : V → ℝ)
    (pos : ∀ x, 0 ≤ F x) (cost : ∀ i ∈ S, 0 ≤ w i)
    (step : ∀ i ∈ S, ∀ x y, (∀ j, j ≠ i → x j = y j) → Near (w i) (F x) (F y))
    (locality : ∀ x y, (∀ i ∈ S, x i = y i) → F x = F y) (x y : V → Ω) :
    Near (∑ i ∈ S, w i) (F x) (F y) := by
  let z := fun i => if i ∈ S then y i else x i
  rw [← locality z y (fun i hi => by simp [z,hi])]
  exact telescope F S w pos cost step (fun i hi => by simp [z,hi])

end Mettapedia.Combinatorics.WitnessRigidity.ColourBias
