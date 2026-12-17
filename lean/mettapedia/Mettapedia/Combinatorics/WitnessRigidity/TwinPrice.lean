import Mettapedia.Combinatorics.WitnessRigidity.TwinMinimal

/-!
# The exponential collision requirement for every sparse row
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

open Palette
variable {I Y Z : Type*} [Fintype I] [AddCommGroup Y] [Module F Y]
  [Fintype Z] [AddCommGroup Z] [Module F Z] {Q : Vec I × Vec I × Z → Y}

theorem price (q : Quadratic Q) (s : Exact Q)
    (n : 2 * finrank F Z ≤ Fintype.card I) {x b : Vec I} (v : Valid x b)
    (small : 2 * Clash.supportSize x < Fintype.card I) :
    2 * 3^finrank F Z ≤ (Directions Q x b).ncard ∧
    ((Directions Q x b).ncard ≤ 2 * 3^finrank F Z →
      ∃ d : Vec I, d ≠ 0 ∧ ∀ t : Vec I × Z, t ∈ Directions Q x b ↔ t.1 = d ∨ t.1 = -d) := by
  classical
  let D := (Directions Q x b).toFinset
  have barrier : Barrier D := by
    refine ⟨?_,?_,?_⟩
    · exact fun _ v => (Set.mem_toFinset.mp v).1
    · exact fun _ v => Set.mem_toFinset.mpr (reverse (Set.mem_toFinset.mp v))
    · simpa only [D,Set.coe_toFinset] using blocks q s n v small
  rw [← Energy.pow_card Z,Set.ncard_eq_toFinset_card']
  let := Fintype.ofInjective (fun f : Vec I →ₗ[F] Z => (f : Vec I → Z)) DFunLike.coe_injective
  refine ⟨barrier.bound,fun h => ?_⟩
  obtain ⟨d,k,g⟩ := barrier.minimal h
  exact ⟨d,k,fun t => (Set.mem_toFinset (s := Directions Q x b) (a := t)).symm.trans (g t)⟩

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
