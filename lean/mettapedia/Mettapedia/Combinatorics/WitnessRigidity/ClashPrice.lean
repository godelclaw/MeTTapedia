import Mettapedia.Combinatorics.WitnessRigidity.ClashOpposite

/-!
# A sharp obstruction for two lists with additive midpoint
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {f : X → Y} {L : X →ₗ[F] Y} {U V : Z → Y}

theorem price [Fintype X] [Fintype Z] (q : Quadratic f) (zero : f 0 = 0)
    (inj : Function.Injective (fun y => f y - f (-y)))
    (u : ∀ t, ∃ z, f t + L t = U z) (v : ∀ t, ∃ z, f t - L t = V z)
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X)
    (z₀ : Z) (t₀ : X) (J : Z → Y)
    (avg : ∀ z, U z + V z - (U z₀ + V z₀) = -(J z - J z₀))
    {M : Type*} [Fintype M] (out : M → Y)
    (sound : ∀ z t, f t - f t₀ = J z - J z₀ → ∃ j, out j = J z) :
    Fintype.card Z ≤ Fintype.card M := by
  let h := split_of_injective q zero inj L
  have neg (t) : ∃ z, minus f L t = -V z := by
    obtain ⟨z,hz⟩ := v (-t)
    rw [map_neg,sub_neg_eq_add] at hz
    exact ⟨z,by rw [minus,← hz]; abel⟩
  apply h.bound (U := U) (V := fun z => -V z) u neg n z₀ t₀
    (fun j => U z₀ + V z₀ - (out j - J z₀))
  intro z t e
  rw [middle_value,middle_value,sub_neg_eq_add,sub_neg_eq_add,sub_neg_eq_add,avg] at e
  have r : f t - f t₀ = J z - J z₀ := by linear_combination (norm := abel) -e
  obtain ⟨j,g⟩ := sound z t r
  exact ⟨j,by rw [g,sub_neg_eq_add]; linear_combination (norm := abel) -(avg z)⟩

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
