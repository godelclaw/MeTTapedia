import Mettapedia.Combinatorics.WitnessRigidity.EnergyMixed

/-!
# Witness size and rank of the mixed terms
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I X Y Z : Type*} [Fintype I] [AddCommGroup Y] [Module F Y] [Fintype Y]
  [AddCommGroup Z] [Module F Z] [Fintype Z] {Q : (I → Site) × Z → Y}

theorem pow_card (Z : Type*) [AddCommGroup Z] [Module F Z] [Fintype Z] :
    Fintype.card Z = 3^finrank F Z := by
  let : Module.Finite F Z := Module.Finite.of_finite
  rw [Fintype.card_congr (finBasis F Z).equivFun.toEquiv,Fintype.card_fun]
  simp [F,ZMod.card]

theorem tradeoff (h : Quadratic Q) (s : ∀ a, (∃ z, Q (a,z) = 0) ↔ allowed a) :
    49^Fintype.card I ≤ 3^(finrank F (LinearMap.range (mixed h)) + finrank F Z) *
      36^Fintype.card I := by
  classical
  let f := (mixed h).rangeRestrict
  have v : Function.Surjective f := by
    rintro ⟨_,z,rfl⟩
    exact ⟨z,rfl⟩
  let := Fintype.ofSurjective f v
  rw [pow_add,← pow_card,← pow_card Z]
  exact grouped (system h) (system_quad h) (lookup Q) f
    (by intro a; rw [← s]; exact exists_congr fun z => (reduce h a z).symm)

theorem projection (h : Quadratic Q) (s : ∀ a, (∃ z, Q (a,z) = 0) ↔ allowed a) :
    7^Fintype.card I ≤ Fintype.card Z * 6^Fintype.card I := by
  let : Module.Finite F Z := Module.Finite.of_finite
  have b := tradeoff h s
  rw [pow_add] at b
  rw [pow_card Z]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega)
  rw [mul_pow,pow_right_comm 7,pow_right_comm 6,sq (3^_)]
  exact b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 3) (LinearMap.finrank_range_le (mixed h)))))

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
