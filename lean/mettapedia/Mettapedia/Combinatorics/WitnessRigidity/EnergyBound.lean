import Mettapedia.Combinatorics.WitnessRigidity.EnergyEnvelope

/-!
# The sum of local amplitude bounds controls the global energy
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [AddCommGroup X]
  [Module F X] [AddCommGroup Y] [Module F Y] [Fintype Y] [DecidableEq Y]
  {P : (I → X) → Y} {w B : X → ℤ}

omit [AddCommGroup X] [Module F X] in
theorem weight_sum (w : X → ℤ) :
    (∑ a : I → X, weight w a) = (∑ x, w x)^(Fintype.card I) := by
  simpa [weight] using (Fintype.prod_sum (κ := fun _ : I => X) fun _ x => w x).symm

omit [Fintype Y] [DecidableEq Y] [AddCommGroup X] [Module F X] in
theorem upper_total [Fintype (Y →ₗ[F] F)] (B : X → ℤ) :
    (∑ d : I → X, ∑ _ : Y →ₗ[F] F, weight B d * 2) =
      (2 * Fintype.card (Y →ₗ[F] F) : ℤ) * (∑ x, B x)^(Fintype.card I) := by
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul,weight_sum]
  ring

theorem bound (h : Quadratic P) (e : Envelope w B) :
    energy P (weight w) ≤ (∑ x, B x)^(Fintype.card I) := by
  let := dual Y
  have p := Fintype.card_pos (α := Y →ₗ[F] F)
  refine le_of_mul_le_mul_left ?_ (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) p :
    0 < 2 * (Fintype.card (Y →ₗ[F] F) : ℤ))
  rw [← moment,← upper_total]
  exact sum_le_sum fun d _ => sum_le_sum fun f _ => majorize h e f d

theorem attain (h : Quadratic P) (e : Envelope w B)
    (eq : energy P (weight w) = (∑ x, B x)^(Fintype.card I))
    (d : I → X) (f : Y →ₗ[F] F) :
    phase P (weight w) f d = weight B d * 2 := by
  let := dual Y
  have g : (∑ d, ∑ f : Y →ₗ[F] F, phase P (weight w) f d) =
      ∑ d : I → X, ∑ _ : Y →ₗ[F] F, weight B d * 2 := by rw [moment,eq,upper_total]
  have r := (sum_eq_sum_iff_of_le (fun d _ =>
    sum_le_sum fun f _ => majorize h e f d)).mp g d (mem_univ d)
  exact (sum_eq_sum_iff_of_le (fun f _ => majorize h e f d)).mp r f (mem_univ f)

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
