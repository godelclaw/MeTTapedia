import Mettapedia.Combinatorics.WitnessRigidity.EnergyTensor

/-!
# Orthogonality and the sum of squared fiber weights
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def mass (P : X → Y) (w : X → ℤ) (y : Y) := ∑ x, if P x = y then w x else 0

def energy (P : X → Y) (w : X → ℤ) := ∑ y, mass P w y ^ 2

theorem transfer (P : X → Y) (w : X → ℤ) (f : Y → ℤ) :
    (∑ y, mass P w y * f y) = ∑ x, w x * f (P x) := by
  simp only [mass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem collision (P : X → Y) (w : X → ℤ) :
    energy P w = ∑ p : X × X, if P p.1 = P p.2 then w p.1 * w p.2 else 0 := by
  unfold energy
  simp only [sq]
  rw [transfer,Fintype.sum_prod_type]
  simp [mass,mul_sum,eq_comm]

variable [AddCommGroup Y] [Module F Y]

noncomputable abbrev dual (Y : Type*) [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Module F Y] : Fintype (Y →ₗ[F] F) :=
  Fintype.ofInjective (fun f : Y →ₗ[F] F => (f : Y → F)) (by
    intro f g e; ext y; exact congrFun e y)

omit [Fintype Y] in
theorem orthogonal [Fintype (Y →ₗ[F] F)] (v : Y) :
    (∑ f : Y →ₗ[F] F, tr (f v)) =
      if v = 0 then 2 * (Fintype.card (Y →ₗ[F] F) : ℤ) else 0 := by
  by_cases z : v = 0
  · simp [z,tr,mul_comm]
  simp only [z,↓reduceIte]
  obtain ⟨g,nz⟩ := Projective.exists_dual_ne_zero F z
  have shift (h : Y →ₗ[F] F) :
      ∑ f : Y →ₗ[F] F, tr (f v + h v) = ∑ f : Y →ₗ[F] F, tr (f v) :=
    Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
  have e := congrArg₂ (· + ·) (shift g) (shift (-g))
  simp only [LinearMap.neg_apply,← sum_add_distrib,← sub_eq_add_neg,tr_add,← sum_mul] at e
  rw [show tr (g v) = -1 by simp [tr,nz]] at e
  rw [sum_add_distrib] at e
  omega

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
