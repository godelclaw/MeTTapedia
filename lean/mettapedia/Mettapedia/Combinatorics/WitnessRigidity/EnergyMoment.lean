import Mettapedia.Combinatorics.WitnessRigidity.EnergyMass

/-!
# An exact formula for the collision moment
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {X Y : Type*} [Fintype X] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y]

def chord (X : Type*) [AddCommGroup X] [Module F X] : X × X ≃ X × X where
  toFun p := (p.2+p.1,p.2-p.1)
  invFun p := (p.2-p.1,-(p.1+p.2))
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> dsimp
    · refine Eq.trans ?_ (show -(p.1+p.1) = p.1 by rw [twice,neg_neg])
      abel
    · refine Eq.trans ?_ (show -(p.2+p.2) = p.2 by rw [twice,neg_neg])
      abel
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> dsimp
    · refine Eq.trans ?_ (show -(p.1+p.1) = p.1 by rw [twice,neg_neg])
      abel
    · refine Eq.trans ?_ (show -(p.2+p.2) = p.2 by rw [twice,neg_neg])
      abel

variable {P : X → Y}

omit [Fintype X] in
theorem difference (h : Quadratic P) (d a : X) :
    P (a+d) - P (a-d) = P d - P (-d) + (-h.lin d) a := by
  rw [sub_eq_add_neg a d]
  have u := h.neg a d
  rw [symmetric a (-d),symmetric a d] at u
  have v := twice (polar P d a)
  change _ = _ + -polar P d a
  rw [← v]
  unfold polar at *
  rw [add_comm a d,add_comm a (-d)]
  linear_combination (norm := abel) -u

def phase (P : X → Y) (w : X → ℤ) (f : Y →ₗ[F] F) (d : X) :=
  ∑ a, w (a+d) * w (a-d) * tr (f (P (a+d) - P (a-d)))

theorem moment [Fintype Y] [DecidableEq Y] [Fintype (Y →ₗ[F] F)]
    (P : X → Y) (w : X → ℤ) :
    (∑ d, ∑ f : Y →ₗ[F] F, phase P w f d) =
      (2 * Fintype.card (Y →ₗ[F] F) : ℤ) * energy P w := by
  rw [collision,← Equiv.sum_comp (chord X),Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro d _
  unfold phase
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum,orthogonal]
  simp only [chord,Equiv.coe_fn_mk,sub_eq_zero]
  by_cases e : P (a+d) = P (a-d) <;> simp only [e,↓reduceIte] <;> ring

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
