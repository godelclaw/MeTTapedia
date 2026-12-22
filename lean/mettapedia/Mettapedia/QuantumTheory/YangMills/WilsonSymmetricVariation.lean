import Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution

/-!
# Opposite variations of the Wilson density

Link multipliers and their inverses give opposite relative scores.
Pairing the two ordered plaquette comparisons controls the action
without any assumption of stationarity, small angles, distinct links
in a plaquette or regularity of the exterior.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_one quaternion_mul norm_quaternion
  norm_quaternion_sub_one_sq)
open SU2WilsonBlockIntegration (potential)
open WilsonBianchi (potential_inverse)
open SU2WilsonAveragedDissipation (plaquetteLeftDerivative)
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open WilsonActionTaylor (relativeScore plaquette_action_comparison)
open StrongCouplingCrossing (holonomy)

theorem chord_increment (x u : SU2) :
    ‖quaternion (x*u) - quaternion u‖^2 = 2 * potential x := by
  rw [quaternion_mul,← sub_one_mul, norm_mul,norm_quaternion,mul_one,norm_quaternion_sub_one_sq]

theorem opposite_score (x u : SU2) :
    relativeScore (x⁻¹*u) u = -relativeScore (x*u) u := by
  simp only [relativeScore,mul_inv_cancel_right,quaternion_inv_star]
  ext <;> simp

theorem opposite_face (X U : Fin 4 → SU2) :
    potential (holonomy (X*U)) + potential (holonomy (X⁻¹*U)) ≤
      2 * potential (holonomy U) + 8 * ∑ i, potential (X i) := by
  have hp := plaquette_action_comparison (X*U) U
  have hm := plaquette_action_comparison (X⁻¹*U) U
  simp only [Pi.mul_apply,Pi.inv_apply,opposite_score,chord_increment,potential_inverse,
    ← mul_sum,plaquetteLeftDerivative,inner_neg_left] at hp hm
  linarith only [hp,hm]

variable {B : Type} [AddCommGroup B]

def faceLinks (e : Axis → B) (x : B) (i j : Axis) : Fin 4 → B × Axis :=
  ![(x,i),(x+e i,j),(x+e j,i),(x,j)]

theorem opposite_square (e : Axis → B) (X U : Field B SU2) (x : B) (i j : Axis) :
    potential (face e (X*U) x (i,false) (j,false)) +
    potential (face e (X⁻¹*U) x (i,false) (j,false)) ≤
      2 * potential (face e U x (i,false) (j,false)) +
      8 * (potential (X (x,i)) + potential (X (x+e i,j)) +
           potential (X (x+e j,i)) + potential (X (x,j))) := by
  have h := opposite_face (X ∘ faceLinks e x i j) (U ∘ faceLinks e x i j)
  rw [Fin.sum_univ_four] at h
  exact h

variable [Fintype B]

def linkCost (X : Field B SU2) (i : Axis) := ∑ x, potential (X (x,i))

theorem opposite_plane (e : Axis → B) (X U : Field B SU2) (i j : Axis) :
    planeCost e (X*U) (i,false) (j,false) + planeCost e (X⁻¹*U) (i,false) (j,false)
      ≤ 2 * planeCost e U (i,false) (j,false) + 16 * (linkCost X i + linkCost X j) := by
  have h := sum_le_sum (s := univ) (fun x _ => opposite_square e X U x i j)
  have he (a b) : ∑ x, potential (X (x+e a,b)) = linkCost X b :=
    Equiv.sum_comp (Equiv.addRight (e a)) (fun y => potential (X (y,b)))
  simp only [sum_add_distrib,←mul_sum,he] at h
  unfold planeCost linkCost at *
  linarith only [h]

theorem opposite_action (e : Axis → B) (X U : Field B SU2) :
    action e (X*U) + action e (X⁻¹*U) ≤
      2 * action e U + 48 * ∑ l, potential (X l) := by
  let f (i j : Axis) := if i = j then 0 else linkCost X i + linkCost X j
  have hp (i j : Axis) :
      planeCost e (X*U) (i,false) (j,false) + planeCost e (X⁻¹*U) (i,false) (j,false)
        ≤ 2 * planeCost e U (i,false) (j,false) + 16 * f i j := by
    by_cases h : i = j
    · subst j
      simp [plane_zero, f]
    simpa [f,h] using opposite_plane e X U i j
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hp i j))
  simp only [sum_add_distrib,←mul_sum,← two_action] at h
  have hf : ∑ i, ∑ j, f i j = 6 * ∑ i, linkCost X i := by
    simp +decide [Axis,Fin.sum_univ_four,f]
    ring
  rw [hf] at h
  have he : ∑ l, potential (X l) = ∑ i, linkCost X i := by
    rw [Fintype.sum_prod_type,sum_comm]
    rfl
  rw [he]
  linarith only [h]

private theorem paired {x y z : ℝ} (h : 2*z ≤ x+y) :
    2 * Real.exp z ≤ Real.exp x + Real.exp y := by
  have he (u) : Real.exp z * (u-z+1) ≤ Real.exp u := by
    have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-z)) (Real.exp_pos z).le
    rwa [← Real.exp_add, add_sub_cancel] at hu
  linarith only [he x, he y, mul_le_mul_of_nonneg_left h (Real.exp_pos z).le]

theorem opposite_wilson (e : Axis → B) {β : ℝ} (hβ : 0 ≤ β) (X U : Field B SU2) :
    2 * (wilson e β U * Real.exp (-(24*β) * ∑ l, potential (X l))) ≤
      wilson e β (X*U) + wilson e β (X⁻¹*U) := by
  simp only [wilson,ContinuousMap.coe_mk, ← Real.exp_add]
  apply paired
  linarith only [mul_le_mul_of_nonneg_left (opposite_action e X U) hβ]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock
