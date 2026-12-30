import Mettapedia.ProbabilityTheory.SharedBernoulli
import Mettapedia.QuantumTheory.YangMills.SU2AngularProjection

/-!
# Shared decisions for normalized SU(2) observations

Projecting a Haar row and resolving a shared Bernoulli decision can be
used together. The corrected row is positive both before and after the
angular projection. A positive cubature exact on products in the angular
space then retains all joint moments in that space even when the link
means depend on overlapping sets of decisions.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Quaternion Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2SharedObservation
open SU2AngularProjection SU2WilsonBlockPilot SU2WilsonAveragedKernel
open Mettapedia.ProbabilityTheory.SharedBernoulli

variable {I : Type*} [Fintype I] {s D : ℝ} {M : (I → Bool) → ℍ}

def row (s t : ℝ) (M : (I → Bool) → ℍ) (y : I → Bool) (v : SU2) : ℝ :=
  correct t (fun z => rho s (M z) v) y

theorem row_frame (s t : ℝ) (a b : SU2) (M : (I → Bool) → ℍ) (y : I → Bool) (v : SU2) :
    row s t (fun z => frame a b (M z)) y (a*v*b⁻¹) = row s t M y v := by
  simp only [row, rho_frame]

theorem row_integral (s : ℝ) {t : ℝ} (ht : t < 1/2) (M : (I → Bool) → ℍ)
    (y : I → Bool) : (∫ v, row s t M y v) = 1 := by
  apply integral_correct ht (fun z => rho s (M z)) _ (fun z => integral_rho s (M z))
  intro z
  have hc : Continuous (rho s (M z)) := by unfold rho; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem row_bound (hs : 0 ≤ s) (hD : 1 ≤ D) (hk : (Fintype.card I : ℝ) ≤ D)
    (hM : ∀ z, ‖M z‖ ≤ 1) (y : I → Bool) (v : SU2) :
    0 < row s (noise s D) M y v ∧
      |row s (noise s D) M y v - rho s (M y) v| ≤ rho s (M y) v / 16 :=
  density_bound hs hD hk (g := fun z => rho s (M z) v) (fun z => rho_bounds hs (hM z) v) y

variable {m : ℕ} (K : Kernel m)

private theorem projected_bounds (hs : 0 ≤ s) (hm : 64 * (1+s) ≤ m)
    {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2) :
    Real.exp (-2*(s+1)) ≤ K.project s q v ∧ K.project s q v ≤ Real.exp (2*(s+1)) := by
  have he : Real.exp (-(m:ℝ)) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (m:ℝ)]
  obtain ⟨hl,hu⟩ := abs_le.mp ((K.relative_error hs hm hq v).trans he)
  have hlo := (le_div_iff₀ (rho_pos s q v)).mp
    (by linarith : 1/2 ≤ K.project s q v / rho s q v)
  have hhi := (div_le_iff₀ (rho_pos s q v)).mp
    (by linarith : K.project s q v / rho s q v ≤ 2)
  obtain ⟨ha,hb⟩ := rho_bounds hs hq v
  rw [show -2*(s+1) = -2*s - 2 by ring, show 2*(s+1) = 2*s+2 by ring,
      exp_sub, exp_add, div_le_iff₀ (exp_pos _)]
  have hp := K.project_pos hs hm hq v
  constructor <;> nlinarith [add_one_le_exp 2, exp_pos (2*s)]

def angularRow (s t : ℝ) (M : (I → Bool) → ℍ) (y : I → Bool) (v : SU2) : ℝ :=
  correct t (fun z => K.project s (M z) v) y

theorem angular_frame (s t : ℝ) (a b : SU2) (M : (I → Bool) → ℍ)
    (y : I → Bool) (v : SU2) :
    angularRow K s t (fun z => frame a b (M z)) y (a*v*b⁻¹) = angularRow K s t M y v := by
  simp only [angularRow, K.project_frame]

theorem angular_pos (hs : 0 ≤ s) (hm : 64 * (1+s) ≤ m)
    (hD : 1 ≤ D) (hk : (Fintype.card I : ℝ) ≤ D)
    (hM : ∀ z, ‖M z‖ ≤ 1) (y : I → Bool) (v : SU2) :
    0 < angularRow K s (noise (s+1) D) M y v :=
  (density_bound (show 0 ≤ s+1 by linarith) hD hk (g := fun z => K.project s (M z) v)
    (fun z => projected_bounds K hs hm (hM z) v) y).1

variable {R : Type*} [Fintype R] (v : R → SU2) (w : R → ℝ)

theorem angular_total
    (hex : ∀ f ∈ angular m, (∑ i, w i * f (v i)) = ∫ u, f u)
    (s : ℝ) {t : ℝ} (ht : t < 1/2) (M : (I → Bool) → ℍ) (y : I → Bool) :
    ∑ i, w i * angularRow K s t M y (v i) = 1 := by
  have he (z : I → Bool) : ∑ i, w i * K.project s (M z) (v i) = 1 := by
    obtain ⟨h,hh,hp,_⟩ := K.represents s (M z)
    simp_rw [hp]
    rw [hex h hh]
    simpa only [hp] using K.integral_project s (M z)
  simp only [angularRow, correct, mul_sum]
  rw [sum_comm]
  simp_rw [mul_left_comm (w _) (independent _ _ _), ← mul_sum, he, mul_one, independent_sum,
    undo_sum ht]
  simp

/-- Integrating one angular test against a resolved discrete row. -/
theorem finite_test
    (hex : ∀ f ∈ angular m, ∀ h ∈ angular m,
      (∑ i, w i * f (v i) * h (v i)) = ∫ u, f u * h u)
    (s t : ℝ) (M : (I → Bool) → ℍ) (y : I → Bool)
    {f : C(SU2, ℝ)} (hf : f ∈ angular m) :
    ∑ i, w i * f (v i) * angularRow K s t M y (v i) =
      correct t (fun z => ∫ u, f u * rho s (M z) u) y := by
  have he (z : I → Bool) :
      ∑ i, w i * f (v i) * K.project s (M z) (v i) = ∫ u, f u * rho s (M z) u := by
    obtain ⟨h,hh,hp,hr⟩ := K.represents s (M z)
    simp_rw [hp]
    rw [hex f hf h hh, hr f hf]
  simp only [angularRow, correct, mul_sum]
  rw [sum_comm]
  simp_rw [mul_left_comm (w _ * f _) (independent _ _ _), ← mul_sum, he]

/-- Joint reading of any finite incidence pattern. The product of discrete
tests on the left has the original Haar moments on the right. -/
theorem joint_test {E X : Type*} [Fintype E] [Fintype X]
    {J : E → Type*} [∀ e, Fintype (J e)] (site : Sigma J → X)
    (p : X → ℝ) (M : ∀ e, (J e → Bool) → ℍ)
    (hex : ∀ f ∈ angular m, ∀ h ∈ angular m,
      (∑ i, w i * f (v i) * h (v i)) = ∫ u, f u * h u)
    (s : ℝ) {t : ℝ} (ht : t < 1/2)
    (f : E → C(SU2, ℝ)) (hf : ∀ e, f e ∈ angular m) :
    ∑ y : ∀ e, J e → Bool, (∏ x, copies t (p x) (reads site y x)) *
        ∏ e, ∑ i, w i * f e (v i) * angularRow K s t (M e) (y e) (v i) =
      ∑ a : X → Bool, (∏ x, coin (p x) (a x)) *
        ∏ e, ∫ u, f e u * rho s (M e (view site a e)) u := by
  simp_rw [finite_test K v w hex s t _ _ (hf _)]
  exact sum_copies site ht p (fun e z => ∫ u, f e u * rho s (M e z) u)

end Mettapedia.QuantumTheory.YangMills.SU2SharedObservation
