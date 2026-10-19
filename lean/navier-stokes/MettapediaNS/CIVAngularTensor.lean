import MettapediaNS.CIVAngularIntegral

/-!
# Weighted derivative contraction for the same angular projection

The derivative is a tensor with two rotating indices. Its Frobenius
pairing uses the physical coordinate basis. Angular orthogonality is
proved for that conjugated tensor before taking spatial integrals.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAngularTensor

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CirculationFlux CIVAngularMean
open CIVAngularStretching CIVAngularIntegral
open scoped Topology ContDiff InnerProductSpace

/-- The physical Frobenius pairing, rather than the operator norm. -/
def frobeniusPair (A B : Space →L[ℝ] Space) : ℝ :=
  ∑ i : Fin 3, ⟪A (e i), B (e i)⟫_ℝ

/-- The actual squared spatial derivative summed in the physical basis. -/
def derivativeSq (U : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, ‖fderiv ℝ U x (e i)‖ ^ 2

theorem frobeniusPair_self (A : Space →L[ℝ] Space) :
    frobeniusPair A A = ∑ i : Fin 3, ‖A (e i)‖ ^ 2 := by
  simp only [frobeniusPair, real_inner_self_eq_norm_sq]

theorem sum_inner_rot_basis (A B : Space →L[ℝ] Space) (θ : ℝ) :
    (∑ i : Fin 3, ⟪A (rot θ (e i)), B (rot θ (e i))⟫_ℝ) = frobeniusPair A B := by
  rw [frobeniusPair, Fin.sum_univ_three, Fin.sum_univ_three, rot_e0, rot_e1, rot_e2]
  simp only [map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (⟪A (e 0), B (e 0)⟫_ℝ + ⟪A (e 1), B (e 1)⟫_ℝ) *
    Real.sin_sq_add_cos_sq θ

/-- Fixing the first tensor gives a continuous linear scalar observation. -/
def pairCLM (A : Space →L[ℝ] Space) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := frobeniusPair A
      map_add' := by
        intro B C
        simp [frobeniusPair, inner_add_right, Finset.sum_add_distrib]
      map_smul' := by
        intro c B
        simp [frobeniusPair, inner_smul_right, Finset.mul_sum] }

@[simp] theorem pairCLM_apply (A B : Space →L[ℝ] Space) :
    pairCLM A B = frobeniusPair A B := rfl

theorem continuous_derivativeSq {U : Space → Space} (hU : ContDiff ℝ 1 U) :
    Continuous (derivativeSq U) := by
  apply continuous_finsetSum
  intro i _
  exact (((hU.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2)

/-- Pairing an equivariant derivative against a real derivative is
observed by the SAME tensor average of the latter. -/
theorem scalarMean_frobeniusPair {V Z : Space → Space}
    (hV : ContDiff ℝ 1 V) (hZ : ContDiff ℝ 1 Z)
    (hVr : ∀ θ y, V (rot θ y) = rot θ (V y)) (x : Space) :
    scalarMean (fun y => frobeniusPair (fderiv ℝ V y) (fderiv ℝ Z y)) x =
      frobeniusPair (fderiv ℝ V x) (fderiv ℝ (meanVel Z) x) := by
  let L := fun θ : ℝ =>
    (rotCLM (-θ)).comp ((fderiv ℝ Z (rot θ x)).comp (rotCLM θ))
  have hDZ := hZ.continuous_fderiv (by norm_num)
  have hLc : Continuous L := by
    apply continuous_clm_apply.mpr
    intro a
    simp only [L, ContinuousLinearMap.comp_apply, rotCLM_apply]
    fun_prop
  have horbit (θ : ℝ) : frobeniusPair (fderiv ℝ V (rot θ x)) (fderiv ℝ Z (rot θ x)) =
      pairCLM (fderiv ℝ V x) (L θ) := by
    rw [← sum_inner_rot_basis (fderiv ℝ V (rot θ x)) (fderiv ℝ Z (rot θ x)) θ]
    simp only [pairCLM_apply, frobeniusPair, L, ContinuousLinearMap.comp_apply, rotCLM_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_equivariant (hV.differentiable (by norm_num)) hVr θ x]
    have hh := inner_rot θ (fderiv ℝ V x (e i))
      (rot (-θ) (fderiv ℝ Z (rot θ x) (rot θ (e i))))
    rw [rot_rot, add_neg_cancel, rot_zero] at hh
    exact hh
  rw [scalarMean, circleInt]
  simp only [horbit]
  rw [ContinuousLinearMap.intervalIntegral_comp_comm _ (hLc.intervalIntegrable _ _)]
  change ((2 * Real.pi)⁻¹ : ℝ) • pairCLM (fderiv ℝ V x)
    (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ) = _
  rw [← map_smul, pairCLM_apply, (hasFDerivAt_meanVel hZ x).fderiv]

/-- Orthogonality holds for the full derivative tensor of the actual
mean and fluctuation, with both indices retained. -/
theorem scalarMean_derivativeSq_split {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    scalarMean (derivativeSq U) x = derivativeSq (meanVel U) x +
      scalarMean (derivativeSq (fun y => U y - meanVel U y)) x := by
  let v := meanVel U
  let w := fun y => U y - v y
  have hv : ContDiff ℝ 1 v := contDiff_meanVel hU
  have hw : ContDiff ℝ 1 w := hU.sub hv
  have hr : ∀ θ y, v (rot θ y) = rot θ (v y) := meanVel_rot hU.continuous
  have h0 : meanVel w = fun _ => 0 := funext (meanVel_fluctuation hU.continuous)
  have h1 : meanVel v = v := funext (meanVel_idempotent hU.continuous)
  have hcross : scalarMean (fun y => frobeniusPair (fderiv ℝ v y) (fderiv ℝ w y)) x = 0 := by
    rw [scalarMean_frobeniusPair hv hw hr, h0]
    simp [frobeniusPair]
  have hmean : scalarMean (derivativeSq v) x = derivativeSq v x := by
    change scalarMean (fun y => ∑ i : Fin 3, ‖fderiv ℝ v y (e i)‖ ^ 2) x =
      ∑ i : Fin 3, ‖fderiv ℝ v x (e i)‖ ^ 2
    have hh := scalarMean_frobeniusPair hv hv hr x
    rw [h1] at hh
    simpa only [frobeniusPair_self] using hh
  have hpair : Continuous (fun y => frobeniusPair (fderiv ℝ v y) (fderiv ℝ w y)) := by
    apply continuous_finsetSum
    intro i _
    exact ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).inner
      ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hvn := continuous_derivativeSq hv
  have hwn := continuous_derivativeSq hw
  have hD (y : Space) : fderiv ℝ U y = fderiv ℝ v y + fderiv ℝ w y := by
    have hh := fderiv_fun_sub (hU.differentiable (by norm_num) y)
      (hv.differentiable (by norm_num) y)
    change fderiv ℝ w y = fderiv ℝ U y - fderiv ℝ v y at hh
    rw [hh]
    abel
  have hexp : derivativeSq U = fun y =>
      (derivativeSq v y + 2 * frobeniusPair (fderiv ℝ v y) (fderiv ℝ w y)) + derivativeSq w y := by
    funext y
    simp only [derivativeSq, hD, add_apply, norm_add_sq_real, Finset.sum_add_distrib,
      frobeniusPair, Finset.mul_sum]
  have ha := scalarMean_add (hvn.add (hpair.const_mul 2)) hwn x
  have hb := scalarMean_add hvn (hpair.const_mul 2) x
  simp only [Pi.add_def, Pi.add_apply] at ha hb
  rw [hexp, ha, hb, scalarMean_const_mul, hcross, hmean]
  simp only [mul_zero, add_zero]
  rfl

/-- Both derivative tensors contract the same complete angular stock. -/
theorem scalarMean_derivativeSq_contractions {U : Space → Space}
    (hU : ContDiff ℝ 1 U) (x : Space) :
    derivativeSq (meanVel U) x ≤ scalarMean (derivativeSq U) x ∧
      scalarMean (derivativeSq (fun y => U y - meanVel U y)) x ≤
        scalarMean (derivativeSq U) x := by
  have hh := scalarMean_derivativeSq_split hU x
  have hv : 0 ≤ derivativeSq (meanVel U) x :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hw : 0 ≤ scalarMean (derivativeSq (fun y => U y - meanVel U y)) x :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg_of_forall
      Real.two_pi_pos.le (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  constructor <;> linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVAngularTensor
