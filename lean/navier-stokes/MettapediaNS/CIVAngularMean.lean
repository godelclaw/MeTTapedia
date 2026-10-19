import MettapediaNS.CirculationFlux
import MettapediaNS.CIVAnalyticSymmetry

/-!
# The actual angular mean and its coupled convective defect

The existing co-rotating vector mean is retained throughout. Its spatial
derivative is the average of conjugated derivative matrices. Both mixed
convective terms therefore use the same mean and the same fluctuation;
no independent averaging of the interacting factors is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAngularMean

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CirculationFlux
open scoped Topology ContDiff

/-- Rotation about the fixed axis preserves the actual Euclidean norm. -/
theorem norm_rot (θ : ℝ) (x : Space) : ‖rot θ x‖ = ‖x‖ := by
  have hh : ‖rot θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    have hr := normSq_rot θ x
    simp only [rot] at hr ⊢
    simp at hr ⊢
    nlinarith
  nlinarith [norm_nonneg (rot θ x), norm_nonneg x]

theorem continuous_rotCLM : Continuous (fun θ : ℝ => rotCLM θ) := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun θ : ℝ => rot θ v)
  fun_prop

theorem meanVel_continuous {U : Space → Space} (hU : Continuous U) : Continuous (meanVel U) := by
  have hh : Continuous (uncurry (fun x θ => rot (-θ) (U (rot θ x)))) := by
    fun_prop
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hh 0 (2 * Real.pi)).const_smul ((2 * Real.pi)⁻¹ : ℝ)

private theorem orbit_integrable {U : Space → Space} (hU : Continuous U) (x : Space) :
    IntervalIntegrable (fun θ : ℝ => rot (-θ) (U (rot θ x))) volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  fun_prop

theorem meanVel_add {U V : Space → Space} (hU : Continuous U) (hV : Continuous V) (x : Space) :
    meanVel (fun y => U y + V y) x = meanVel U x + meanVel V x := by
  simp only [meanVel, rot_add]
  rw [intervalIntegral.integral_add (orbit_integrable hU x) (orbit_integrable hV x), smul_add]

theorem meanVel_sub {U V : Space → Space} (hU : Continuous U) (hV : Continuous V) (x : Space) :
    meanVel (fun y => U y - V y) x = meanVel U x - meanVel V x := by
  have hr (θ : ℝ) (y z : Space) : rot θ (y - z) = rot θ y - rot θ z := (rotCLM θ).map_sub y z
  simp only [meanVel, hr]
  rw [intervalIntegral.integral_sub (orbit_integrable hU x) (orbit_integrable hV x), smul_sub]

theorem meanVel_idempotent {U : Space → Space} (hU : Continuous U) (x : Space) :
    meanVel (meanVel U) x = meanVel U x :=
  CIVAnalyticSymmetry.meanVel_eq_of_equivariant_at (fun θ => meanVel_rot hU θ x)

/-- The actual fluctuation has zero vector angular mean. -/
theorem meanVel_fluctuation {U : Space → Space} (hU : Continuous U) (x : Space) :
    meanVel (fun y => U y - meanVel U y) x = 0 := by
  rw [meanVel_sub hU (meanVel_continuous hU), meanVel_idempotent hU, sub_self]

/-- Apply the already proved conjugated derivative to an actual vector. -/
theorem fderiv_meanVel_apply {U : Space → Space} (hU : ContDiff ℝ 1 U) (x v : Space) :
    fderiv ℝ (meanVel U) x v = (2 * Real.pi)⁻¹ •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), rot (-θ) (fderiv ℝ U (rot θ x) (rot θ v)) := by
  have hc : Continuous (fun θ : ℝ =>
      (rotCLM (-θ)).comp ((fderiv ℝ U (rot θ x)).comp (rotCLM θ))) := by
    apply continuous_clm_apply.mpr
    intro v
    simp only [ContinuousLinearMap.comp_apply, rotCLM_apply]
    have hDU := hU.continuous_fderiv (by norm_num)
    fun_prop
  rw [(hasFDerivAt_meanVel hU x).fderiv]
  simp only [smul_apply]
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _) v]
  rfl

/-- The spatial derivative of an equivariant field transforms by the
same pair of rotations as its vectors. -/
theorem fderiv_equivariant {V : Space → Space} (hV : Differentiable ℝ V)
    (heq : ∀ θ x, V (rot θ x) = rot θ (V x)) (θ : ℝ) (x v : Space) :
    fderiv ℝ V (rot θ x) (rot θ v) = rot θ (fderiv ℝ V x v) := by
  have hl := ((hV (rot θ x)).hasFDerivAt).comp x (rotCLM θ).hasFDerivAt
  have hr := (rotCLM θ).hasFDerivAt.comp x (hV x).hasFDerivAt
  have hh : (fun y => V (rot θ y)) = (fun y => rot θ (V y)) := funext (heq θ)
  have hD := congrArg (fun g : Space → Space => fderiv ℝ g x) hh
  change fderiv ℝ (V ∘ rot θ) x = fderiv ℝ ((rotCLM θ) ∘ V) x at hD
  rw [hl.fderiv, hr.fderiv] at hD
  exact congrArg (fun L => L v) hD

/-- Advection with its two actual, potentially interacting fields. -/
def convection (U V : Space → Space) (x : Space) : Space := fderiv ℝ V x (U x)

theorem convection_continuous {U V : Space → Space} (hU : Continuous U) (hV : ContDiff ℝ 1 V) :
    Continuous (convection U V) := (hV.continuous_fderiv (by norm_num)).clm_apply hU

/-- Equivariance of the advecting field permits differentiation of the
actual averaged advected field; their choices remain coupled. -/
theorem meanVel_convection_left {V W : Space → Space}
    (hW : ContDiff ℝ 1 W) (heq : ∀ θ x, V (rot θ x) = rot θ (V x)) (x : Space) :
    meanVel (convection V W) x = fderiv ℝ (meanVel W) x (V x) := by
  rw [fderiv_meanVel_apply hW]
  simp only [meanVel, convection, heq]

/-- Equivariance of the advected field permits moving its SAME spatial
derivative outside the vector mean. -/
theorem meanVel_convection_right {V W : Space → Space}
    (hV : ContDiff ℝ 1 V) (hW : Continuous W)
    (heq : ∀ θ x, V (rot θ x) = rot θ (V x)) (x : Space) :
    meanVel (convection W V) x = fderiv ℝ V x (meanVel W x) := by
  have hp (θ : ℝ) : rot (-θ) (fderiv ℝ V (rot θ x) (W (rot θ x))) =
      fderiv ℝ V x (rot (-θ) (W (rot θ x))) := by
    have hh := fderiv_equivariant (hV.differentiable (by norm_num)) heq θ x
      (rot (-θ) (W (rot θ x)))
    rw [rot_rot, add_neg_cancel, rot_zero] at hh
    rw [hh, rot_rot, neg_add_cancel, rot_zero]
  simp only [meanVel, convection, hp]
  rw [ContinuousLinearMap.intervalIntegral_comp_comm _ (orbit_integrable hW x), map_smul]

/-- The complete angular convective defect is the fluctuation--
fluctuation interaction. Both mixed terms are derived to vanish. -/
theorem meanVel_convection_eq {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    meanVel (convection U U) x = convection (meanVel U) (meanVel U) x +
      meanVel (convection (fun y => U y - meanVel U y) (fun y => U y - meanVel U y)) x := by
  let V := meanVel U
  let W := fun y => U y - V y
  have hV : ContDiff ℝ 1 V := contDiff_meanVel hU
  have hW : ContDiff ℝ 1 W := hU.sub hV
  have heq : ∀ θ y, V (rot θ y) = rot θ (V y) := meanVel_rot hU.continuous
  have hPW : meanVel W = fun _ => 0 := funext (meanVel_fluctuation hU.continuous)
  have hPV : meanVel V = V := funext (meanVel_idempotent hU.continuous)
  have hdecomp : convection U U = fun y =>
      ((convection V V y + convection V W y) + convection W V y) + convection W W y := by
    funext y
    have hu : U = fun z => V z + W z := by funext z; simp [W]
    have hd : fderiv ℝ U y = fderiv ℝ V y + fderiv ℝ W y := by
      conv_lhs => rw [hu]
      exact fderiv_fun_add (hV.differentiable (by norm_num) y) (hW.differentiable (by norm_num) y)
    unfold convection
    rw [hd, hu]
    simp only [add_apply, map_add]
    abel
  rw [hdecomp]
  have h1 := meanVel_add ((convection_continuous hV.continuous hV).add
      (convection_continuous hV.continuous hW) |>.add (convection_continuous hW.continuous hV))
      (convection_continuous hW.continuous hW) x
  have h2 := meanVel_add ((convection_continuous hV.continuous hV).add (convection_continuous hV.continuous hW))
      (convection_continuous hW.continuous hV) x
  have h3 := meanVel_add (convection_continuous hV.continuous hV) (convection_continuous hV.continuous hW) x
  simp only [Pi.add_apply] at h1 h2
  change meanVel (convection V V + convection V W + convection W V) x = _ at h2
  change meanVel (convection V V + convection V W) x = _ at h3
  rw [h1, h2, h3,
    meanVel_convection_left hV heq, meanVel_convection_left hW heq,
    meanVel_convection_right hV hW.continuous heq, hPV, hPW]
  simp [convection, V, W]

/-- The actual internally generated force associated with a full
velocity slice, retaining its joint fluctuation interaction. -/
def reynoldsForce (U : Space → Space) (x : Space) : Space :=
  -meanVel (convection (fun y => U y - meanVel U y) (fun y => U y - meanVel U y)) x

/-- The angular mean is contractive for a uniform bound on one actual
rotation orbit. No global spatial bound is required. -/
theorem norm_meanVel_le {U : Space → Space} {M : ℝ} (x : Space)
    (hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), ‖U (rot θ x)‖ ≤ M) : ‖meanVel U x‖ ≤ M := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ : ℝ => rot (-θ) (U (rot θ x))) (C := M) (a := 0) (b := 2 * Real.pi)
    (fun θ hθ => by rw [norm_rot]; exact hM θ (by simpa [uIoc_of_le hpi.le] using hθ))
  rw [meanVel, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpi]
  rw [sub_zero, abs_of_pos hpi] at hh
  have he : (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) = M := by field_simp
  exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hpi.le)).trans_eq he

/-- Orbitwise velocity and operator-norm gradient bounds pay the full
actual Reynolds force, without any derivative of the force itself. -/
theorem norm_reynoldsForce_le {U : Space → Space} {A B : ℝ} (x : Space)
    (hA : 0 ≤ A)
    (hw : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), ‖U (rot θ x) - meanVel U (rot θ x)‖ ≤ A)
    (hDw : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ‖fderiv ℝ (fun y => U y - meanVel U y) (rot θ x)‖ ≤ B) :
    ‖reynoldsForce U x‖ ≤ A * B := by
  rw [reynoldsForce, norm_neg]
  apply norm_meanVel_le x
  intro θ hθ
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  exact ((mul_le_mul_of_nonneg_left (hw θ hθ) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hDw θ hθ) hA)).trans_eq (mul_comm B A)

/-- The exact weighted C1 sum on the orbit pays the actual Reynolds
force. It controls an amplitude, not derivatives of that force. -/
theorem norm_reynoldsForce_le_of_weighted {U : Space → Space} {s ε : ℝ}
    (hs : 0 < s) (hε : 0 ≤ ε) (x : Space)
    (hE : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      Real.sqrt s * ‖U (rot θ x) - meanVel U (rot θ x)‖ +
        s * ‖fderiv ℝ (fun y => U y - meanVel U y) (rot θ x)‖ ≤ ε) :
    ‖reynoldsForce U x‖ ≤ ε ^ 2 / (s * Real.sqrt s) := by
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hw (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) (2 * Real.pi)) :
      ‖U (rot θ x) - meanVel U (rot θ x)‖ ≤ ε / Real.sqrt s := by
    rw [le_div_iff₀ hroot]
    nlinarith [hE θ hθ, mul_nonneg hs.le
      (norm_nonneg (fderiv ℝ (fun y => U y - meanVel U y) (rot θ x)))]
  have hD (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) (2 * Real.pi)) :
      ‖fderiv ℝ (fun y => U y - meanVel U y) (rot θ x)‖ ≤ ε / s := by
    rw [le_div_iff₀ hs]
    nlinarith [hE θ hθ, mul_nonneg hroot.le (norm_nonneg (U (rot θ x) - meanVel U (rot θ x)))]
  exact (norm_reynoldsForce_le x (div_nonneg hε hroot.le) hw hD).trans_eq (by ring)

/-- At an actual parabolically sampled time, the cubic force amplitude
has precisely the scale cancellation required by the prelimit consumers. -/
theorem scaled_reynoldsForce_le_of_weighted {U : Space → Space} {ℓ s ε : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hε : 0 ≤ ε) (x : Space)
    (hE : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      Real.sqrt (ℓ ^ 2 * s) * ‖U (rot θ x) - meanVel U (rot θ x)‖ +
        (ℓ ^ 2 * s) * ‖fderiv ℝ (fun y => U y - meanVel U y) (rot θ x)‖ ≤ ε) :
    ℓ ^ 3 * ‖reynoldsForce U x‖ ≤ ε ^ 2 / (s * Real.sqrt s) := by
  have hpos : 0 < ℓ ^ 2 * s := mul_pos (sq_pos_of_pos hℓ) hs
  have hh := mul_le_mul_of_nonneg_left (norm_reynoldsForce_le_of_weighted hpos hε x hE)
    (pow_nonneg hℓ.le 3)
  have hr : Real.sqrt (ℓ ^ 2 * s) = ℓ * Real.sqrt s := by
    rw [Real.sqrt_mul (sq_nonneg ℓ), Real.sqrt_sq_eq_abs, abs_of_pos hℓ]
  have he : ℓ ^ 3 * (ε ^ 2 / ((ℓ ^ 2 * s) * Real.sqrt (ℓ ^ 2 * s))) =
      ε ^ 2 / (s * Real.sqrt s) := by
    rw [hr]
    field_simp
  exact hh.trans_eq he

end Mettapedia.FluidDynamics.NavierStokes.CIVAngularMean
