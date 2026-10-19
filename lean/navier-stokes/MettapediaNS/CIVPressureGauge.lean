import MettapediaNS.CIVAngularSmooth
import NavierStokes.AxisymmetricFields
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pressure reconstructed from the same smooth velocity

The negative zero-pressure momentum residual is a smooth vector field.
Its line integral constructs a smooth pressure. On a ball where the
velocity satisfies the actual unforced equation, this pressure equals
the original pressure minus its value at the centre. Only spatial C1
regularity of the original pressure is used. In particular its harmonic
part is retained and its arbitrary time gauge is not differentiated.

The construction imposes no equation outside the agreement region and
does not transfer terminal suitability or pressure integrability by fiat.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPressureGauge

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open CIVAngularEquation CIVAngularSmooth SwirlBudget AveragedSwirl
open scoped Topology ContDiff RealInnerProductSpace

theorem temporalDerivative_smooth {u : VelocityField} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun q : SpaceTime => temporalDerivative u q.1 q.2) := by
  have hD := (contDiff_infty_iff_fderiv.mp hu).2
  have he : (fun q : SpaceTime => temporalDerivative u q.1 q.2) =
      fun q => fderiv ℝ u q (1, 0) :=
    funext fun q => temporalDerivative_eq_joint (hu.differentiable (by simp)) q.1 q.2
  rw [he]
  exact hD.clm_apply contDiff_const

theorem spatialDerivative_apply_smooth {u : VelocityField} (hu : ContDiff ℝ ∞ u) (v : Space) :
    ContDiff ℝ ∞ (fun q : SpaceTime => spatialDerivative u q.1 q.2 v) := by
  have hD := (contDiff_infty_iff_fderiv.mp hu).2
  have he : (fun q : SpaceTime => spatialDerivative u q.1 q.2 v) =
      fun q => fderiv ℝ u q (0, v) :=
    funext fun q => spatialDerivative_eq_joint (hu.differentiable (by simp)) q.1 q.2 v
  rw [he]
  exact hD.clm_apply contDiff_const

theorem spatialLaplacian_smooth {u : VelocityField} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun q : SpaceTime => spatialLaplacian u q.1 q.2) := by
  unfold spatialLaplacian
  apply ContDiff.sum
  intro i _
  exact spatialDerivative_apply_smooth (spatialDerivative_apply_smooth hu (coordinateVector i))
    (coordinateVector i)

/-- The actual acceleration determines the pressure gradient on an
unforced region. Away from that region it is only an auxiliary field. -/
def pressureVector (u : VelocityField) : VelocityField := fun q =>
  -(temporalDerivative u q.1 q.2 + advection u q.1 q.2 - spatialLaplacian u q.1 q.2)

theorem pressureVector_smooth {u : VelocityField} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (pressureVector u) := by
  have ha : ContDiff ℝ ∞ (fun q : SpaceTime => advection u q.1 q.2) := by
    rw [← contDiffOn_univ]
    exact advection_contDiffOn isOpen_univ hu.contDiffOn
  exact ((temporalDerivative_smooth hu).add ha |>.sub (spatialLaplacian_smooth hu)).neg

theorem pressureVector_eq_gradient {u : VelocityField} {p : PressureField} {t : ℝ} {x : Space}
    (heq : navierStokesResidual u p t x = 0) :
    pressureVector u (t, x) = pressureGradient p t x := by
  unfold pressureVector navierStokesResidual at *
  exact neg_eq_iff_add_eq_zero.mpr heq

theorem inner_pressureGradient (p : PressureField) (t : ℝ) (x y : Space) :
    ⟪pressureGradient p t x, y⟫ = fderiv ℝ (fun z => p (t, z)) x y := by
  have hrepr : (∑ i : Fin 3, y i • coordinateVector i) = y := by
    ext j
    simp [coordinateVector, Pi.single_apply]
  calc
    ⟪pressureGradient p t x, y⟫ =
        ∑ i : Fin 3, fderiv ℝ (fun z => p (t, z)) x (coordinateVector i) * y i := by
      simp [pressureGradient, sum_inner, real_inner_smul_left, coordinateVector,
        EuclideanSpace.inner_single_left]
    _ = fderiv ℝ (fun z => p (t, z)) x (∑ i : Fin 3, y i • coordinateVector i) := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [hrepr]

/-- The radial segment integral of a vector field, with time fixed. -/
def segmentPotential (D : VelocityField) : PressureField := fun q =>
  ∫ θ in (0 : ℝ)..1, ⟪D (q.1, θ • q.2), q.2⟫

theorem segmentPotential_smooth {D : VelocityField} (hD : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (segmentPotential D) := by
  change ContDiff ℝ ∞ (fun q : SpaceTime => ∫ θ in (0 : ℝ)..1, ⟪D (q.1, θ • q.2), q.2⟫)
  have hsample : ContDiff ℝ ∞ (fun p : ℝ × SpaceTime => (p.2.1, p.1 • p.2.2)) := by
    fun_prop
  have hi : ContDiff ℝ ∞ (fun p : ℝ × SpaceTime => ⟪D (p.2.1, p.1 • p.2.2), p.2.2⟫) :=
    (hD.comp hsample).inner ℝ contDiff_snd.snd
  rw [← contDiffOn_univ]
  exact CIVCompactIntegral.contDiffOn_parametric_intervalIntegral isOpen_univ zero_le_one ⊤
    hi.contDiffOn

private theorem smul_mem_ball {r : ℝ} {x : Space} (hx : x ∈ ball (0 : Space) r)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : θ • x ∈ ball (0 : Space) r := by
  apply mem_ball_zero_iff.mpr
  calc
    ‖θ • x‖ = |θ| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (by simpa [abs_of_nonneg hθ.1] using hθ.2)
      (norm_nonneg x)
    _ < r := by simpa using mem_ball_zero_iff.mp hx

/-- Reconstruction uses the actual original gradient on the whole
segment. No regularity of the original pressure in time is assumed. -/
theorem segmentPotential_eq_sub {D : VelocityField} {p : PressureField} {t r : ℝ}
    (hD : Continuous D)
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ y ∈ ball (0 : Space) r, D (t, y) = pressureGradient p t y)
    {x : Space} (hx : x ∈ ball (0 : Space) r) :
    segmentPotential D (t, x) = p (t, x) - p (t, 0) := by
  have hd (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun a : ℝ => p (t, a • x)) ⟪D (t, θ • x), x⟫ θ := by
    have hm := smul_mem_ball hx hθ
    have hf := (hp.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt (by norm_num)
    have hh := hf.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_id θ).smul_const x)
    rw [heq _ hm, inner_pressureGradient]
    simpa only [Function.comp_def, id_eq, one_smul] using hh
  have hi : IntervalIntegrable (fun θ : ℝ => ⟪D (t, θ • x), x⟫) volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (hD.comp (continuous_const.prodMk (continuous_id.smul continuous_const))).inner
      continuous_const
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ => hd θ (by simpa [uIcc_of_le zero_le_one] using hθ)) hi
  simpa only [segmentPotential, one_smul, zero_smul] using hh

/-- Pressure is constructed from the velocity, rather than supplied
as an independent smooth profile. -/
def canonicalPressure (u : VelocityField) : PressureField := segmentPotential (pressureVector u)

theorem canonicalPressure_smooth {u : VelocityField} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (canonicalPressure u) :=
  segmentPotential_smooth (pressureVector_smooth hu)

theorem canonicalPressure_eq_sub {u : VelocityField} {p : PressureField} {t r : ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    {x : Space} (hx : x ∈ ball (0 : Space) r) :
    canonicalPressure u (t, x) = p (t, x) - p (t, 0) :=
  segmentPotential_eq_sub (pressureVector_smooth hu).continuous hp
    (fun y hy => pressureVector_eq_gradient (heq y hy)) hx

theorem canonicalPressure_gradient {u : VelocityField} {p : PressureField} {t r : ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    {x : Space} (hx : x ∈ ball (0 : Space) r) :
    pressureGradient (canonicalPressure u) t x = pressureGradient p t x := by
  have hg : (fun y : Space => canonicalPressure u (t, y)) =ᶠ[𝓝 x]
      (fun y : Space => p (t, y) - p (t, 0)) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx)
      (fun y hy => canonicalPressure_eq_sub hu hp heq hy)
  unfold pressureGradient
  rw [hg.fderiv_eq, fderiv_sub_const]

theorem canonicalPressure_momentum {u : VelocityField} {p : PressureField} {t r : ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    {x : Space} (hx : x ∈ ball (0 : Space) r) :
    navierStokesResidual u (canonicalPressure u) t x = 0 := by
  simpa only [navierStokesResidual, canonicalPressure_gradient hu hp heq hx] using heq x hx

/-- The scalar angular mean of a smooth pressure is smooth. The
averaging uses the same spatial rotations as the vector mean. -/
theorem meanPressure_smooth {p : PressureField} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (meanPressure p) := by
  change (ℝ × Space) → ℝ at p
  let V : VelocityField := fun q => p q • coordinateVector 2
  have hV : ContDiff ℝ ∞ V := hp.smul contDiff_const
  let Z := _root_.NavierStokes.AxisymmetricFields.projection (2 : Fin 3)
  have hZ : ContDiff ℝ ∞ (fun q : SpaceTime => Z (meanVelocity V q)) :=
    Z.contDiff.comp (meanVelocity_contDiff hV)
  have he : (fun q : SpaceTime => Z (meanVelocity V q)) = meanPressure p := by
    funext q
    have hr (θ a : ℝ) : rot θ (a • coordinateVector 2) = a • coordinateVector 2 := by
      ext i
      fin_cases i <;> simp [rot, coordinateVector]
    change Z ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
      rot (-θ) (p (q.1, rot θ q.2) • coordinateVector 2)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), p (q.1, rot θ q.2)
    simp_rw [hr]
    rw [intervalIntegral.integral_smul_const]
    simp [Z, coordinateVector, _root_.NavierStokes.AxisymmetricFields.projection]
  rw [← he]
  exact hZ

theorem meanPressure_rot {p : PressureField} (hp : Continuous p) (t θ : ℝ) (x : Space) :
    meanPressure p (t, rot θ x) = meanPressure p (t, x) := by
  change (2 * Real.pi)⁻¹ * circleInt (fun y => p (t, y)) (rot θ x) =
    (2 * Real.pi)⁻¹ * circleInt (fun y => p (t, y)) x
  have hs : Continuous (fun y : Space => p (t, y)) :=
    hp.comp (continuous_const.prodMk continuous_id)
  exact congrArg ((2 * Real.pi)⁻¹ * ·) (circleInt_rot hs θ x)

end Mettapedia.FluidDynamics.NavierStokes.CIVPressureGauge
