import MettapediaNS.CIVAngularMean

/-!
# The equation of the actual angular mean

Time, diffusion and pressure are averaged with the same spatial rotation
as the velocity. The resulting Reynolds force retains the joint
fluctuation interaction. Smooth extensions are explicit in the calculus
lemmas; momentum identities are used only on the sampled rotation orbit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAngularEquation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CirculationFlux CIVAngularMean
open scoped Topology ContDiff

/-- The actual co-rotating angular mean on each physical time slice. -/
def meanVelocity (u : VelocityField) : VelocityField := fun p => meanVel (fun y => u (p.1, y)) p.2

/-- Pressure transforms as a scalar under the same angular average. -/
def meanPressure (p : PressureField) : PressureField := fun q =>
  (2 * Real.pi)⁻¹ * circleInt (fun y => p (q.1, y)) q.2

private theorem orbitIntegral_hasFDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E → ℝ → F} {D : E → ℝ → E →L[ℝ] F}
    (hg : Continuous (uncurry g)) (hD : Continuous (uncurry D))
    (hd : ∀ y θ, HasFDerivAt (fun z => g z θ) (D y θ) y) (x : E) :
    HasFDerivAt (fun y => ∫ θ in (0 : ℝ)..(2 * Real.pi), g y θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), D x θ) x := by
  have hK : IsCompact (Metric.closedBall x 1 ×ˢ uIcc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall x 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  have hgc (y : E) : Continuous (g y) := hg.comp (continuous_const.prodMk continuous_id)
  have hDc : Continuous (D x) := hD.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.closedBall_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hgc y).aestronglyMeasurable)
    ((hgc x).intervalIntegrable _ _) hDc.aestronglyMeasurable
    (Eventually.of_forall fun θ hθ y hy => hC (y, θ) ⟨hy, uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const (Eventually.of_forall fun θ _ y _ => hd y θ)

private def timeEmbedding : ℝ →L[ℝ] SpaceTime :=
  (ContinuousLinearMap.id ℝ ℝ).prod 0

theorem temporalDerivative_eq_joint {u : VelocityField} (hu : Differentiable ℝ u) (t : ℝ) (x : Space) :
    temporalDerivative u t x = fderiv ℝ u (t, x) (1, 0) := by
  change (ℝ × Space) → Space at u
  have ht : HasFDerivAt (fun s : ℝ => (s, x)) timeEmbedding t :=
    (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t)
  have hh := ((hu (t, x)).hasFDerivAt).comp t
    ht
  exact congrArg (fun L => L 1) hh.fderiv

theorem temporalDerivative_continuous {u : VelocityField} (hu : ContDiff ℝ 1 u) (t : ℝ) :
    Continuous (fun x : Space => temporalDerivative u t x) := by
  have he : (fun x : Space => temporalDerivative u t x) =
      fun x => fderiv ℝ u (t, x) (1, 0) := funext (temporalDerivative_eq_joint (hu.differentiable (by norm_num)) t)
  rw [he]
  exact ((hu.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
    continuous_const

/-- Time differentiation of the mean uses the actual time derivative
of the same full velocity; spatial rotations do not change time. -/
theorem temporalDerivative_meanVelocity {u : VelocityField} (hu : ContDiff ℝ 1 u) (t : ℝ) (x : Space) :
    temporalDerivative (meanVelocity u) t x = meanVel (fun y => temporalDerivative u t y) x := by
  change (ℝ × Space) → Space at u
  let g : ℝ → ℝ → Space := fun s θ => rot (-θ) (u (s, rot θ x))
  let D : ℝ → ℝ → ℝ →L[ℝ] Space := fun s θ =>
    (rotCLM (-θ)).comp ((fderiv ℝ u (s, rot θ x)).comp timeEmbedding)
  have hDU := hu.continuous_fderiv (by norm_num)
  have hgc : Continuous (uncurry g) := by dsimp [g]; fun_prop
  have hDc : Continuous (uncurry D) := by
    apply continuous_clm_apply.mpr
    intro v
    simp only [D, uncurry, ContinuousLinearMap.comp_apply, rotCLM_apply, timeEmbedding]
    fun_prop
  have hd (s θ : ℝ) : HasFDerivAt (fun z => g z θ) (D s θ) s := by
    have ht : HasFDerivAt (fun q : ℝ => (q, rot θ x)) timeEmbedding s :=
      (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (rot θ x) s)
    have hh := ((hu.differentiable (by norm_num) (s, rot θ x)).hasFDerivAt).comp s
      ht
    exact (rotCLM (-θ)).hasFDerivAt.comp s hh
  have hm := (orbitIntegral_hasFDerivAt hgc hDc hd t).const_smul ((2 * Real.pi)⁻¹ : ℝ)
  have hi : IntervalIntegrable (D t) volume 0 (2 * Real.pi) :=
    (hDc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have he := congrArg (fun L => L 1) hm.fderiv
  change temporalDerivative (meanVelocity u) t x = _ at he
  rw [he]
  simp only [smul_apply, ContinuousLinearMap.intervalIntegral_apply hi]
  unfold meanVel
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [D, ContinuousLinearMap.comp_apply, rotCLM_apply, timeEmbedding,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    temporalDerivative_eq_joint (hu.differentiable (by norm_num))]

private theorem second_eq {U : Space → Space} (hU : ContDiff ℝ 2 U) (x v w : Space) :
    fderiv ℝ (fun y => fderiv ℝ U y v) x w = fderiv ℝ (fderiv ℝ U) x w v := by
  have hD := ((hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have hh := hD.clm_apply (hasFDerivAt_const v x)
  simpa using congrArg (fun L => L w) hh.fderiv

/-- A second spatial derivative of the actual mean is the rotated
second derivative of the same full field. -/
theorem second_meanVel_apply {U : Space → Space} (hU : ContDiff ℝ 2 U) (x v w : Space) :
    fderiv ℝ (fun y => fderiv ℝ (meanVel U) y v) x w = (2 * Real.pi)⁻¹ •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), rot (-θ)
        (fderiv ℝ (fderiv ℝ U) (rot θ x) (rot θ w) (rot θ v)) := by
  let g : Space → ℝ → Space := fun y θ => rot (-θ) (fderiv ℝ U (rot θ y) (rot θ v))
  let D : Space → ℝ → Space →L[ℝ] Space := fun y θ =>
    (rotCLM (-θ)).comp ((fderiv ℝ (fun z => fderiv ℝ U z (rot θ v)) (rot θ y)).comp (rotCLM θ))
  have hDU := hU.fderiv_right (m := 1) (by norm_num)
  have hDUc := hDU.continuous
  have hD2Uc := hDU.continuous_fderiv (by norm_num)
  have hgc : Continuous (uncurry g) := by dsimp [g]; fun_prop
  have hDc : Continuous (uncurry D) := by
    apply continuous_clm_apply.mpr
    intro z
    simp only [D, uncurry, ContinuousLinearMap.comp_apply, rotCLM_apply, second_eq hU]
    fun_prop
  have hd (y : Space) (θ : ℝ) : HasFDerivAt (fun z => g z θ) (D y θ) y := by
    have hG : ContDiff ℝ 1 (fun z => fderiv ℝ U z (rot θ v)) := hDU.clm_apply contDiff_const
    have h0 := (hG.differentiable (by norm_num) (rot θ y)).hasFDerivAt
    exact (rotCLM (-θ)).hasFDerivAt.comp y (h0.comp y (rotCLM θ).hasFDerivAt)
  have hm := (orbitIntegral_hasFDerivAt hgc hDc hd x).const_smul ((2 * Real.pi)⁻¹ : ℝ)
  have hi : IntervalIntegrable (D x) volume 0 (2 * Real.pi) :=
    (hDc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have he : (fun y => fderiv ℝ (meanVel U) y v) =
      fun y => (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), g y θ :=
    funext (fun y => fderiv_meanVel_apply (hU.of_le (by norm_num)) y v)
  rw [he]
  change fderiv ℝ ((2 * Real.pi)⁻¹ • (fun y => ∫ θ in (0 : ℝ)..(2 * Real.pi), g y θ)) x w = _
  rw [hm.fderiv]
  simp only [smul_apply, ContinuousLinearMap.intervalIntegral_apply hi,
    D, ContinuousLinearMap.comp_apply, rotCLM_apply, second_eq hU]

/-- The trace of a vector-valued bilinear map is invariant under the
same physical rotation; this is the viscosity cancellation. -/
theorem sum_rot_basis_vector (B : Space →L[ℝ] Space →L[ℝ] Space) (θ : ℝ) :
    ∑ i : Fin 3, B (rot θ (e i)) (rot θ (e i)) = ∑ i : Fin 3, B (e i) (e i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, rot_e0, rot_e1, rot_e2]
  simp only [map_add, map_smul, add_apply, smul_apply]
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((B (e 0) (e 0)) j + (B (e 1) (e 1)) j) * Real.sin_sq_add_cos_sq θ

/-- The actual Euclidean viscosity commutes with the vector angular
mean. Its full spatial trace uses both rotated derivative directions. -/
theorem laplacian_meanVel {U : Space → Space} (hU : ContDiff ℝ 2 U) (x : Space) :
    (∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (meanVel U) y (e i)) x (e i)) =
      meanVel (fun y => ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ U z (e i)) y (e i)) x := by
  have hD2Uc := (hU.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hi (i : Fin 3) : IntervalIntegrable (fun θ : ℝ => rot (-θ)
      (fderiv ℝ (fderiv ℝ U) (rot θ x) (rot θ (e i)) (rot θ (e i)))) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [second_meanVel_apply hU]
  rw [← Finset.smul_sum, ← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  unfold meanVel
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change (∑ i : Fin 3, (rotCLM (-θ))
    (fderiv ℝ (fderiv ℝ U) (rot θ x) (rot θ (e i)) (rot θ (e i)))) = (rotCLM (-θ)) _
  rw [← map_sum, sum_rot_basis_vector]
  simp only [second_eq hU]

private theorem meanVel_component {U : Space → Space} (hU : Continuous U) (x : Space) (i : Fin 3) :
    (meanVel U x) i = (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (rot (-θ) (U (rot θ x))) i := by
  have hc : Continuous (fun θ : ℝ => rot (-θ) (U (rot θ x))) := by fun_prop
  change (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (meanVel U x) = _
  rw [meanVel, map_smul,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable _ _)]
  rfl

/-- The gradient transforms dually to the same spatial rotation. -/
theorem rotation_gradient_component (A : Space →L[ℝ] ℝ) (θ : ℝ) (j : Fin 3) :
    (rot (-θ) (∑ i : Fin 3, A (e i) • e i)) j = A (rot θ (e j)) := by
  fin_cases j
  · change (rot (-θ) (∑ i : Fin 3, A (e i) • e i)) 0 = A (rot θ (e 0))
    rw [rot_e0]
    simp [Fin.sum_univ_three, rot, e_apply, Real.cos_neg, Real.sin_neg, map_add, map_smul]
  · change (rot (-θ) (∑ i : Fin 3, A (e i) • e i)) 1 = A (rot θ (e 1))
    rw [rot_e1]
    simp [Fin.sum_univ_three, rot, e_apply, Real.cos_neg, Real.sin_neg, map_add, map_smul]
  · change (rot (-θ) (∑ i : Fin 3, A (e i) • e i)) 2 = A (rot θ (e 2))
    rw [rot_e2]
    simp [Fin.sum_univ_three, rot, e_apply]

private theorem gradient_component (p : PressureField) (t : ℝ) (x : Space) (i : Fin 3) :
    (pressureGradient p t x) i = fderiv ℝ (fun y => p (t, y)) x (e i) := by
  simp [pressureGradient, coordinateVector, Pi.single_apply, e]

theorem pressureGradient_continuous {p : PressureField} (hp : ContDiff ℝ 1 p) (t : ℝ) :
    Continuous (fun x : Space => pressureGradient p t x) := by
  have hP : ContDiff ℝ 1 (fun y : Space => p (t, y)) :=
    hp.comp (contDiff_const.prodMk contDiff_id)
  unfold pressureGradient
  apply continuous_finsetSum
  intro i _
  exact ((hP.continuous_fderiv (by norm_num)).clm_apply continuous_const).smul continuous_const

/-- The physical pressure gradient of the scalar mean equals the
co-rotating vector mean of the actual pressure gradient. -/
theorem pressureGradient_meanPressure {p : PressureField} (hp : ContDiff ℝ 1 p) (t : ℝ) (x : Space) :
    pressureGradient (meanPressure p) t x = meanVel (fun y => pressureGradient p t y) x := by
  change (ℝ × Space) → ℝ at p
  let P : Space → ℝ := fun y => p (t, y)
  have hP : ContDiff ℝ 1 P := hp.comp (contDiff_const.prodMk contDiff_id)
  have hc : Continuous (fun θ : ℝ => (fderiv ℝ P (rot θ x)).comp (rotCLM θ)) := by
    apply continuous_clm_apply.mpr
    intro v
    simp only [ContinuousLinearMap.comp_apply, rotCLM_apply]
    have hDP := hP.continuous_fderiv (by norm_num)
    fun_prop
  have hi : IntervalIntegrable (fun θ : ℝ => (fderiv ℝ P (rot θ x)).comp (rotCLM θ))
      volume 0 (2 * Real.pi) := hc.intervalIntegrable _ _
  have hf (v : Space) : fderiv ℝ (fun y => meanPressure p (t, y)) x v =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ P (rot θ x) (rot θ v) := by
    have hm := (hasFDerivAt_circleInt hP x).const_mul ((2 * Real.pi)⁻¹ : ℝ)
    have he := congrArg (fun L => L v) hm.fderiv
    change fderiv ℝ (fun y => meanPressure p (t, y)) x v = _ at he
    rw [he]
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.intervalIntegral_apply hi,
      ContinuousLinearMap.comp_apply, rotCLM_apply]
  ext i
  rw [gradient_component, hf,
    meanVel_component (pressureGradient_continuous hp t)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact (rotation_gradient_component (fderiv ℝ P (rot θ x)) θ i).symm

theorem spatialLaplacian_continuous {u : VelocityField} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    Continuous (fun x : Space => spatialLaplacian u t x) := by
  have hU : ContDiff ℝ 2 (fun y : Space => u (t, y)) :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hD := hU.fderiv_right (m := 1) (by norm_num)
  unfold spatialLaplacian spatialDerivative
  apply continuous_finsetSum
  intro i _
  have hh : ContDiff ℝ 1 (fun y => fderiv ℝ (fun z => u (t, z)) y (coordinateVector i)) :=
    hD.clm_apply contDiff_const
  exact (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem spatialLaplacian_meanVelocity {u : VelocityField} (hu : ContDiff ℝ 2 u) (t : ℝ) (x : Space) :
    spatialLaplacian (meanVelocity u) t x = meanVel (fun y => spatialLaplacian u t y) x := by
  exact laplacian_meanVel (hu.comp (contDiff_const.prodMk contDiff_id)) x

/-- Averaging the actual residual preserves its linear physical
operators. The coupled nonlinear defect is the computed Reynolds force. -/
theorem mean_residual_eq {u : VelocityField} {p : PressureField}
    (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p) (t : ℝ) (x : Space) :
    meanVel (fun y => navierStokesResidual u p t y) x =
      navierStokesResidual (meanVelocity u) (meanPressure p) t x -
        reynoldsForce (fun y => u (t, y)) x := by
  let T := fun y => temporalDerivative u t y
  let A := fun y => advection u t y
  let L := fun y => spatialLaplacian u t y
  let G := fun y => pressureGradient p t y
  have ht : Continuous T := temporalDerivative_continuous (hu.of_le (by norm_num)) t
  have ha : Continuous A := convection_continuous
    ((hu.comp (contDiff_const.prodMk contDiff_id)).continuous)
    ((hu.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num))
  have hl : Continuous L := spatialLaplacian_continuous hu t
  have hg : Continuous G := pressureGradient_continuous hp t
  have h1 := meanVel_add ((ht.add ha).sub hl) hg x
  have h2 := meanVel_sub (ht.add ha) hl x
  have h3 := meanVel_add ht ha x
  change meanVel (fun y => (T y + A y - L y) + G y) x = _ at h1
  change meanVel (T + A - L) x = _ at h2
  change meanVel (T + A) x = _ at h3
  have hlin : meanVel (fun y => navierStokesResidual u p t y) x =
      meanVel T x + meanVel A x - meanVel L x + meanVel G x := by
    exact h1.trans (by rw [h2, h3])
  rw [hlin]
  change meanVel (fun y => temporalDerivative u t y) x +
      meanVel (convection (fun y => u (t, y)) (fun y => u (t, y))) x -
      meanVel (fun y => spatialLaplacian u t y) x +
      meanVel (fun y => pressureGradient p t y) x = _
  rw [← temporalDerivative_meanVelocity (hu.of_le (by norm_num)),
    ← spatialLaplacian_meanVelocity hu, ← pressureGradient_meanPressure hp]
  have hslice : ContDiff ℝ 1 (fun y : Space => u (t, y)) :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  rw [meanVel_convection_eq hslice x]
  unfold navierStokesResidual reynoldsForce
  dsimp only [advection, spatialDerivative, convection, meanVelocity]
  abel

/-- The angular mean of the original unforced flow solves the actual
forced equation with precisely its own fluctuation--fluctuation force.
Only original momentum on this rotation orbit is used. -/
theorem averaged_equation_of_unforced {u : VelocityField} {p : PressureField}
    (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p) (t : ℝ) (x : Space)
    (heq : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), navierStokesResidual u p t (rot θ x) = 0) :
    navierStokesResidual (meanVelocity u) (meanPressure p) t x =
      reynoldsForce (fun y => u (t, y)) x := by
  have hm : meanVel (fun y => navierStokesResidual u p t y) x = 0 := by
    unfold meanVel
    have hh : (∫ θ in (0 : ℝ)..(2 * Real.pi), rot (-θ) (navierStokesResidual u p t (rot θ x))) = 0 := by
      apply intervalIntegral.integral_zero_ae
      apply Eventually.of_forall
      intro θ hθ
      have hi : θ ∈ Ioc (0 : ℝ) (2 * Real.pi) := by simpa [uIoc_of_le (by positivity : 0 ≤ 2 * Real.pi)] using hθ
      rw [heq θ hi]
      exact (rotCLM (-θ)).map_zero
    rw [hh, smul_zero]
  rw [mean_residual_eq hu hp] at hm
  exact sub_eq_zero.mp hm

/-- The exact weighted C1 defect on the orbit bounds the residual of
the SAME averaged unforced solution, rather than an independent force. -/
theorem norm_mean_residual_le_of_unforced {u : VelocityField} {p : PressureField}
    (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p) (t : ℝ) (ht : t < 0) (ε : ℝ) (hε : 0 ≤ ε)
    (x : Space)
    (heq : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), navierStokesResidual u p t (rot θ x) = 0)
    (hE : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      Real.sqrt (-t) * ‖u (t, rot θ x) - meanVelocity u (t, rot θ x)‖ +
        (-t) * ‖fderiv ℝ (fun y => u (t, y) - meanVelocity u (t, y)) (rot θ x)‖ ≤ ε) :
    ‖navierStokesResidual (meanVelocity u) (meanPressure p) t x‖ ≤
      ε ^ 2 / ((-t) * Real.sqrt (-t)) := by
  rw [averaged_equation_of_unforced hu hp t x heq]
  exact norm_reynoldsForce_le_of_weighted (by linarith) hε x hE

/-- Conjugating the actual derivative matrix preserves its physical
trace. This is a three-dimensional identity, separate from the nonzero
divergence of the later four-dimensional radial lift. -/
theorem sum_rot_conjugate (A : Space →L[ℝ] Space) (θ : ℝ) :
    (∑ i : Fin 3, (rot (-θ) (A (rot θ (e i)))) i) = ∑ i : Fin 3, (A (e i)) i := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, rot_e0, rot_e1, rot_e2]
  simp only [map_add, map_smul]
  simp [rot, Real.cos_neg, Real.sin_neg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((A (e 0)) 0 + (A (e 1)) 1) * Real.sin_sq_add_cos_sq θ

/-- Physical incompressibility passes through the actual vector mean.
The original divergence is averaged as a scalar. -/
theorem spatialDivergence_meanVelocity {u : VelocityField} (t : ℝ)
    (hU : ContDiff ℝ 1 (fun y : Space => u (t, y))) (x : Space) :
    spatialDivergence (meanVelocity u) t x =
      (2 * Real.pi)⁻¹ * circleInt (fun y => spatialDivergence u t y) x := by
  have hDUc := hU.continuous_fderiv (by norm_num)
  have hc (i : Fin 3) : Continuous (fun θ : ℝ => rot (-θ)
      (fderiv ℝ (fun y => u (t, y)) (rot θ x) (rot θ (e i)))) := by
    fun_prop
  have hcomp (i : Fin 3) : (spatialDerivative (meanVelocity u) t x (e i)) i =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (rot (-θ) (fderiv ℝ (fun y => u (t, y)) (rot θ x) (rot θ (e i)))) i := by
    have he := fderiv_meanVel_apply hU x (e i)
    have hh := congrArg (fun v : Space => (EuclideanSpace.proj i : Space →L[ℝ] ℝ) v) he
    rw [map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm _ ((hc i).intervalIntegrable _ _)] at hh
    exact hh
  unfold spatialDivergence
  simp only [hcomp, ← Finset.mul_sum]
  have hi (i : Fin 3) : IntervalIntegrable (fun θ : ℝ =>
      (rot (-θ) (fderiv ℝ (fun y => u (t, y)) (rot θ x) (rot θ (e i)))) i)
      volume 0 (2 * Real.pi) :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp (hc i)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  unfold circleInt
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact sum_rot_conjugate (fderiv ℝ (fun y => u (t, y)) (rot θ x)) θ

theorem mean_incompressible_of_incompressible {u : VelocityField} (t : ℝ)
    (hU : ContDiff ℝ 1 (fun y : Space => u (t, y))) (x : Space)
    (hdiv : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), spatialDivergence u t (rot θ x) = 0) :
    spatialDivergence (meanVelocity u) t x = 0 := by
  rw [spatialDivergence_meanVelocity t hU x]
  have hh : circleInt (fun y => spatialDivergence u t y) x = 0 := by
    unfold circleInt
    apply intervalIntegral.integral_zero_ae
    apply Eventually.of_forall
    intro θ hθ
    exact hdiv θ (by simpa [uIoc_of_le (by positivity : 0 ≤ 2 * Real.pi)] using hθ)
  rw [hh, mul_zero]

theorem meanVelocity_continuous {u : VelocityField} (hu : Continuous u) : Continuous (meanVelocity u) := by
  change (ℝ × Space) → Space at u
  have hc : Continuous (uncurry (fun z : SpaceTime => fun θ : ℝ => rot (-θ) (u (z.1, rot θ z.2)))) := by
    fun_prop
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 (2 * Real.pi)).const_smul ((2 * Real.pi)⁻¹ : ℝ)

theorem spatialDerivative_eq_joint {u : VelocityField} (hu : Differentiable ℝ u)
    (t : ℝ) (x v : Space) : spatialDerivative u t x v = fderiv ℝ u (t, x) (0, v) := by
  have he : HasFDerivAt (fun y : Space => (t, y))
      ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  exact congrArg (fun L => L v) (((hu (t, x)).hasFDerivAt).comp x he).fderiv

theorem spatialDerivative_continuous {u : VelocityField} (hu : ContDiff ℝ 1 u) :
    Continuous (fun z : SpaceTime => spatialDerivative u z.1 z.2) := by
  apply continuous_clm_apply.mpr
  intro v
  simp only [spatialDerivative_eq_joint (hu.differentiable (by norm_num))]
  exact (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem meanSpatialDerivative_continuous {u : VelocityField} (hu : ContDiff ℝ 1 u) :
    Continuous (fun z : SpaceTime => spatialDerivative (meanVelocity u) z.1 z.2) := by
  change (ℝ × Space) → Space at u
  have hDu := spatialDerivative_continuous hu
  have he : (fun z : SpaceTime => spatialDerivative (meanVelocity u) z.1 z.2) =
      fun z => (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (rotCLM (-θ)).comp ((spatialDerivative u z.1 (rot θ z.2)).comp (rotCLM θ)) := by
    funext z
    have hslice : ContDiff ℝ 1 (fun y : Space => u (z.1, y)) :=
      hu.comp (contDiff_const.prodMk contDiff_id)
    exact (hasFDerivAt_meanVel hslice z.2).fderiv
  have hc : Continuous (uncurry (fun z : SpaceTime => fun θ : ℝ =>
      (rotCLM (-θ)).comp ((spatialDerivative u z.1 (rot θ z.2)).comp (rotCLM θ)))) := by
    apply continuous_clm_apply.mpr
    intro v
    simp only [uncurry, ContinuousLinearMap.comp_apply, rotCLM_apply]
    fun_prop
  rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 (2 * Real.pi)).const_smul ((2 * Real.pi)⁻¹ : ℝ)

/-- The precise weighted C1 quantity in the robust criterion. The
spatial derivative uses its operator norm and the same fluctuation. -/
def weightedDefect (u : VelocityField) (z : SpaceTime) : ℝ :=
  Real.sqrt (-z.1) * ‖u z - meanVelocity u z‖ + (-z.1) *
    ‖fderiv ℝ (fun y => u (z.1, y) - meanVelocity u (z.1, y)) z.2‖

theorem weightedDefect_continuous {u : VelocityField} (hu : ContDiff ℝ 1 u) :
    Continuous (weightedDefect u) := by
  have hd : (fun z : SpaceTime => fderiv ℝ (fun y => u (z.1, y) - meanVelocity u (z.1, y)) z.2) =
      fun z => spatialDerivative u z.1 z.2 - spatialDerivative (meanVelocity u) z.1 z.2 := by
    funext z
    have hslice : ContDiff ℝ 1 (fun y : Space => u (z.1, y)) :=
      hu.comp (contDiff_const.prodMk contDiff_id)
    exact fderiv_fun_sub (hslice.differentiable (by norm_num) z.2)
      ((contDiff_meanVel hslice).differentiable (by norm_num) z.2)
  have hgrad : Continuous (fun z : SpaceTime =>
      fderiv ℝ (fun y => u (z.1, y) - meanVelocity u (z.1, y)) z.2) := by
    rw [hd]
    exact (spatialDerivative_continuous hu).sub (meanSpatialDerivative_continuous hu)
  unfold weightedDefect
  exact ((Real.continuous_sqrt.comp continuous_fst.neg).mul
    ((hu.continuous.sub (meanVelocity_continuous hu.continuous)).norm)).add
      (continuous_fst.neg.mul hgrad.norm)

end Mettapedia.FluidDynamics.NavierStokes.CIVAngularEquation
