import MettapediaNS.CIVAngularCurl

/-!
# Joint angular cancellation in the actual stretching term

The mean strain and mean vorticity use the same rotations. The two terms
linear in the fluctuation cancel after angular integration, while the
quadratic fluctuation term is retained. These are identities of actual
spatial fields, prior to any estimate of their localized integrals.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAngularStretching

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CirculationFlux CIVAngularMean CIVAngularCurl
open scoped Topology ContDiff InnerProductSpace

/-- The scalar observation uses the same angular measure as `meanVel`. -/
def scalarMean (f : Space → ℝ) (x : Space) : ℝ :=
  (2 * Real.pi)⁻¹ * circleInt f x

theorem continuous_scalarMean {f : Space → ℝ} (hf : Continuous f) :
    Continuous (scalarMean f) := by
  have hh : Continuous (uncurry (fun x θ => f (rot θ x))) := by fun_prop
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hh 0 (2 * Real.pi)).const_mul ((2 * Real.pi)⁻¹ : ℝ)

theorem inner_rot (θ : ℝ) (a b : Space) :
    ⟪rot θ a, rot θ b⟫_ℝ = ⟪a, b⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp [rot]
  linear_combination (a 0 * b 0 + a 1 * b 1) * Real.sin_sq_add_cos_sq θ

private theorem orbit_integrable {f : Space → ℝ} (hf : Continuous f) (x : Space) :
    IntervalIntegrable (fun θ : ℝ => f (rot θ x)) volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  fun_prop

theorem scalarMean_add {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : Space) : scalarMean (fun y => f y + g y) x = scalarMean f x + scalarMean g x := by
  simp only [scalarMean, circleInt]
  rw [intervalIntegral.integral_add (orbit_integrable hf x) (orbit_integrable hg x), mul_add]

private theorem scalarMean_of_invariant {f : Space → ℝ} {x : Space}
    (hf : ∀ θ, f (rot θ x) = f x) : scalarMean f x = f x := by
  simp only [scalarMean, circleInt, hf, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem scalarMean_const_mul (c : ℝ) (f : Space → ℝ) (x : Space) :
    scalarMean (fun y => c * f y) x = c * scalarMean f x := by
  simp only [scalarMean, circleInt, intervalIntegral.integral_const_mul]
  ring

private theorem scalarMean_nonneg {f : Space → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Space) :
    0 ≤ scalarMean f x :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg_of_forall
    Real.two_pi_pos.le (fun θ => hf (rot θ x)))

/-- An equivariant factor can be paired with the actual vector mean. -/
theorem scalarMean_inner_left {E Z : Space → Space} (hZ : Continuous Z)
    (hE : ∀ θ x, E (rot θ x) = rot θ (E x)) (x : Space) :
    scalarMean (fun y => ⟪E y, Z y⟫_ℝ) x = ⟪E x, meanVel Z x⟫_ℝ := by
  have hrot : Continuous (fun θ : ℝ => rot θ x) :=
    continuous_rotCLM.clm_apply continuous_const
  have horbit : Continuous (fun θ : ℝ => rot (-θ) (Z (rot θ x))) :=
    (continuous_rotCLM.comp continuous_neg).clm_apply (hZ.comp hrot)
  have hi := horbit.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have he (θ : ℝ) : ⟪E (rot θ x), Z (rot θ x)⟫_ℝ =
      ⟪E x, rot (-θ) (Z (rot θ x))⟫_ℝ := by
    rw [hE]
    have hh := inner_rot θ (E x) (rot (-θ) (Z (rot θ x)))
    rw [rot_rot, add_neg_cancel, rot_zero] at hh
    exact hh
  simp only [scalarMean, circleInt, he, meanVel, inner_smul_right]
  congr 1
  simpa only [coe_innerSL_apply] using
    (ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (E x)) hi)

/-- The two linear cross terms use one strain and one vorticity mean. -/
theorem scalarMean_quadratic_split {V E Z : Space → Space}
    (hV : ContDiff ℝ 1 V) (hE : Continuous E) (hZ : Continuous Z)
    (hVr : ∀ θ x, V (rot θ x) = rot θ (V x))
    (hEr : ∀ θ x, E (rot θ x) = rot θ (E x))
    (hZ0 : ∀ x, meanVel Z x = 0) (x : Space) :
    scalarMean (fun y => ⟪E y + Z y, fderiv ℝ V y (E y + Z y)⟫_ℝ) x =
      ⟪E x, fderiv ℝ V x (E x)⟫_ℝ +
        scalarMean (fun y => ⟪Z y, fderiv ℝ V y (Z y)⟫_ℝ) x := by
  have hD := hV.continuous_fderiv (by norm_num)
  have he : Continuous (fun y => fderiv ℝ V y (E y)) := hD.clm_apply hE
  have hz : Continuous (fun y => fderiv ℝ V y (Z y)) := hD.clm_apply hZ
  have her : ∀ θ y, fderiv ℝ V (rot θ y) (E (rot θ y)) =
      rot θ (fderiv ℝ V y (E y)) := by
    intro θ y
    rw [hEr]
    exact fderiv_equivariant (hV.differentiable (by norm_num)) hVr θ y (E y)
  have h0 : scalarMean (fun y => ⟪E y, fderiv ℝ V y (Z y)⟫_ℝ) x = 0 := by
    rw [scalarMean_inner_left hz hEr,
      show (fun y => fderiv ℝ V y (Z y)) = convection Z V from rfl,
      meanVel_convection_right hV hZ hVr, hZ0, map_zero, inner_zero_right]
  have h1 : scalarMean (fun y => ⟪Z y, fderiv ℝ V y (E y)⟫_ℝ) x = 0 := by
    have hh : (fun y => ⟪Z y, fderiv ℝ V y (E y)⟫_ℝ) =
        (fun y => ⟪fderiv ℝ V y (E y), Z y⟫_ℝ) :=
      funext fun y => real_inner_comm _ _
    rw [hh]
    rw [scalarMean_inner_left hZ her, hZ0, inner_zero_right]
  have h2 : scalarMean (fun y => ⟪E y, fderiv ℝ V y (E y)⟫_ℝ) x =
      ⟪E x, fderiv ℝ V x (E x)⟫_ℝ := by
    apply scalarMean_of_invariant
    intro θ
    rw [her, hEr, inner_rot]
  simp only [map_add, inner_add_left, inner_add_right]
  have hs := scalarMean_add ((hE.inner he).add (hZ.inner he))
    ((hE.inner hz).add (hZ.inner hz)) x
  have hs0 := scalarMean_add (hE.inner he) (hZ.inner he) x
  have hs1 := scalarMean_add (hE.inner hz) (hZ.inner hz) x
  simp only [Pi.add_def, Pi.add_apply] at hs hs0 hs1
  rw [hs, hs0, hs1, h0, h1, h2]
  ring

/-- Exact decomposition for the full velocity and its OWN angular mean.
Both the quadratic vorticity defect and the full fluctuation strain remain. -/
theorem actual_stretching_split {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    let v := meanVel U
    let w := fun y => U y - v y
    let Ω := curlField U
    let e := curlField v
    let ζ := curlField w
    scalarMean (fun y => ⟪Ω y, fderiv ℝ U y (Ω y)⟫_ℝ) x =
      ⟪e x, fderiv ℝ v x (e x)⟫_ℝ +
        scalarMean (fun y => ⟪ζ y, fderiv ℝ v y (ζ y)⟫_ℝ) x +
        scalarMean (fun y => ⟪Ω y, fderiv ℝ w y (Ω y)⟫_ℝ) x := by
  dsimp only
  let v := meanVel U
  let w := fun y => U y - v y
  let Ω := curlField U
  let e := curlField v
  let ζ := curlField w
  change scalarMean (fun y => ⟪Ω y, fderiv ℝ U y (Ω y)⟫_ℝ) x =
    ⟪e x, fderiv ℝ v x (e x)⟫_ℝ +
      scalarMean (fun y => ⟪ζ y, fderiv ℝ v y (ζ y)⟫_ℝ) x +
      scalarMean (fun y => ⟪Ω y, fderiv ℝ w y (Ω y)⟫_ℝ) x
  have hv : ContDiff ℝ 1 v := contDiff_meanVel hU
  have hw : ContDiff ℝ 1 w := hU.sub hv
  have hΩ : Continuous Ω := continuous_curlField hU
  have he : Continuous e := continuous_curlField hv
  have hζ : Continuous ζ := continuous_curlField hw
  have hsum (y : Space) : Ω y = e y + ζ y := by
    have hh := curlField_sub (hU.differentiable (by norm_num) y)
      (hv.differentiable (by norm_num) y)
    change ζ y = Ω y - e y at hh
    rw [hh]
    abel
  have hD (y : Space) : fderiv ℝ U y = fderiv ℝ v y + fderiv ℝ w y := by
    have hh := fderiv_fun_sub (hU.differentiable (by norm_num) y)
      (hv.differentiable (by norm_num) y)
    change fderiv ℝ w y = fderiv ℝ U y - fderiv ℝ v y at hh
    rw [hh]
    abel
  have hsplit : (fun y => ⟪Ω y, fderiv ℝ U y (Ω y)⟫_ℝ) =
      (fun y => ⟪Ω y, fderiv ℝ v y (Ω y)⟫_ℝ + ⟪Ω y, fderiv ℝ w y (Ω y)⟫_ℝ) := by
    funext y
    rw [hD, add_apply, inner_add_right]
  have hi := scalarMean_add (hΩ.inner ((hv.continuous_fderiv (by norm_num)).clm_apply hΩ))
    (hΩ.inner ((hw.continuous_fderiv (by norm_num)).clm_apply hΩ)) x
  rw [hsplit, hi]
  congr 1
  have h0 : ∀ y, meanVel ζ y = 0 := meanVel_curlField_fluctuation hU
  have hr : ∀ θ y, v (rot θ y) = rot θ (v y) := meanVel_rot hU.continuous
  have her : ∀ θ y, e (rot θ y) = rot θ (e y) := curlField_meanVel_rot hU
  have hh := scalarMean_quadratic_split hv he hζ hr her h0 x
  simpa only [← hsum] using hh

/-- Exact orbitwise orthogonality, before any weighted spatial integral. -/
theorem scalarMean_norm_sq_split {U : Space → Space} (hU : Continuous U) (x : Space) :
    scalarMean (fun y => ‖U y‖ ^ 2) x = ‖meanVel U x‖ ^ 2 +
      scalarMean (fun y => ‖U y - meanVel U y‖ ^ 2) x := by
  let v := meanVel U
  let w := fun y => U y - v y
  have hv : Continuous v := meanVel_continuous hU
  have hw : Continuous w := hU.sub hv
  have hz : scalarMean (fun y => ⟪v y, w y⟫_ℝ) x = 0 := by
    rw [scalarMean_inner_left hw (meanVel_rot hU), meanVel_fluctuation hU, inner_zero_right]
  have hvn : scalarMean (fun y => ‖v y‖ ^ 2) x = ‖v x‖ ^ 2 := by
    apply scalarMean_of_invariant
    intro θ
    rw [show v (rot θ x) = rot θ (v x) from meanVel_rot hU θ x, norm_rot]
  have he : (fun y => ‖U y‖ ^ 2) =
      (fun y => (‖v y‖ ^ 2 + 2 * ⟪v y, w y⟫_ℝ) + ‖w y‖ ^ 2) := by
    funext y
    have hh : U y = v y + w y := by dsimp [w]; abel
    rw [hh, norm_add_sq_real]
  have hi := scalarMean_add ((hv.norm.pow 2).add ((hv.inner hw).const_mul 2))
    (hw.norm.pow 2) x
  have hj := scalarMean_add (hv.norm.pow 2) ((hv.inner hw).const_mul 2) x
  simp only [Pi.add_def, Pi.add_apply, Pi.pow_def] at hi hj
  rw [he, hi, hj, scalarMean_const_mul, hz, hvn]
  dsimp [v, w]
  ring

/-- Both orthogonal parts contract the same orbitwise enstrophy. -/
theorem scalarMean_norm_sq_contractions {U : Space → Space} (hU : Continuous U) (x : Space) :
    ‖meanVel U x‖ ^ 2 ≤ scalarMean (fun y => ‖U y‖ ^ 2) x ∧
      scalarMean (fun y => ‖U y - meanVel U y‖ ^ 2) x ≤
        scalarMean (fun y => ‖U y‖ ^ 2) x := by
  have hh := scalarMean_norm_sq_split hU x
  have hn := scalarMean_nonneg (fun y => sq_nonneg ‖U y - meanVel U y‖) x
  constructor <;> nlinarith [sq_nonneg ‖meanVel U x‖]

/-- An invariant cutoff does not alter the angular cancellation. -/
theorem scalarMean_mul_invariant (χ f : Space → ℝ)
    (hχ : ∀ θ y, χ (rot θ y) = χ y) (x : Space) :
    scalarMean (fun y => χ y * f y) x = χ x * scalarMean f x := by
  unfold scalarMean circleInt
  simp only [hχ, intervalIntegral.integral_const_mul]
  ring

/-- The localized cubic identity holds for EVERY invariant cutoff;
no cutoff-dependent coefficient is introduced by angular cancellation. -/
theorem actual_weighted_stretching_split {U : Space → Space} (hU : ContDiff ℝ 1 U)
    (χ : Space → ℝ) (hχ : ∀ θ y, χ (rot θ y) = χ y) (x : Space) :
    let v := meanVel U
    let w := fun y => U y - v y
    let Ω := curlField U
    let e := curlField v
    let ζ := curlField w
    scalarMean (fun y => χ y ^ 2 * ⟪Ω y, fderiv ℝ U y (Ω y)⟫_ℝ) x =
      χ x ^ 2 * ⟪e x, fderiv ℝ v x (e x)⟫_ℝ +
        scalarMean (fun y => χ y ^ 2 * ⟪ζ y, fderiv ℝ v y (ζ y)⟫_ℝ) x +
        scalarMean (fun y => χ y ^ 2 * ⟪Ω y, fderiv ℝ w y (Ω y)⟫_ℝ) x := by
  dsimp only
  have hr : ∀ θ y, χ (rot θ y) ^ 2 = χ y ^ 2 := fun θ y => congrArg (· ^ 2) (hχ θ y)
  rw [scalarMean_mul_invariant (fun y => χ y ^ 2) _ hr,
    scalarMean_mul_invariant (fun y => χ y ^ 2) _ hr,
    scalarMean_mul_invariant (fun y => χ y ^ 2) _ hr,
    actual_stretching_split hU]
  ring

end Mettapedia.FluidDynamics.NavierStokes.CIVAngularStretching
