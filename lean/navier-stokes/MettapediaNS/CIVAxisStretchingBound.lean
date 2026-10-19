import MettapediaNS.CIVMeanStretchingIdentity

/-!
# Universal payment for the axis term in mean stretching

The genuine angular derivative controls horizontal vorticity divided by
radius. The undivided estimate remains valid on the axis. Off the axis,
Young's inequality pays the signed swirl interaction from any positive
allocation of the actual vorticity-gradient energy. No coefficient of
the cutoff or its annular bounds enters this pointwise payment.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAxisStretchingBound

open Set Filter Function MeasureTheory Metric
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularCurl CIVAngularTensor
open CIVWeightedAngularTensor CIVQuadraticReceiverBound
open CIVAngularEquation CIVAngularLocal CIVAngularSmooth
open EulerSmoothLimit
open _root_.NavierStokes.ProblemStatement (VelocityField)
open scoped Topology ContDiff InnerProductSpace

private theorem angular_derivative_at (F : Space → Space) (x : Space)
    (hF : DifferentiableAt ℝ F x)
    (hrot : ∀ θ, F (rot θ x) = rot θ (F x)) :
    fderiv ℝ F x (angular x) = angular (F x) := by
  have hd : HasDerivAt (fun θ => F (rot θ x)) (fderiv ℝ F x (angular x)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hF.hasFDerivAt (hasDerivAt_rot_zero x) (rot_zero x).symm
  have he : (fun θ => F (rot θ x)) = fun θ => rot θ (F x) := funext hrot
  rw [he] at hd
  exact hd.unique (hasDerivAt_rot_zero (F x))

/-- The angular derivative is the original Cartesian derivative,
including its physical basis energy. -/
theorem angular_derivative_bound (F : Space → Space) (x : Space)
    (hF : DifferentiableAt ℝ F x)
    (hrot : ∀ θ, F (rot θ x) = rot θ (F x)) :
    ‖angular (F x)‖ ^ 2 ≤ derivativeSq F x * ‖angular x‖ ^ 2 := by
  have hh := norm_apply_sq_le_frobenius (fderiv ℝ F x) (angular x)
  rw [angular_derivative_at F x hF hrot] at hh
  exact hh

/-- No division or omitted axis value occurs in this physical estimate. -/
theorem horizontal_bound_on_meridian (F : Space → Space) (R Z : ℝ)
    (hF : DifferentiableAt ℝ F !₂[R, 0, Z])
    (hrot : ∀ θ, F (rot θ !₂[R, 0, Z]) = rot θ (F !₂[R, 0, Z])) :
    (F !₂[R, 0, Z] 0) ^ 2 + (F !₂[R, 0, Z] 1) ^ 2 ≤
      R ^ 2 * derivativeSq F !₂[R, 0, Z] := by
  have hh := angular_derivative_bound F !₂[R, 0, Z] hF hrot
  simpa [angular, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_comm, add_comm] using hh

private theorem component_sq_le_norm_sq (v : Space) : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

private theorem square_young {T X Y c p : ℝ} (hT : 0 ≤ T)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) (hp : 0 < p)
    (h : T ^ 2 ≤ 4 * c * X * Y) : T ≤ p * X + c / p * Y := by
  have hR : 0 ≤ p * X + c / p * Y := by positivity
  have he : (p * X) * (c / p * Y) = c * X * Y := by field_simp
  apply (sq_le_sq₀ hT hR).1
  nlinarith [sq_nonneg (p * X - c / p * Y)]

/-- The actual swirl-axis term is paid with an arbitrary diffusion
allocation. The vorticity and its derivative belong to the same field. -/
theorem axis_stretching_young_on_meridian (U : Space → Space) (R Z : ℝ)
    (hR : 0 < R) (hC : DifferentiableAt ℝ (curlField U) !₂[R, 0, Z])
    (hrot : ∀ θ, curlField U (rot θ !₂[R, 0, Z]) = rot θ (curlField U !₂[R, 0, Z]))
    {p : ℝ} (hp : 0 < p) :
    let x : Space := !₂[R, 0, Z]
    let Ω := curlField U x
    |2 * ((U x) 1 / R) * (Ω 0) * (Ω 1)| ≤
      p * derivativeSq (curlField U) x + ((U x) 1) ^ 2 / p * ‖Ω‖ ^ 2 := by
  let x : Space := !₂[R, 0, Z]
  let Ω := curlField U x
  let D := derivativeSq (curlField U) x
  have hD : 0 ≤ D := derivativeSq_nonneg _ _
  have hhor := horizontal_bound_on_meridian (curlField U) R Z hC hrot
  change (Ω 0) ^ 2 + (Ω 1) ^ 2 ≤ R ^ 2 * D at hhor
  have hdiv : (Ω 1 / R) ^ 2 ≤ D := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    nlinarith [sq_nonneg (Ω 0)]
  have hmul := mul_le_mul (component_sq_le_norm_sq Ω) hdiv (sq_nonneg _) (sq_nonneg ‖Ω‖)
  have hh := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 4 * ((U x) 1) ^ 2 by positivity)
  have he : |2 * ((U x) 1 / R) * (Ω 0) * (Ω 1)| ^ 2 =
      4 * ((U x) 1) ^ 2 * ((Ω 0) ^ 2 * (Ω 1 / R) ^ 2) := by
    rw [sq_abs]
    ring
  have hs : |2 * ((U x) 1 / R) * (Ω 0) * (Ω 1)| ^ 2 ≤
      4 * ((U x) 1) ^ 2 * D * ‖Ω‖ ^ 2 := by
    rw [he]
    nlinarith
  exact square_young (abs_nonneg _) hD (sq_nonneg _) (sq_nonneg _) hp hs

private theorem mean_slice_contDiffOn {n : ℕ∞} {u : VelocityField} {a b r t : ℝ}
    (hu : ContDiffOn ℝ n u (CIVLocalCutoff.cylinder a b r)) (ht : t ∈ Ioo a b) :
    ContDiffOn ℝ n (meanVel (fun y => u (t, y))) (ball (0 : Space) r) := by
  change ContDiffOn ℝ n (fun y : Space => meanVelocity u (t, y)) (ball (0 : Space) r)
  have hm := meanVelocity_contDiffOn_cylinder hu
  exact hm.comp (f := fun y : Space => (t, y)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hx => ⟨ht, hx⟩)

private theorem curl_equivariant_on_ball {F : Space → Space} {r : ℝ}
    (hF : ContDiffOn ℝ 1 F (ball (0 : Space) r))
    (heq : ∀ x ∈ ball (0 : Space) r, ∀ θ, F (rot θ x) = rot θ (F x))
    {x : Space} (hx : x ∈ ball (0 : Space) r) (θ : ℝ) :
    curlField F (rot θ x) = rot θ (curlField F x) := by
  have htx : rot θ x ∈ ball (0 : Space) r := by
    simpa only [mem_ball_zero_iff, norm_rot] using hx
  have hdx : DifferentiableAt ℝ F x :=
    (hF.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hdt : DifferentiableAt ℝ F (rot θ x) :=
    (hF.differentiableOn (by norm_num) _ htx).differentiableAt (isOpen_ball.mem_nhds htx)
  have he : (fun y => F (rot θ y)) =ᶠ[𝓝 x] fun y => rot θ (F y) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) (fun y hy => heq y hy θ)
  have hl := (hdt.hasFDerivAt.comp x (rotCLM θ).hasFDerivAt).fderiv
  have hr := ((rotCLM θ).hasFDerivAt.comp x hdx.hasFDerivAt).fderiv
  simp only [Function.comp_def, rotCLM_apply] at hl hr
  have hh : fderiv ℝ (fun y => F (rot θ y)) x = fderiv ℝ (fun y => rot θ (F y)) x :=
    he.fderiv_eq
  rw [hl, hr] at hh
  have hA : fderiv ℝ F (rot θ x) =
      (rotCLM θ).comp ((fderiv ℝ F x).comp (rotCLM (-θ))) := by
    ext z : 1
    have hz := congrArg (fun A : Space →L[ℝ] Space => A (rot (-θ) z)) hh
    simpa only [ContinuousLinearMap.comp_apply, rotCLM_apply, rot_rot,
      add_neg_cancel, rot_zero] using hz
  rw [← curlLinear_fderiv, hA]
  simpa only [neg_neg, curlLinear_fderiv] using curlLinear_conjugate (fderiv ℝ F x) (-θ)

private theorem curl_contDiffOn_one {F : Space → Space} {r : ℝ}
    (hF : ContDiffOn ℝ 2 F (ball (0 : Space) r)) :
    ContDiffOn ℝ 1 (curlField F) (ball (0 : Space) r) := by
  have he : curlField F = fun x => curlLinear (fderiv ℝ F x) :=
    funext fun x => (curlLinear_fderiv F x).symm
  rw [he]
  exact curlLinear.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen isOpen_ball (by norm_num))

/-- The full cylindrical stretching identity for the original local
fluid's own mean, with its dangerous mixed and swirl terms retained. -/
theorem actual_mean_meridian_stretching_identity {u : VelocityField} {a b r t R Z : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : R ≠ 0) (hx : ‖!₂[R, 0, Z]‖ < r) :
    let V := meanVel (fun y => u (t, y))
    let x : Space := !₂[R, 0, Z]
    let Ω := curlField V x
    ⟪Ω, fderiv ℝ V x Ω⟫_ℝ =
      (fderiv ℝ V x (e 0)) 0 * (Ω 0) ^ 2 + ((V x) 0 / R) * (Ω 1) ^ 2 +
      (fderiv ℝ V x (e 2)) 2 * (Ω 2) ^ 2 +
      ((fderiv ℝ V x (e 2)) 0 + (fderiv ℝ V x (e 0)) 2) * (Ω 0) * (Ω 2) -
      2 * ((V x) 1 / R) * (Ω 0) * (Ω 1) := by
  let V := meanVel (fun y => u (t, y))
  have hV : ContDiffOn ℝ 1 V (ball (0 : Space) r) := mean_slice_contDiffOn hu ht
  have hmem : !₂[R, 0, Z] ∈ ball (0 : Space) r := mem_ball_zero_iff.mpr hx
  have hd : DifferentiableAt ℝ V !₂[R, 0, Z] :=
    (hV.differentiableOn (by norm_num) _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
  exact CIVMeanStretchingIdentity.meridian_stretching_identity V R Z hR hd
    (fun θ => mean_equivariant_on_cylinder hu ht hx θ)

/-- The axis-term payment for the original local fluid's own angular
mean. Vorticity equivariance and regularity are derived, not supplied. -/
theorem actual_mean_axis_stretching_young {u : VelocityField} {a b r t R Z p : ℝ}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hx : ‖!₂[R, 0, Z]‖ < r) (hp : 0 < p) :
    let V := meanVel (fun y => u (t, y))
    let x : Space := !₂[R, 0, Z]
    let Ω := curlField V x
    |2 * ((V x) 1 / R) * (Ω 0) * (Ω 1)| ≤
      p * derivativeSq (curlField V) x + ((V x) 1) ^ 2 / p * ‖Ω‖ ^ 2 := by
  let V := meanVel (fun y => u (t, y))
  have hV : ContDiffOn ℝ 2 V (ball (0 : Space) r) := mean_slice_contDiffOn hu ht
  have hVr (y : Space) (hy : y ∈ ball (0 : Space) r) (θ : ℝ) :
      V (rot θ y) = rot θ (V y) :=
    mean_equivariant_on_cylinder (hu.of_le (by norm_num)) ht (mem_ball_zero_iff.mp hy) θ
  have hc := curl_contDiffOn_one hV
  have hmem : !₂[R, 0, Z] ∈ ball (0 : Space) r := mem_ball_zero_iff.mpr hx
  have hd : DifferentiableAt ℝ (curlField V) !₂[R, 0, Z] :=
    (hc.differentiableOn (by norm_num) _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
  exact axis_stretching_young_on_meridian V R Z hR hd
    (curl_equivariant_on_ball (hV.of_le (by norm_num)) hVr hmem) hp

private theorem good_terms_bound (v : Space) (a b c d : ℝ) :
    a * (v 0) ^ 2 + b * (v 1) ^ 2 + c * (v 2) ^ 2 + d * (v 0) * (v 2) ≤
      (|a| + |b| + |c| + |d|) * ‖v‖ ^ 2 := by
  have hn : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h0 := component_sq_le_norm_sq v
  have h1 : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  have h2 : (v 2) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hp : |v 0 * v 2| ≤ ‖v‖ ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|v 0| - |v 2|), sq_abs (v 0), sq_abs (v 2), sq_nonneg (v 1)]
  have ha := (mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg (v 0))).trans
    (mul_le_mul_of_nonneg_left h0 (abs_nonneg a))
  have hb := (mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg (v 1))).trans
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg b))
  have hc := (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg (v 2))).trans
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg c))
  have hd : d * (v 0) * (v 2) ≤ |d| * ‖v‖ ^ 2 := by
    calc
      _ = d * (v 0 * v 2) := by ring
      _ ≤ |d * (v 0 * v 2)| := le_abs_self _
      _ = |d| * |v 0 * v 2| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (abs_nonneg d)
  nlinarith

/-- The mixed radial--axial term retains its sign so that its spatial
integral can subsequently use integration by parts. Taking its absolute
value pointwise would discard the cancellation needed by that argument. -/
theorem actual_mean_stretching_bound_signed {u : VelocityField} {a b r t R Z p : ℝ}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hx : ‖!₂[R, 0, Z]‖ < r) (hp : 0 < p) :
    let V := meanVel (fun y => u (t, y))
    let x : Space := !₂[R, 0, Z]
    let Ω := curlField V x
    let A := fderiv ℝ V x
    ⟪Ω, A Ω⟫_ℝ ≤ p * derivativeSq (curlField V) x +
      (|(A (e 0)) 0| + |(V x) 0 / R| + |(A (e 2)) 2| + |(A (e 2)) 0| +
        ((V x) 1) ^ 2 / p) * ‖Ω‖ ^ 2 + (A (e 0)) 2 * (Ω 0) * (Ω 2) := by
  let V := meanVel (fun y => u (t, y))
  let x : Space := !₂[R, 0, Z]
  let Ω := curlField V x
  let A := fderiv ℝ V x
  have hi := actual_mean_meridian_stretching_identity (hu.of_le (by norm_num)) ht hR.ne' hx
  have hs := actual_mean_axis_stretching_young hu ht hR hx hp
  change ⟪Ω, A Ω⟫_ℝ = (A (e 0)) 0 * (Ω 0) ^ 2 + ((V x) 0 / R) * (Ω 1) ^ 2 +
    (A (e 2)) 2 * (Ω 2) ^ 2 + ((A (e 2)) 0 + (A (e 0)) 2) * (Ω 0) * (Ω 2) -
      2 * ((V x) 1 / R) * (Ω 0) * (Ω 1) at hi
  change |2 * ((V x) 1 / R) * (Ω 0) * (Ω 1)| ≤
    p * derivativeSq (curlField V) x + ((V x) 1) ^ 2 / p * ‖Ω‖ ^ 2 at hs
  have hg := good_terms_bound Ω ((A (e 0)) 0) ((V x) 0 / R) ((A (e 2)) 2) ((A (e 2)) 0)
  have ha := neg_le_abs (2 * ((V x) 1 / R) * (Ω 0) * (Ω 1))
  change ⟪Ω, A Ω⟫_ℝ ≤ _
  nlinarith

/-- Only the radial derivative of axial velocity paired with radial
and axial vorticity remains unpaid in this pointwise estimate. The four
other meridional coefficients and the actual swirl stay explicit. -/
theorem actual_mean_stretching_bound {u : VelocityField} {a b r t R Z p : ℝ}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hx : ‖!₂[R, 0, Z]‖ < r) (hp : 0 < p) :
    let V := meanVel (fun y => u (t, y))
    let x : Space := !₂[R, 0, Z]
    let Ω := curlField V x
    let A := fderiv ℝ V x
    ⟪Ω, A Ω⟫_ℝ ≤ p * derivativeSq (curlField V) x +
      (|(A (e 0)) 0| + |(V x) 0 / R| + |(A (e 2)) 2| + |(A (e 2)) 0| +
        ((V x) 1) ^ 2 / p) * ‖Ω‖ ^ 2 + |(A (e 0)) 2 * (Ω 0) * (Ω 2)| := by
  let V := meanVel (fun y => u (t, y))
  let x : Space := !₂[R, 0, Z]
  let Ω := curlField V x
  let A := fderiv ℝ V x
  have hi := actual_mean_meridian_stretching_identity (hu.of_le (by norm_num)) ht hR.ne' hx
  have hs := actual_mean_axis_stretching_young hu ht hR hx hp
  change ⟪Ω, A Ω⟫_ℝ = (A (e 0)) 0 * (Ω 0) ^ 2 + ((V x) 0 / R) * (Ω 1) ^ 2 +
    (A (e 2)) 2 * (Ω 2) ^ 2 + ((A (e 2)) 0 + (A (e 0)) 2) * (Ω 0) * (Ω 2) -
      2 * ((V x) 1 / R) * (Ω 0) * (Ω 1) at hi
  change |2 * ((V x) 1 / R) * (Ω 0) * (Ω 1)| ≤
    p * derivativeSq (curlField V) x + ((V x) 1) ^ 2 / p * ‖Ω‖ ^ 2 at hs
  have hg := good_terms_bound Ω ((A (e 0)) 0) ((V x) 0 / R) ((A (e 2)) 2) ((A (e 2)) 0)
  have hm := le_abs_self ((A (e 0)) 2 * (Ω 0) * (Ω 2))
  have ha := neg_le_abs (2 * ((V x) 1 / R) * (Ω 0) * (Ω 1))
  change ⟪Ω, A Ω⟫_ℝ ≤ _
  nlinarith

end Mettapedia.FluidDynamics.NavierStokes.CIVAxisStretchingBound
