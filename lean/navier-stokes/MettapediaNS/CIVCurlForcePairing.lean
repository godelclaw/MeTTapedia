import MettapediaNS.CIVPotentialLift
import MettapediaNS.CIVLiftedSwirlSource
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak pairings of the normalized curl force through the lifted axis

The force enters the potential-vorticity equation through its curl divided
by radius. Its weak pairing can be estimated from force amplitudes after
integration by parts. The four-dimensional radial measure makes the
inverse-radius weights integrable, including at the axis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCurlForcePairing

open Set Filter Function MeasureTheory Metric
open CIVPotentialLift CIVPartialDiffusion
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint partialS partialZ)
open scoped Topology ContDiff NNReal

/-- The value assigned on the null axis is immaterial to weak pairings. -/
def inverseRadiusSq (y : LiftSpace) : ℝ := (‖y.1‖⁻¹) ^ 2

/-- The inverse radius itself also has a locally integrable extension. -/
def inverseRadius (y : LiftSpace) : ℝ := ‖y.1‖⁻¹

theorem measurable_inverseRadiusSq : Measurable inverseRadiusSq :=
  (measurable_fst.norm.inv).pow_const 2

theorem measurable_inverseRadius : Measurable inverseRadius := measurable_fst.norm.inv

/-- The existing lifted-source integral with constant profile gives the
required inverse-square weight on every compact lifted cylinder. -/
theorem integrableOn_inverseRadiusSq {K : Set LiftSpace} (hK : IsCompact K) :
    IntegrableOn inverseRadiusSq K volume := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun y : LiftSpace => y)).continuousOn
  let L : ℝ := max D 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hir : IntegrableOn (fun X : EuclideanSpace ℝ (Fin 4) => (‖X‖⁻¹) ^ 2)
      (ball 0 L) volume := by
    have hr := CIVLiftedSwirlSource.integrableOn_liftedSource
      (E := EuclideanSpace ℝ (Fin 4)) (μ := volume) (by simp) (S := fun _ => 1) continuous_const L
    change IntegrableOn (fun X : EuclideanSpace ℝ (Fin 4) => (1 / ‖X‖) ^ 2) (ball 0 L) volume at hr
    simpa only [one_div] using hr
  have hiz : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-L) L) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hip := hir.mul_prod hiz
  rw [Measure.prod_restrict] at hip
  have houter : IntegrableOn inverseRadiusSq (ball 0 L ×ˢ Icc (-L) L) volume := by
    change Integrable (fun y : LiftSpace => (‖y.1‖⁻¹) ^ 2)
      (volume.restrict (ball 0 L ×ˢ Icc (-L) L))
    convert hip using 1 <;> first | rfl | (funext y; simp only [mul_one])
  apply houter.mono_set
  intro y hy
  have hn : ‖y‖ < L := lt_of_le_of_lt (hD y hy) (by dsimp [L]; linarith [le_max_left D 0])
  refine ⟨?_, ?_⟩
  · simpa only [mem_ball, dist_zero_right] using (norm_fst_le y).trans_lt hn
  · have hs : |y.2| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le y
    exact abs_le.mp (hs.trans hn.le)

theorem integrableOn_inverseRadius {K : Set LiftSpace} (hK : IsCompact K) :
    IntegrableOn inverseRadius K volume := by
  apply ((integrableOn_const (C := (1 : ℝ)) hK.measure_ne_top).add
    (integrableOn_inverseRadiusSq hK)).mono' measurable_inverseRadius.aestronglyMeasurable.restrict
  apply Eventually.of_forall
  intro y
  change |‖y.1‖⁻¹| ≤ 1 + (‖y.1‖⁻¹) ^ 2
  rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  nlinarith [sq_nonneg (‖y.1‖⁻¹ - 1 / 2)]

/-- A compactly supported majorant for the regularized integrands. -/
def axisWeight (K : Set LiftSpace) (y : LiftSpace) : ℝ :=
  K.indicator (fun y => 1 + inverseRadiusSq y) y

theorem axisWeight_nonneg (K : Set LiftSpace) (y : LiftSpace) : 0 ≤ axisWeight K y := by
  apply indicator_nonneg
  intro x _
  exact add_nonneg zero_le_one (sq_nonneg _)

theorem integrable_axisWeight {K : Set LiftSpace} (hK : IsCompact K) :
    Integrable (axisWeight K) volume :=
  ((integrableOn_const (C := (1 : ℝ)) hK.measure_ne_top).add
    (integrableOn_inverseRadiusSq hK)).integrable_indicator hK.measurableSet

theorem ae_radius_pos : ∀ᵐ y : LiftSpace, 0 < ‖y.1‖ := by
  change ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ),
    0 < ‖y.1‖
  apply (Measure.ae_prod_iff_ae_ae (isOpen_lt continuous_const continuous_fst.norm).measurableSet).2
  filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 4))).ae_ne 0] with X hX
  exact Eventually.of_forall fun _ => norm_pos_iff.mpr hX

private def denominator (a : ℝ) (y : LiftSpace) : ℝ := ‖y.1‖ ^ 2 + a

private theorem denominator_pos {a : ℝ} (ha : 0 < a) (y : LiftSpace) :
    0 < denominator a y := add_pos_of_nonneg_of_pos (sq_nonneg _) ha

private theorem denominator_smooth (a : ℝ) : ContDiff ℝ ∞ (denominator a) :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const

private def radialCoordinate (j : Fin 4) : LiftSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ ℝ)

private def regularizedComponent (U : Profile) (t a : ℝ) (j : Fin 4) (y : LiftSpace) : ℝ :=
  lift U t y * y.1 j * (denominator a y)⁻¹

private theorem regularizedComponent_smooth {U : Profile} (hU : ContDiff ℝ ∞ U)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (j : Fin 4) :
    ContDiff ℝ ∞ (regularizedComponent U t a j) :=
  ((lift_slice_smooth hU t).mul (radialCoordinate j).contDiff).mul
    ((denominator_smooth a).inv (fun y => ne_of_gt (denominator_pos ha y)))

private theorem regularizedComponent_directional {U : Profile} (hU : ContDiff ℝ ∞ U)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (j : Fin 4) (y : LiftSpace) :
    directional (radialDirection j) (regularizedComponent U t a j) y =
      (y.1 j) ^ 2 / denominator a y * lift (partialS U) t y +
        lift U t y / denominator a y -
        2 * lift U t y * (y.1 j) ^ 2 / (denominator a y) ^ 2 := by
  have hd := ((hasStrictFDerivAt_norm_sq y.1).hasFDerivAt.comp y hasFDerivAt_fst).add_const a
  have hi := (hasDerivAt_inv (ne_of_gt (denominator_pos ha y))).comp_hasFDerivAt y hd
  have hu := ((lift_slice_smooth hU t).differentiable (by simp) y).hasFDerivAt
  have h := (hu.mul (radialCoordinate j).hasFDerivAt).mul hi
  have he := congrArg (fun A : LiftSpace →L[ℝ] ℝ => A (radialDirection j)) h.fderiv
  change fderiv ℝ (lift U t * ⇑(radialCoordinate j) *
    ((fun z : ℝ => z⁻¹) ∘ denominator a)) y (radialDirection j) = _
  rw [he]
  have hdU : fderiv ℝ (lift U t) y (radialDirection j) =
      y.1 j * lift (partialS U) t y := congrFun (radial_directional_lift hU t j) y
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Pi.mul_apply, Function.comp_apply, smul_eq_mul]
  rw [hdU]
  simp [radialCoordinate, radialDirection, EuclideanSpace.inner_single_right]
  field_simp [ne_of_gt (denominator_pos ha y)]
  ring

private theorem radial_test_sum (φ : LiftSpace → ℝ) (y : LiftSpace) :
    (∑ j : Fin 4, y.1 j * fderiv ℝ φ y (radialDirection j)) =
      fderiv ℝ φ y (y.1, 0) := by
  have hv : (y.1, (0 : ℝ)) = ∑ j : Fin 4, y.1 j • radialDirection j := by
    ext i
    · simp [radialDirection, EuclideanSpace.basisFun_apply, Prod.fst_sum, Pi.single_apply, mul_ite]
    · simp [radialDirection, Prod.snd_sum]
  rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem regularized_divergence {U : Profile} (hU : ContDiff ℝ ∞ U)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (y : LiftSpace) :
    (∑ j : Fin 4, directional (radialDirection j) (regularizedComponent U t a j) y) =
      ‖y.1‖ ^ 2 / denominator a y * lift (partialS U) t y +
        (4 / denominator a y - 2 * ‖y.1‖ ^ 2 / (denominator a y) ^ 2) * lift U t y := by
  have he (j : Fin 4) :
      directional (radialDirection j) (regularizedComponent U t a j) y =
        (lift (partialS U) t y / denominator a y - 2 * lift U t y / (denominator a y) ^ 2) *
          (y.1 j) ^ 2 + lift U t y / denominator a y := by
    rw [regularizedComponent_directional hU ha]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem regularized_transport_sum (U : Profile) (t a : ℝ)
    (φ : LiftSpace → ℝ) (y : LiftSpace) :
    (∑ j : Fin 4, fderiv ℝ φ y (radialDirection j) * regularizedComponent U t a j y) =
      lift U t y / denominator a y * fderiv ℝ φ y (y.1, 0) := by
  rw [← radial_test_sum φ y, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [regularizedComponent]
  rw [div_eq_mul_inv]
  ring

/-- The entire regularized radial integration-by-parts integrand. -/
def regularizedPair (U : Profile) (t : ℝ) (φ : LiftSpace → ℝ) (a : ℝ) (y : LiftSpace) : ℝ :=
  ‖y.1‖ ^ 2 / denominator a y * lift (partialS U) t y * φ y +
    lift U t y * (fderiv ℝ φ y (y.1, 0) / denominator a y +
      (4 / denominator a y - 2 * ‖y.1‖ ^ 2 / (denominator a y) ^ 2) * φ y)

/-- The regularized identity is derived from the actual smooth axial
force profile, against arbitrary compact tests. No derivative bound on
the profile is assumed. -/
theorem regularized_pairing {U : Profile} (hU : ContDiff ℝ ∞ U)
    {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Integrable (regularizedPair U t φ a) volume ∧
      (∫ y, regularizedPair U t φ a y) = 0 := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  let term (j : Fin 4) (y : LiftSpace) : ℝ :=
    fderiv ℝ φ y (radialDirection j) * regularizedComponent U t a j y +
      φ y * directional (radialDirection j) (regularizedComponent U t a j) y
  have hgi (j : Fin 4) : Integrable (term j) volume := by
    have hs := regularizedComponent_smooth hU ha t j
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((directional_smooth hφ _).continuous).mul hs.continuous).add
        (hφ.continuous.mul (directional_smooth hs _).continuous)
    · exact ((hc.fderiv_apply ℝ _).mul_right).add hc.mul_right
  have hz (j : Fin 4) : (∫ y, term j y) = 0 :=
    compact_product_ibp (hφ.of_le (by simp)) hc
      ((regularizedComponent_smooth hU ha t j).of_le (by simp)) _
  have he (y : LiftSpace) : (∑ j, term j y) = regularizedPair U t φ a y := by
    simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [regularized_transport_sum, regularized_divergence hU ha]
    dsimp only [regularizedPair]
    ring
  have hi : Integrable (fun y => ∑ j, term j y) volume :=
    integrable_finsetSum _ (fun j _ => hgi j)
  constructor
  · exact hi.congr (Eventually.of_forall he)
  · simp_rw [← he]
    rw [integral_finsetSum _ (fun j _ => hgi j)]
    simp only [hz, Finset.sum_const_zero]

private theorem regularized_coefficients {a : ℝ} (ha : 0 < a) {y : LiftSpace}
    (hr : 0 < ‖y.1‖) :
    ‖y.1‖ ^ 2 / denominator a y ≤ 1 ∧
      1 / denominator a y ≤ inverseRadiusSq y ∧
      ‖y.1‖ ^ 2 / (denominator a y) ^ 2 ≤ inverseRadiusSq y ∧
      ‖y.1‖ / denominator a y ≤ inverseRadius y := by
  have hd := denominator_pos ha y
  have hle : ‖y.1‖ ^ 2 ≤ denominator a y := by dsimp [denominator]; linarith
  have h1 : ‖y.1‖ ^ 2 / denominator a y ≤ 1 := (div_le_one hd).2 hle
  have h2 : 1 / denominator a y ≤ 1 / ‖y.1‖ ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hr) hle
  have hs : inverseRadiusSq y = 1 / ‖y.1‖ ^ 2 := by simp [inverseRadiusSq, inv_pow, one_div]
  refine ⟨h1, by rwa [hs], ?_, ?_⟩
  · rw [hs]
    have hh := mul_le_mul h1 h2 (one_div_nonneg.mpr hd.le) zero_le_one
    have he : ‖y.1‖ ^ 2 / (denominator a y) ^ 2 =
        (‖y.1‖ ^ 2 / denominator a y) * (1 / denominator a y) := by
      simp only [pow_two, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    rw [he]
    simpa only [one_mul] using hh
  · have hh := mul_le_mul_of_nonneg_left h2 hr.le
    have he : ‖y.1‖ * (1 / ‖y.1‖ ^ 2) = inverseRadius y := by
      dsimp [inverseRadius]
      field_simp [ne_of_gt hr]
    simpa only [mul_one_div, he] using hh

private theorem inverseRadius_le_weight (y : LiftSpace) :
    inverseRadius y ≤ 1 + inverseRadiusSq y := by
  dsimp [inverseRadius, inverseRadiusSq]
  nlinarith [sq_nonneg (‖y.1‖⁻¹ - 1 / 2)]

private theorem regularizedPair_bound {U : Profile} {t a C : ℝ}
    {φ : LiftSpace → ℝ} {y : LiftSpace}
    (ha : 0 < a) (hr : 0 < ‖y.1‖) (hC : 0 ≤ C)
    (hU : |lift U t y| ≤ C) (hS : |lift (partialS U) t y| ≤ C)
    (hφ : |φ y| ≤ C) (hD : ‖fderiv ℝ φ y‖ ≤ C) :
    |regularizedPair U t φ a y| ≤ 9 * C ^ 2 * (1 + inverseRadiusSq y) := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := regularized_coefficients ha hr
  have hd := denominator_pos ha y
  have hnn : 0 ≤ inverseRadiusSq y := sq_nonneg _
  let W : ℝ := 1 + inverseRadiusSq y
  have hW : 1 ≤ W := by dsimp [W]; linarith
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hrad : |fderiv ℝ φ y (y.1, 0)| ≤ C * ‖y.1‖ := by
    calc
      _ = ‖fderiv ℝ φ y (y.1, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ φ y‖ * ‖(y.1, (0 : ℝ))‖ := (fderiv ℝ φ y).le_opNorm _
      _ ≤ C * ‖y.1‖ := by simpa using mul_le_mul_of_nonneg_right hD (norm_nonneg y.1)
  have hfirst : |‖y.1‖ ^ 2 / denominator a y * lift (partialS U) t y * φ y| ≤ C ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le)]
    have hh := mul_le_mul (mul_le_mul hc1 hS (abs_nonneg _) zero_le_one) hφ
      (abs_nonneg _) (by simpa only [one_mul] using hC)
    simpa only [one_mul, pow_two] using hh
  have htrans : |fderiv ℝ φ y (y.1, 0) / denominator a y| ≤ C * W := by
    rw [abs_div, abs_of_pos hd]
    calc
      _ ≤ (C * ‖y.1‖) / denominator a y := div_le_div_of_nonneg_right hrad hd.le
      _ = C * (‖y.1‖ / denominator a y) := mul_div_assoc _ _ _
      _ ≤ C * inverseRadius y := mul_le_mul_of_nonneg_left hc4 hC
      _ ≤ C * W := mul_le_mul_of_nonneg_left (inverseRadius_le_weight y) hC
  have hcurv : |4 / denominator a y - 2 * ‖y.1‖ ^ 2 / (denominator a y) ^ 2| ≤ 6 * W := by
    calc
      _ ≤ |4 / denominator a y| + |2 * ‖y.1‖ ^ 2 / (denominator a y) ^ 2| := abs_sub _ _
      _ = 4 * (1 / denominator a y) + 2 * (‖y.1‖ ^ 2 / (denominator a y) ^ 2) := by
        rw [abs_of_nonneg (div_nonneg (by norm_num) hd.le),
          abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))]
        ring
      _ ≤ 6 * inverseRadiusSq y := by linarith
      _ ≤ 6 * W := by dsimp [W]; linarith
  have hsecond : |lift U t y * (fderiv ℝ φ y (y.1, 0) / denominator a y +
      (4 / denominator a y - 2 * ‖y.1‖ ^ 2 / (denominator a y) ^ 2) * φ y)| ≤
      C * (C * W + 6 * W * C) := by
    rw [abs_mul]
    apply mul_le_mul hU ?_ (abs_nonneg _) hC
    exact (abs_add_le _ _).trans (add_le_add htrans (by
      rw [abs_mul]
      exact mul_le_mul hcurv hφ (abs_nonneg _) (by positivity)))
  have hCW : C ^ 2 ≤ C ^ 2 * W := le_mul_of_one_le_right (sq_nonneg C) hW
  exact (abs_add_le _ _).trans (by
    nlinarith [hfirst, hsecond, mul_nonneg (sq_nonneg C) hW0])

/-- The limiting radial integration-by-parts integrand. -/
def radialPair (U : Profile) (t : ℝ) (φ : LiftSpace → ℝ) (y : LiftSpace) : ℝ :=
  lift (partialS U) t y * φ y +
    lift U t y * (fderiv ℝ φ y (y.1, 0) + 2 * φ y) * inverseRadiusSq y

private theorem regularizedPair_tendsto (U : Profile) (t : ℝ) (φ : LiftSpace → ℝ)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {y : LiftSpace} (hr : 0 < ‖y.1‖) :
    Tendsto (fun n => regularizedPair U t φ (a n) y) atTop (𝓝 (radialPair U t φ y)) := by
  have hc : ContinuousAt (fun b : ℝ => regularizedPair U t φ b y) 0 := by
    unfold regularizedPair denominator
    fun_prop (disch := positivity)
  have he : regularizedPair U t φ 0 y = radialPair U t φ y := by
    dsimp [regularizedPair, denominator, radialPair, inverseRadiusSq]
    field_simp [ne_of_gt hr]
    ring
  simpa only [he, Function.comp_def] using hc.tendsto.comp ha

private theorem common_compact_bound {U : Profile} (hU : ContDiff ℝ ∞ U)
    {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ tsupport φ,
      |lift U t y| ≤ C ∧ |lift (partialS U) t y| ≤ C ∧
        |φ y| ≤ C ∧ ‖fderiv ℝ φ y‖ ≤ C := by
  have hS : ContDiff ℝ ∞ (partialS U) := directional_smooth hU (0, (1, 0))
  obtain ⟨M0, h0⟩ := hc.isCompact.exists_bound_of_continuousOn
    (lift_slice_smooth hU t).continuous.continuousOn
  obtain ⟨M1, h1⟩ := hc.isCompact.exists_bound_of_continuousOn
    (lift_slice_smooth hS t).continuous.continuousOn
  obtain ⟨M2, h2⟩ := hc.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨M3, h3⟩ := hc.isCompact.exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  let C : ℝ := M0.toNNReal + M1.toNNReal + M2.toNNReal + M3.toNNReal
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro y hy
  have hu : |lift U t y| ≤ M0 := by simpa only [Real.norm_eq_abs] using h0 y hy
  have hs : |lift (partialS U) t y| ≤ M1 := by simpa only [Real.norm_eq_abs] using h1 y hy
  have hp : |φ y| ≤ M2 := by simpa only [Real.norm_eq_abs] using h2 y hy
  have hd := h3 y hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [C] <;>
    linarith [Real.le_coe_toNNReal M0, Real.le_coe_toNNReal M1,
      Real.le_coe_toNNReal M2, Real.le_coe_toNNReal M3,
      M0.toNNReal.coe_nonneg, M1.toNNReal.coe_nonneg,
      M2.toNNReal.coe_nonneg, M3.toNNReal.coe_nonneg]

/-- Removing the regularization is justified by a compact integrable
inverse-radius majorant. No source measure on the radial axis is assumed.
The temporary derivative bounds belong to this fixed smooth profile. -/
theorem radial_pair_integral {U : Profile} (hU : ContDiff ℝ ∞ U)
    {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) :
    Integrable (radialPair U t φ) volume ∧ (∫ y, radialPair U t φ y) = 0 := by
  obtain ⟨C, hC, hb⟩ := common_compact_bound hU hφ hc t
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haz : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B : LiftSpace → ℝ := fun y => 9 * C ^ 2 * axisWeight (tsupport φ) y
  have hB : Integrable B volume := (integrable_axisWeight hc.isCompact).const_mul _
  have hreg (n : ℕ) := regularized_pairing hU hφ hc (ha n) t
  have hpoint : ∀ᵐ y : LiftSpace,
      Tendsto (fun n => regularizedPair U t φ (a n) y) atTop (𝓝 (radialPair U t φ y)) :=
    ae_radius_pos.mono (fun y hy => regularizedPair_tendsto U t φ haz hy)
  have hdom : ∀ᵐ y : LiftSpace, ∀ n, ‖regularizedPair U t φ (a n) y‖ ≤ B y := by
    filter_upwards [ae_radius_pos] with y hy
    intro n
    by_cases hys : y ∈ tsupport φ
    · obtain ⟨hu, hs, hp, hd⟩ := hb y hys
      simpa only [Real.norm_eq_abs, B, axisWeight, indicator_of_mem hys] using
        regularizedPair_bound (ha n) hy hC hu hs hp hd
    · have hp := image_eq_zero_of_notMem_tsupport hys
      have hd := fderiv_of_notMem_tsupport ℝ hys
      simp [regularizedPair, hp, hd, B, axisWeight, indicator_of_notMem hys]
  have hm : AEStronglyMeasurable (radialPair U t φ) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hreg n).1.aestronglyMeasurable) hpoint
  have hbR : ∀ᵐ y : LiftSpace, ‖radialPair U t φ y‖ ≤ B y := by
    filter_upwards [hpoint, hdom] with y hy hby
    exact le_of_tendsto hy.norm (Eventually.of_forall hby)
  have hi : Integrable (radialPair U t φ) volume := hB.mono' hm hbR
  have hlim := tendsto_integral_of_dominated_convergence B
    (fun n => (hreg n).1.aestronglyMeasurable) hB
    (fun n => hdom.mono fun y hy => hy n) hpoint
  have hz (n : ℕ) : (∫ y, regularizedPair U t φ (a n) y) = 0 := (hreg n).2
  simp only [hz] at hlim
  exact ⟨hi, (tendsto_nhds_unique tendsto_const_nhds hlim).symm⟩

/-- The exact radial adjoint test, including the four-dimensional
divergence contribution. The axis value has no effect on its integral. -/
def radialTest (φ : LiftSpace → ℝ) (y : LiftSpace) : ℝ :=
  (fderiv ℝ φ y (y.1, 0) + 2 * φ y) * inverseRadiusSq y

/-- Integration by parts through the lifted axis removes the radial
derivative of the actual force profile. Both integrals are genuine finite
integrals; the test need not be radial. -/
theorem radial_pairing {U : Profile} (hU : ContDiff ℝ ∞ U)
    {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) :
    Integrable (fun y => lift U t y * radialTest φ y) volume ∧
      (∫ y, lift (partialS U) t y * φ y) = -(∫ y, lift U t y * radialTest φ y) := by
  have hS : ContDiff ℝ ∞ (partialS U) := directional_smooth hU (0, (1, 0))
  have hf : Integrable (fun y => lift (partialS U) t y * φ y) volume :=
    ((lift_slice_smooth hS t).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  obtain ⟨hi, hz⟩ := radial_pair_integral hU hφ hc t
  have hs : Integrable (fun y => lift U t y * radialTest φ y) volume := by
    apply (hi.sub hf).congr
    apply Eventually.of_forall
    intro y
    dsimp [radialPair, radialTest]
    ring
  have he (y : LiftSpace) : radialPair U t φ y =
      lift (partialS U) t y * φ y + lift U t y * radialTest φ y := by
    dsimp [radialPair, radialTest]
    ring
  simp_rw [he] at hz
  rw [integral_add hf hs] at hz
  exact ⟨hs, by linarith⟩

/-- The test cost for the radial component of the force. -/
def axialCostDensity (φ : LiftSpace → ℝ) (y : LiftSpace) : ℝ :=
  |directional axialDirection φ y| * inverseRadius y

/-- The test cost for the axial component of the force. -/
def radialCostDensity (φ : LiftSpace → ℝ) (y : LiftSpace) : ℝ :=
  ‖fderiv ℝ φ y‖ * inverseRadius y + 2 * |φ y| * inverseRadiusSq y

def axialCost (φ : LiftSpace → ℝ) : ℝ := ∫ y, axialCostDensity φ y

def radialCost (φ : LiftSpace → ℝ) : ℝ := ∫ y, radialCostDensity φ y

theorem axialCostDensity_nonneg (φ : LiftSpace → ℝ) (y : LiftSpace) :
    0 ≤ axialCostDensity φ y := by unfold axialCostDensity inverseRadius; positivity

theorem radialCostDensity_nonneg (φ : LiftSpace → ℝ) (y : LiftSpace) :
    0 ≤ radialCostDensity φ y := by unfold radialCostDensity inverseRadius inverseRadiusSq; positivity

theorem axialCost_nonneg (φ : LiftSpace → ℝ) : 0 ≤ axialCost φ :=
  integral_nonneg (axialCostDensity_nonneg φ)

theorem radialCost_nonneg (φ : LiftSpace → ℝ) : 0 ≤ radialCost φ :=
  integral_nonneg (radialCostDensity_nonneg φ)

private theorem locallyIntegrable_inverseRadius : LocallyIntegrable inverseRadius volume :=
  locallyIntegrable_iff.2 (fun _ hK => integrableOn_inverseRadius hK)

private theorem locallyIntegrable_inverseRadiusSq : LocallyIntegrable inverseRadiusSq volume :=
  locallyIntegrable_iff.2 (fun _ hK => integrableOn_inverseRadiusSq hK)

/-- The force costs are finite even for tests meeting the axis. -/
theorem costDensities_integrable {φ : LiftSpace → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (axialCostDensity φ) volume ∧ Integrable (radialCostDensity φ) volume := by
  have hi1 := locallyIntegrable_inverseRadius.integrable_smul_left_of_hasCompactSupport
    (directional_smooth hφ axialDirection).continuous.norm (hc.fderiv_apply ℝ axialDirection).norm
  have hi2 := locallyIntegrable_inverseRadius.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous_fderiv (by simp)).norm (hc.fderiv ℝ).norm
  have hi3 := locallyIntegrable_inverseRadiusSq.integrable_smul_left_of_hasCompactSupport
    hφ.continuous.norm hc.norm
  constructor
  · change Integrable (fun y => |directional axialDirection φ y| * inverseRadius y) volume
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hi1
  · change Integrable (fun y => ‖fderiv ℝ φ y‖ * inverseRadius y +
      2 * |φ y| * inverseRadiusSq y) volume
    convert hi2.add (hi3.const_mul 2) using 1 <;>
      first | rfl | (funext y; simp only [smul_eq_mul, Real.norm_eq_abs, mul_assoc, Pi.add_apply])

theorem radialTest_abs_le (φ : LiftSpace → ℝ) (y : LiftSpace) :
    |radialTest φ y| ≤ radialCostDensity φ y := by
  by_cases hr : ‖y.1‖ = 0
  · simp [radialTest, radialCostDensity, inverseRadius, inverseRadiusSq, hr]
  · have hd : |fderiv ℝ φ y (y.1, 0)| ≤ ‖fderiv ℝ φ y‖ * ‖y.1‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ φ y).le_opNorm (y.1, (0 : ℝ))
    have hn : |fderiv ℝ φ y (y.1, 0) + 2 * φ y| ≤
        ‖fderiv ℝ φ y‖ * ‖y.1‖ + 2 * |φ y| := by
      exact (abs_add_le _ _).trans (add_le_add hd (by rw [abs_mul]; norm_num))
    calc
      _ = |fderiv ℝ φ y (y.1, 0) + 2 * φ y| * inverseRadiusSq y := by
        rw [radialTest, abs_mul, abs_of_nonneg (show 0 ≤ inverseRadiusSq y from sq_nonneg _)]
      _ ≤ (‖fderiv ℝ φ y‖ * ‖y.1‖ + 2 * |φ y|) * inverseRadiusSq y :=
        mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = radialCostDensity φ y := by
        dsimp [inverseRadiusSq, inverseRadius, radialCostDensity]
        field_simp [hr]

/-- A constant axial force has zero curl. The two radial adjoint terms
therefore cancel exactly, including for tests meeting the axis. -/
theorem integral_radialTest_eq_zero {φ : LiftSpace → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : (∫ y, radialTest φ y) = 0 := by
  have h := (radial_pairing (U := fun _ => 1) contDiff_const hφ hc 0).2
  simp [lift, partialS] at h
  exact h

/-- A common compact support and common test bounds give uniform force
costs for a family of tests. The radius weights remain anchored at the
physical axis; no translation invariance of those weights is assumed. -/
theorem costs_le_on_compact {φ : LiftSpace → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {K : Set LiftSpace} (hK : IsCompact K) (hs : tsupport φ ⊆ K)
    (P D : ℝ≥0) (hp : ∀ y ∈ K, |φ y| ≤ P) (hd : ∀ y ∈ K, ‖fderiv ℝ φ y‖ ≤ D) :
    axialCost φ ≤ D * (∫ y in K, inverseRadius y) ∧
      radialCost φ ≤ D * (∫ y in K, inverseRadius y) +
        2 * P * (∫ y in K, inverseRadiusSq y) := by
  obtain ⟨hia, hir⟩ := costDensities_integrable hφ hc
  have hi1 := integrableOn_inverseRadius hK
  have hi2 := integrableOn_inverseRadiusSq hK
  have hea : (∫ y in K, axialCostDensity φ y) = axialCost φ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hys : y ∉ tsupport φ := fun h => hy (hs h)
    simp [axialCostDensity, directional, fderiv_of_notMem_tsupport ℝ hys]
  have her : (∫ y in K, radialCostDensity φ y) = radialCost φ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hys : y ∉ tsupport φ := fun h => hy (hs h)
    simp [radialCostDensity, image_eq_zero_of_notMem_tsupport hys,
      fderiv_of_notMem_tsupport ℝ hys]
  constructor
  · rw [← hea, ← integral_const_mul]
    apply integral_mono_ae (hia.integrableOn) (hi1.const_mul D)
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    have hz : |directional axialDirection φ y| ≤ D := by
      have hh := (fderiv ℝ φ y).le_opNorm axialDirection
      simpa [directional, Real.norm_eq_abs, axialDirection] using hh.trans (by simpa [axialDirection] using hd y hy)
    exact mul_le_mul_of_nonneg_right hz (inv_nonneg.mpr (norm_nonneg _))
  · rw [← her, ← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul D) (hi2.const_mul (2 * P))]
    apply integral_mono_ae (hir.integrableOn) ((hi1.const_mul D).add (hi2.const_mul (2 * P)))
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (hd y hy) (inv_nonneg.mpr (norm_nonneg _))
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hp y hy) (by norm_num)) (sq_nonneg _)

private theorem axial_pairing {B : Profile} (hB : ContDiff ℝ ∞ B)
    {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) :
    Integrable (fun y => lift B t y * directional axialDirection φ y) volume ∧
      (∫ y, lift (partialZ B) t y * φ y) =
        -(∫ y, lift B t y * directional axialDirection φ y) := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  have hZ : ContDiff ℝ ∞ (partialZ B) := directional_smooth hB (0, (0, 1))
  have hi1 : Integrable (fun y => lift B t y * directional axialDirection φ y) volume :=
    ((lift_slice_smooth hB t).continuous.mul (directional_smooth hφ _).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ axialDirection).mul_left
  have hi2 : Integrable (fun y => lift (partialZ B) t y * φ y) volume :=
    ((lift_slice_smooth hZ t).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hz := compact_product_ibp (μ := volume) (hφ.of_le (by simp)) hc
    ((lift_slice_smooth hB t).of_le (by simp)) axialDirection
  have he (y : LiftSpace) : fderiv ℝ φ y axialDirection * lift B t y +
      φ y * fderiv ℝ (lift B t) y axialDirection =
      lift B t y * directional axialDirection φ y + lift (partialZ B) t y * φ y := by
    have hd := congrFun (axial_directional_lift hB t) y
    change fderiv ℝ (lift B t) y axialDirection = lift (partialZ B) t y at hd
    rw [hd]
    dsimp [directional]
    ring
  simp_rw [he] at hz
  rw [integral_add hi1 hi2] at hz
  exact ⟨hi1, by linarith⟩

/-- The normalized source generated by the radial force `R B` and axial
force `U`. The radial part carries the anisotropic coefficient `δ²`. -/
def normalizedForceSource (δ : ℝ) (B U : Profile) (t : ℝ) (y : LiftSpace) : ℝ :=
  δ ^ 2 * lift (partialZ B) t y - lift (partialS U) t y

/-- The exact weak source identity retains the actual smooth force
profiles and transfers both derivatives onto arbitrary compact tests. -/
theorem source_pairing {B U : Profile} (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (δ t : ℝ) :
    Integrable (fun y => normalizedForceSource δ B U t y * φ y) volume ∧
      Integrable (fun y => lift B t y * directional axialDirection φ y) volume ∧
      Integrable (fun y => lift U t y * radialTest φ y) volume ∧
      (∫ y, normalizedForceSource δ B U t y * φ y) =
        -δ ^ 2 * (∫ y, lift B t y * directional axialDirection φ y) +
          (∫ y, lift U t y * radialTest φ y) := by
  have hZ : ContDiff ℝ ∞ (partialZ B) := directional_smooth hB (0, (0, 1))
  have hS : ContDiff ℝ ∞ (partialS U) := directional_smooth hU (0, (1, 0))
  have hi1 : Integrable (fun y => lift (partialZ B) t y * φ y) volume :=
    ((lift_slice_smooth hZ t).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hi2 : Integrable (fun y => lift (partialS U) t y * φ y) volume :=
    ((lift_slice_smooth hS t).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have he (y : LiftSpace) : normalizedForceSource δ B U t y * φ y =
      δ ^ 2 * (lift (partialZ B) t y * φ y) - lift (partialS U) t y * φ y := by
    dsimp [normalizedForceSource]
    ring
  obtain ⟨hib, hb⟩ := axial_pairing hB hφ hc t
  obtain ⟨hiu, hu⟩ := radial_pairing hU hφ hc t
  refine ⟨?_, hib, hiu, ?_⟩
  · exact ((hi1.const_mul (δ ^ 2)).sub hi2).congr (Eventually.of_forall fun y => (he y).symm)
  · simp_rw [he]
    rw [integral_sub (hi1.const_mul (δ ^ 2)) hi2, integral_const_mul, hb, hu]
    ring

/-- Amplitudes alone pay the normalized curl force. The raw radial force
is `R B`, and the normalized axial force is `U`. No bound on a derivative
of either force is a premise or appears in the price. -/
theorem force_pairing_abs_le {B U : Profile} (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (t : ℝ)
    (hb : ∀ y ∈ tsupport φ, ‖y.1‖ * |lift B t y| ≤ K)
    (hu : ∀ y ∈ tsupport φ, |lift U t y| ≤ δ * K) :
    |∫ y, normalizedForceSource δ B U t y * φ y| ≤
      K * (δ ^ 2 * axialCost φ + δ * radialCost φ) := by
  obtain ⟨hsource, hib, hiu, he⟩ := source_pairing hB hU hφ hc δ t
  obtain ⟨hia, hir⟩ := costDensities_integrable hφ hc
  have hpb : ∀ᵐ y : LiftSpace,
      |lift B t y * directional axialDirection φ y| ≤ K * axialCostDensity φ y := by
    filter_upwards [ae_radius_pos] with y hyr
    by_cases hy : y ∈ tsupport φ
    · have hb' : |lift B t y| ≤ K * inverseRadius y := by
        change |lift B t y| ≤ K * ‖y.1‖⁻¹
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hyr).2 (by simpa only [mul_comm] using hb y hy)
      rw [abs_mul]
      calc
        _ ≤ (K * inverseRadius y) * |directional axialDirection φ y| :=
          mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
        _ = _ := by dsimp [axialCostDensity]; ring
    · have hd := fderiv_of_notMem_tsupport ℝ hy
      simp [directional, hd, axialCostDensity]
  have hpu : ∀ᵐ y : LiftSpace, |lift U t y * radialTest φ y| ≤
      (δ * K) * radialCostDensity φ y := by
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ tsupport φ
    · rw [abs_mul]
      exact mul_le_mul (hu y hy) (radialTest_abs_le φ y) (abs_nonneg _) (mul_nonneg hδ hK)
    · have hp := image_eq_zero_of_notMem_tsupport hy
      have hd := fderiv_of_notMem_tsupport ℝ hy
      simp [radialTest, radialCostDensity, hp, hd]
  have hba : |∫ y, lift B t y * directional axialDirection φ y| ≤ K * axialCost φ := by
    calc
      _ ≤ ∫ y, |lift B t y * directional axialDirection φ y| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun y => lift B t y * directional axialDirection φ y)
      _ ≤ ∫ y, K * axialCostDensity φ y :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hia.const_mul K) hpb
      _ = _ := integral_const_mul _ _
  have hua : |∫ y, lift U t y * radialTest φ y| ≤ (δ * K) * radialCost φ := by
    calc
      _ ≤ ∫ y, |lift U t y * radialTest φ y| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun y => lift U t y * radialTest φ y)
      _ ≤ ∫ y, (δ * K) * radialCostDensity φ y :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hir.const_mul _) hpu
      _ = _ := integral_const_mul _ _
  rw [he]
  calc
    _ ≤ |-(δ ^ 2) * (∫ y, lift B t y * directional axialDirection φ y)| +
        |∫ y, lift U t y * radialTest φ y| := abs_add_le _ _
    _ = δ ^ 2 * |∫ y, lift B t y * directional axialDirection φ y| +
        |∫ y, lift U t y * radialTest φ y| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg δ)]
    _ ≤ δ ^ 2 * (K * axialCost φ) + (δ * K) * radialCost φ :=
      add_le_add (mul_le_mul_of_nonneg_left hba (sq_nonneg δ)) hua
    _ = _ := by ring

/-- The normalized curled source vanishes weakly under anisotropic
collapse even when derivatives of the smooth force profiles are unbounded
along the sequence. The test is arbitrary and may meet the axis. -/
theorem force_pairing_tendsto_zero {B U : ℕ → Profile} {δ : ℕ → ℝ}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {K : ℝ} (hK : 0 ≤ K) (t : ℕ → ℝ)
    (hb : ∀ n y, y ∈ tsupport φ → ‖y.1‖ * |lift (B n) (t n) y| ≤ K)
    (hu : ∀ n y, y ∈ tsupport φ → |lift (U n) (t n) y| ≤ δ n * K) :
    Tendsto (fun n => ∫ y, normalizedForceSource (δ n) (B n) (U n) (t n) y * φ y)
      atTop (𝓝 0) := by
  have hprice := ((hδ0.pow 2).mul_const (axialCost φ)).add
    (hδ0.mul_const (radialCost φ)) |>.const_mul K
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, mul_zero, add_zero] at hprice
  apply squeeze_zero_norm (fun n => ?_) hprice
  simpa only [Real.norm_eq_abs] using
    force_pairing_abs_le (hB n) (hU n) hφ hc (hδ n) hK (t n) (hb n) (hu n)

end Mettapedia.FluidDynamics.NavierStokes.CIVCurlForcePairing
