import MettapediaNS.CIVActualLiftBounds
import MettapediaNS.CIVCurlForcePairing

/-!
# Actual weak divergence across the radial axis

An off-axis test is reconstructed by one common smooth energy-coordinate
extension. A radial cutoff then removes that restriction for compact C1
tests. Its derivative sees only the radial part of the actual drift
(-B X,W); the factor X cancels the inverse cutoff scale. A compact
continuous majorant justifies the limit without a bound on derivatives
of any force. The divergence may be prescribed only on the test support,
so no global incompressibility of a local representative is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawWeakDivergence

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVPartialDiffusion CIVRawScalarSources CIVRawLiftEquation
open CIVOffAxisProfiles CIVActualLiftBounds CIVAxisCutoff CIVTransportCommutator
open scoped Topology ContDiff

/-- The usual spatial weak-divergence pairing, with the trace retained. -/
def divergencePair (b : LiftSpace → LiftSpace) (d φ : LiftSpace → ℝ)
    (y : LiftSpace) : ℝ := fderiv ℝ φ y (b y) + φ y * d y

theorem divergencePair_zero {φ : LiftSpace → ℝ} {y : LiftSpace}
    (hy : y ∉ tsupport φ) (b : LiftSpace → LiftSpace) (d : LiftSpace → ℝ) :
    divergencePair b d φ y = 0 := by
  simp only [divergencePair, image_eq_zero_of_notMem_tsupport hy,
    fderiv_of_notMem_tsupport ℝ hy, _root_.zero_apply, zero_mul, zero_add]

theorem divergencePair_integrable {b : LiftSpace → LiftSpace} {d φ : LiftSpace → ℝ}
    (hb : Continuous b) (hd : Continuous d) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) : Integrable (divergencePair b d φ) volume := by
  have hcont : Continuous (divergencePair b d φ) :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply hb).add (hφ.continuous.mul hd)
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
  intro y hy
  by_contra hn
  exact hy (divergencePair_zero hn b d)

/-- The existing axis cutoff restricted to the actual spatial slice. -/
def spatialCutoff (ε : ℝ) (y : LiftSpace) : ℝ := nearCutoff ε (0, y)

theorem spatialCutoff_smooth (ε : ℝ) : ContDiff ℝ ∞ (spatialCutoff ε) :=
  (nearCutoff_smooth ε).comp (contDiff_const.prodMk contDiff_id)

theorem tsupport_spatialCutoff {ε : ℝ} (hε : 0 < ε) :
    tsupport (spatialCutoff ε) ⊆ {y | ‖y.1‖ ≤ 2 * ε} := by
  refine closure_minimal (fun y hy => ?_)
    (isClosed_le continuous_fst.norm continuous_const)
  by_contra hn
  exact hy (nearCutoff_eq_zero hε (p := (0, y)) (not_le.mp hn).le)

theorem tsupport_spatialOffCutoff {ε : ℝ} (hε : 0 < ε) :
    tsupport (fun y : LiftSpace => 1 - spatialCutoff ε y) ⊆ {y | ε ≤ ‖y.1‖} := by
  refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const continuous_fst.norm)
  by_contra hn
  apply hy
  change 1 - nearCutoff ε (0, y) = 0
  rw [nearCutoff_eq_one hε (p := (0, y)) (not_le.mp hn).le, sub_self]

/-- The cutoff differentiates only radial coordinates. The factor X in
the radial drift pays its inverse scale, including at X=0. -/
theorem spatialCutoff_drift_bound {C : ℝ}
    (hC : ∀ X : Radial, ‖fderiv ℝ (axisBump : Radial → ℝ) X‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) (B W : Profile) (t : ℝ) (y : LiftSpace) :
    |fderiv ℝ (spatialCutoff ε) y (rawDrift B W (t, y))| ≤
      2 * C * |rawLift B (t, y)| := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  by_cases hy : y ∈ tsupport (spatialCutoff ε)
  · have hR := tsupport_spatialCutoff hε hy
    let L : LiftSpace →L[ℝ] Radial := ε⁻¹ • ContinuousLinearMap.fst ℝ Radial ℝ
    have he : spatialCutoff ε = (axisBump : Radial → ℝ) ∘ L := rfl
    have hD := ((axisBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (L y)).hasFDerivAt.comp
      y L.hasFDerivAt
    rw [he, hD.fderiv]
    change |fderiv ℝ (axisBump : Radial → ℝ) (L y)
      (ε⁻¹ • (-rawLift B (t, y) • y.1))| ≤ _
    calc
      _ ≤ ‖fderiv ℝ (axisBump : Radial → ℝ) (L y)‖ *
          ‖ε⁻¹ • (-rawLift B (t, y) • y.1)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (ε⁻¹ * (|rawLift B (t, y)| * ‖y.1‖)) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hε), Real.norm_eq_abs, abs_neg]
        exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
      _ = (C * |rawLift B (t, y)|) * (‖y.1‖ / ε) := by ring
      _ ≤ (C * |rawLift B (t, y)|) * 2 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mpr hR) (by positivity)
      _ = _ := by ring
  · rw [fderiv_of_notMem_tsupport ℝ hy, _root_.zero_apply, abs_zero]
    positivity

/-- Common coordinate reconstruction proves the weak identity for each
compact C1 test away from the axis. d need agree only on that support. -/
theorem off_axis_integral_eq_zero {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) (t : ℝ) {d φ : LiftSpace → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hr : ∀ y ∈ tsupport φ, 0 < ‖y.1‖)
    (hd : ∀ y ∈ tsupport φ, rawDivergence B W (t, y) = d y) :
    (∫ y, divergencePair (fun y => rawDrift B W (t, y)) d φ y) = 0 := by
  let K : Set (ℝ × LiftSpace) := (fun y : LiftSpace => (t, y)) '' tsupport φ
  have hK : IsCompact K := hc.isCompact.image (continuous_const.prodMk continuous_id)
  obtain ⟨a, ha, hsep⟩ := exists_threshold hK (by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := hp
    exact hr y hy)
  have hs (y : LiftSpace) (hy : y ∈ tsupport φ) : a < ‖y.1‖ ^ 2 / 2 :=
    hsep (t, y) ⟨y, hy, rfl⟩
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure Radial).prod (volume : Measure ℝ))
    infer_instance
  have hw := hasWeakDivergence_drift (energyExtension_smooth ha hB)
    (energyExtension_smooth ha hW) t volume φ hφ hc
  convert hw using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ tsupport φ
    · have hb := (drift_energyExtension_eventuallyEq ha B W (p := (t, y)) (hs y hy)).eq_of_nhds
      have hdiv := (divergence_energyExtension_eq ha hB hW (p := (t, y)) (hs y hy)).trans (hd y hy)
      change divergencePair _ _ _ _ = _
      simp only [divergencePair, ← hb, ← hdiv]
      rfl
    · rw [divergencePair_zero hy]
      simp only [image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy,
        _root_.zero_apply, zero_mul, zero_add]

/-- True weak divergence across the axis for the same raw drift. Only
the off-axis divergence on the given support is required; the identity
is localized and does not impose equations on an extension elsewhere. -/
theorem integral_eq_zero {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) (t : ℝ) {d φ : LiftSpace → ℝ}
    (hd : Continuous d) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hdiv : ∀ y ∈ tsupport φ, 0 < ‖y.1‖ → rawDivergence B W (t, y) = d y) :
    Integrable (divergencePair (fun y => rawDrift B W (t, y)) d φ) volume ∧
      (∫ y, divergencePair (fun y => rawDrift B W (t, y)) d φ y) = 0 := by
  let b : LiftSpace → LiftSpace := fun y => rawDrift B W (t, y)
  have hb : Continuous b := (rawDrift_continuous hB.continuous hW.continuous).comp
    (continuous_const.prodMk continuous_id)
  have hi := divergencePair_integrable hb hd hφ hc
  obtain ⟨C, hC0, hC⟩ := axisBump_jet_bound
  have hC1 (X : Radial) : ‖fderiv ℝ (axisBump : Radial → ℝ) X‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_one] using hC 1 (by norm_num) X
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ψ (n : ℕ) : LiftSpace → ℝ := fun y => φ y * (1 - spatialCutoff (ε n) y)
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) :=
    hφ.mul (contDiff_const.sub ((spatialCutoff_smooth (ε n)).of_le (by simp)))
  have hψc (n : ℕ) : HasCompactSupport (ψ n) := hc.mul_right
  have hψs (n : ℕ) : tsupport (ψ n) ⊆ tsupport φ ∩ {y | ε n ≤ ‖y.1‖} := by
    intro y hy
    exact ⟨tsupport_mul_subset_left hy,
      tsupport_spatialOffCutoff (hε n) (tsupport_mul_subset_right hy)⟩
  have hz (n : ℕ) : (∫ y, divergencePair b d (ψ n) y) = 0 :=
    off_axis_integral_eq_zero hB hW t (hψ n) (hψc n)
      (fun y hy => (hε n).trans_le (hψs n hy).2)
      (fun y hy => hdiv y (hψs n hy).1 ((hε n).trans_le (hψs n hy).2))
  have hprod (n : ℕ) (y : LiftSpace) :
      divergencePair b d (ψ n) y =
        (1 - spatialCutoff (ε n) y) * divergencePair b d φ y -
          φ y * fderiv ℝ (spatialCutoff (ε n)) y (b y) := by
    have hcD := ((spatialCutoff_smooth (ε n)).differentiable (by simp) y)
    have hD := (hφ.differentiable one_ne_zero y).hasFDerivAt.mul
      ((hasFDerivAt_const (1 : ℝ) y).sub hcD.hasFDerivAt)
    change HasFDerivAt (ψ n) _ y at hD
    unfold divergencePair
    rw [hD.fderiv]
    simp only [_root_.sub_apply, Pi.sub_apply, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, _root_.zero_apply, ψ]
    ring
  let majorant : LiftSpace → ℝ := fun y =>
    |divergencePair b d φ y| + 2 * C * |φ y * rawLift B (t, y)|
  have hBcont : Continuous (fun y => rawLift B (t, y)) :=
    (rawLift_continuous hB.continuous).comp (continuous_const.prodMk continuous_id)
  have hm : Integrable majorant volume :=
    hi.abs.add (((hφ.continuous.mul hBcont).integrable_of_hasCompactSupport hc.mul_right).abs.const_mul _)
  have hdom (n : ℕ) : ∀ᵐ y, ‖divergencePair b d (ψ n) y‖ ≤ majorant y := by
    apply Eventually.of_forall
    intro y
    have hcut0 : 0 ≤ spatialCutoff (ε n) y := nearCutoff_nonneg _ _
    have hcut1 : spatialCutoff (ε n) y ≤ 1 := nearCutoff_le_one _ _
    have hder := spatialCutoff_drift_bound hC1 (hε n) B W t y
    rw [Real.norm_eq_abs, hprod]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hcut1)]
    change _ ≤ |divergencePair b d φ y| + 2 * C * |φ y * rawLift B (t, y)|
    rw [abs_mul (φ y)]
    have hp := mul_le_mul_of_nonneg_left hder (abs_nonneg (φ y))
    nlinarith [abs_nonneg (divergencePair b d φ y)]
  have hpoint : ∀ᵐ y, Tendsto (fun n => divergencePair b d (ψ n) y) atTop
      (𝓝 (divergencePair b d φ y)) := by
    filter_upwards [CIVCurlForcePairing.ae_radius_pos] with y hy
    have ht : ∀ᶠ n in atTop, 2 * ε n < ‖y.1‖ := by
      have hh := hε0.const_mul 2
      simp only [mul_zero] at hh
      exact hh.eventually (eventually_lt_nhds hy)
    apply Tendsto.congr' (ht.mono fun n hn => ?_) tendsto_const_nhds
    have hs : y ∉ tsupport (spatialCutoff (ε n)) :=
      fun h => (not_le.mpr hn) (tsupport_spatialCutoff (hε n) h)
    simp only [hprod, image_eq_zero_of_notMem_tsupport hs, fderiv_of_notMem_tsupport ℝ hs,
      _root_.zero_apply, mul_zero, sub_zero, one_mul]
  have hlim := tendsto_integral_of_dominated_convergence majorant
    (fun n => (divergencePair_integrable hb hd (hψ n) (hψc n)).aestronglyMeasurable)
    hm hdom hpoint
  simp only [hz] at hlim
  exact ⟨hi, (tendsto_nhds_unique tendsto_const_nhds hlim).symm⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVRawWeakDivergence
