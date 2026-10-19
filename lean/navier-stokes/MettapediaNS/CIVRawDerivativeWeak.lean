import MettapediaNS.CIVRawDerivativeObservations
import MettapediaNS.CIVAxisResidual

/-!
# Actual spatial weak derivatives through the axis

Local reconstruction proves integration by parts off axis. A quantitative
near-axis estimate then removes the cutoff for each actual derivative
observation. The four-dimensional radial volume pays the differentiated
test cutoff. Integrability is proved separately, including for derivative
observations whose assigned axis values do not make them continuous.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawDerivativeWeak

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVPartialDiffusion CIVRawScalarSources CIVRawLiftEquation
open CIVOffAxisProfiles CIVRawDerivativeObservations CIVActualLiftBounds
open CIVAxisCutoff CIVAxisResidual
open CIVDriftCompactness (Coordinate coordinate direction)
open CIVDriftReconstruction (norm_basisVector)
open scoped Topology ContDiff NNReal

/-- The actual coordinate/derivative integration-by-parts pairing. -/
def pairing (B W : Profile) (i j : Coordinate) (Φ : Point → ℝ) (p : Point) : ℝ :=
  coordinate i (rawDrift B W p) * directional (direction j) Φ p +
    observation B W i j p * Φ p

theorem pairing_zero {Φ : Point → ℝ} {p : Point} (hp : p ∉ tsupport Φ)
    (B W : Profile) (i j : Coordinate) : pairing B W i j Φ p = 0 := by
  simp only [pairing, directional, fderiv_of_notMem_tsupport ℝ hp, _root_.zero_apply,
    image_eq_zero_of_notMem_tsupport hp, mul_zero, zero_add]

/-- Both summands are genuinely integrable, despite possible derivative
discontinuities on the axis. The fixed-representative compact price is
used only for integrability. -/
theorem pairing_integrable {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) (i j : Coordinate) {Φ : Point → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    Integrable (pairing B W i j Φ) volume := by
  let K := tsupport Φ
  have hK : IsCompact K := hc.isCompact
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hf : Continuous (fun p => coordinate i (rawDrift B W p)) :=
    (coordinate i).continuous.comp (rawDrift_continuous hB.continuous hW.continuous)
  have hi1 : Integrable (fun p => coordinate i (rawDrift B W p) * directional (direction j) Φ p) volume :=
    (hf.mul (directional_smooth hΦ _).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (direction j)).mul_left
  obtain ⟨D, hD⟩ := exists_compact_bound hB hW hK
  have hg : MemLp (observation B W i j) 2 (volume.restrict K) := by
    apply MemLp.of_bound (observation_measurable B W i j).aestronglyMeasurable.restrict (D : ℝ)
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    simpa only [Real.norm_eq_abs] using hD p hp i j
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  have hi2 : IntegrableOn (fun p => observation B W i j p * Φ p) K := by
    apply (hg.integrable (by norm_num)).mul_bdd hΦ.continuous.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact hA p hp
  have hi2' : Integrable (fun p => observation B W i j p * Φ p) volume :=
    hi2.integrable_of_forall_notMem_eq_zero (fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport hp, mul_zero])
  exact hi1.add hi2'

private theorem smooth_integral_eq_zero {f Φ : Point → ℝ}
    (hf : ContDiff ℝ ∞ f) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (v : Point) :
    (∫ p, f p * directional v Φ p + directional v f p * Φ p) = 0 := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure Radial).prod (volume : Measure ℝ))
    infer_instance
  let : (volume : Measure Point).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure LiftSpace))
    infer_instance
  have hi1 : Integrable (fun p => fderiv ℝ f p v * Φ p) volume :=
    ((directional_smooth hf v).continuous.mul hΦ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hi2 : Integrable (fun p => f p * fderiv ℝ Φ p v) volume :=
    (hf.continuous.mul (directional_smooth hΦ v).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  have hi3 : Integrable (fun p => f p * Φ p) volume :=
    (hf.continuous.mul hΦ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun _ _ => (hf.differentiable (by simp)).differentiableAt)
    (fun _ _ => (hΦ.differentiable (by simp)).differentiableAt)
  change (∫ p, f p * fderiv ℝ Φ p v + fderiv ℝ f p v * Φ p) = 0
  rw [integral_add hi2 hi1]
  linarith

/-- One common extension proves the actual identity on any compact
test separated from the axis, without a global raw smoothness premise. -/
theorem off_axis_integral_eq_zero {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) (i j : Coordinate) {Φ : Point → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hR : ∀ p ∈ tsupport Φ, 0 < ‖p.2.1‖) :
    (∫ p, pairing B W i j Φ p) = 0 := by
  obtain ⟨a, ha, hsep⟩ := exists_threshold hc.isCompact hR
  let f : Point → ℝ := fun p => coordinate i
    (drift (energyExtension a B) (energyExtension a W) p.1 p.2)
  have hf : ContDiff ℝ ∞ f := (coordinate i).contDiff.comp
    (drift_smooth (energyExtension_smooth ha hB) (energyExtension_smooth ha hW))
  calc
    _ = ∫ p, f p * directional (direction j) Φ p + directional (direction j) f p * Φ p := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        by_cases hp : p ∈ tsupport Φ
        · have he := (drift_energyExtension_eventuallyEq ha B W (p := p) (hsep p hp)).eq_of_nhds
          have hd := observation_energyExtension_eq ha B W (p := p) (hsep p hp) i j
          change coordinate i (rawDrift B W p) * directional (direction j) Φ p +
            observation B W i j p * Φ p = _
          rw [hd]
          exact congrArg (fun z : LiftSpace => coordinate i z * directional (direction j) Φ p +
            directional (direction j) f p * Φ p) he.symm
        · simp only [pairing_zero hp, directional, fderiv_of_notMem_tsupport ℝ hp,
            _root_.zero_apply, image_eq_zero_of_notMem_tsupport hp, mul_zero, add_zero]
    _ = 0 := smooth_integral_eq_zero hf hΦ hc (direction j)

private theorem pairing_add {Φ Ψ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΨ : ContDiff ℝ ∞ Ψ) (B W : Profile) (i j : Coordinate) (p : Point) :
    pairing B W i j (fun z => Φ z + Ψ z) p = pairing B W i j Φ p + pairing B W i j Ψ p := by
  simp only [pairing, directional, fderiv_fun_add (hΦ.differentiable (by simp) p)
    (hΨ.differentiable (by simp) p), _root_.add_apply]
  ring

/-- A common local field bound pays the entire near-axis derivative
pairing. The conservative epsilon-squared bound reuses the existing
four-dimensional tube volume and second-jet test bound. -/
theorem near_axis_pairing_abs_le {B W : Profile} (i j : Coordinate)
    {K : Set Point} {r M : ℝ} (hr : 0 ≤ r) (hKr : ∀ p ∈ K, ‖p‖ ≤ r) (hM : 0 ≤ M)
    (hbd : ∀ p ∈ K, |coordinate i (rawDrift B W p)| ≤ M ∧ |observation B W i j p| ≤ M)
    {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (_hc : HasCompactSupport Φ)
    (hΦK : tsupport Φ ⊆ K) {A C : ℝ}
    (hA : ∀ k : ℕ, k ≤ 2 → ∀ p, ‖iteratedFDeriv ℝ k Φ p‖ ≤ A)
    (hC : ∀ k : ℕ, k ≤ 2 → ∀ X : Radial, ‖iteratedFDeriv ℝ k (axisBump : Radial → ℝ) X‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |∫ p, pairing B W i j (nearTest ε Φ) p| ≤ nearConstant M A C r * ε ^ 2 := by
  let ψ := nearTest ε Φ
  have hψ : ContDiff ℝ ∞ ψ := nearTest_smooth hΦ ε
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num) 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num) 0)
  let X := 4 * (A * (C * ε⁻¹ ^ 2))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hψb : ∀ k : ℕ, k ≤ 2 → ∀ p, ‖iteratedFDeriv ℝ k ψ p‖ ≤ X :=
    fun k hk p => nearTest_jet_le hΦ hA hC hε hε1 hk p
  have hsupp : tsupport ψ ⊆ K ∩ axisTube ε r := by
    intro p hp
    obtain ⟨hΦp, hRp⟩ := tsupport_nearTest hε Φ hp
    have hpK := hΦK hΦp
    have hpr := hKr p hpK
    refine ⟨hpK, ?_, ?_, ?_⟩
    · have ht : |p.1| ≤ r := by simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans hpr
      exact abs_le.mp ht
    · simpa only [mem_closedBall, dist_zero_right, Set.mem_ofPred_eq] using hRp
    · have hz : |p.2.2| ≤ r := by
        simpa only [Real.norm_eq_abs] using (norm_snd_le p.2).trans ((norm_snd_le p).trans hpr)
      exact abs_le.mp hz
  have hjnorm : ‖direction j‖ = 1 := by
    cases j <;> simp [direction, radialDirection, axialDirection]
  have hQ : 0 ≤ M * (2 * M + 5) * X := by positivity
  have hmain := integral_abs_le_on_support (axisTube_compact ε r).measure_lt_top
    (g := pairing B W i j ψ) (Q := M * (2 * M + 5) * X)
    (fun p hp => pairing_zero (fun h => hp (hsupp h).2) B W i j)
    (fun p _ => by
      by_cases hp : p ∈ tsupport ψ
      · have hb := hbd p (hsupp hp).1
        have hd : |directional (direction j) ψ p| ≤ X := by
          change ‖fderiv ℝ ψ p (direction j)‖ ≤ X
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [hjnorm, mul_one, ← norm_iteratedFDeriv_one]
          exact hψb 1 (by norm_num) p
        have hv : |ψ p| ≤ X := by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hψb 0 (by norm_num) p
        have hh := abs_add_le
          (coordinate i (rawDrift B W p) * directional (direction j) ψ p)
          (observation B W i j p * ψ p)
        simp only [abs_mul] at hh
        change |coordinate i (rawDrift B W p) * directional (direction j) ψ p +
          observation B W i j p * ψ p| ≤ _
        have hsum : |coordinate i (rawDrift B W p)| * |directional (direction j) ψ p| +
            |observation B W i j p| * |ψ p| ≤ M * X + M * X :=
          add_le_add (mul_le_mul hb.1 hd (abs_nonneg _) hM)
            (mul_le_mul hb.2 hv (abs_nonneg _) hM)
        exact hh.trans (hsum.trans (by nlinarith [mul_nonneg hM hX]))
      · rw [pairing_zero hp B W i j, abs_zero]
        exact hQ)
  rw [volume_axisTube ε r hε.le hr] at hmain
  refine hmain.trans_eq ?_
  dsimp [X, nearConstant]
  field_simp [ne_of_gt hε]
  ring

/-- Every actual coordinate and its chosen measurable derivative satisfy
integration by parts through the axis. No incompressibility assumption
is needed for this component derivative identity. -/
theorem integral_eq_zero {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) (i j : Coordinate) {Φ : Point → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    Integrable (pairing B W i j Φ) volume ∧ (∫ p, pairing B W i j Φ p) = 0 := by
  have hf : Continuous (fun p => coordinate i (rawDrift B W p)) :=
    (coordinate i).continuous.comp (rawDrift_continuous hB.continuous hW.continuous)
  obtain ⟨P, hP⟩ := hc.isCompact.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨D, hD⟩ := exists_compact_bound hB hW hc.isCompact
  let M : ℝ := P.toNNReal + D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbd (p : Point) (hp : p ∈ tsupport Φ) :
      |coordinate i (rawDrift B W p)| ≤ M ∧ |observation B W i j p| ≤ M := by
    have hh : |coordinate i (rawDrift B W p)| ≤ P := by simpa only [Real.norm_eq_abs] using hP p hp
    constructor
    · exact (hh.trans (Real.le_coe_toNNReal P)).trans (le_add_of_nonneg_right D.coe_nonneg)
    · exact (hD p hp i j).trans (le_add_of_nonneg_left P.toNNReal.coe_nonneg)
  obtain ⟨r, hr⟩ := hc.isCompact.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun p : Point => p)).continuousOn
  obtain ⟨A, _hA0, hA⟩ := exists_jet_bound hΦ hc
  obtain ⟨C, _hC0, hC⟩ := axisBump_jet_bound
  have hnear (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
      |∫ p, pairing B W i j Φ p| ≤ nearConstant M A C (max r 0) * ε ^ 2 := by
    have hoff := off_axis_integral_eq_zero hB hW i j (offTest_smooth hΦ ε) (offTest_compact hc ε)
      (fun p hp => hε.trans_le (tsupport_offTest hε Φ hp).2)
    have hs : pairing B W i j Φ = fun p => pairing B W i j (nearTest ε Φ) p +
        pairing B W i j (offTest ε Φ) p := by
      have he := test_split ε Φ
      have hd := congrArg (fun f : Point → ℝ => pairing B W i j f) he
      rw [hd]
      funext p
      exact pairing_add (nearTest_smooth hΦ ε) (offTest_smooth hΦ ε) B W i j p
    rw [hs, integral_add (pairing_integrable hB hW i j (nearTest_smooth hΦ ε) (nearTest_compact hc ε))
      (pairing_integrable hB hW i j (offTest_smooth hΦ ε) (offTest_compact hc ε)), hoff, add_zero]
    exact near_axis_pairing_abs_le i j (le_max_right r 0)
      (fun p hp => (hr p hp).trans (le_max_left r 0)) hM hbd hΦ hc (Subset.refl _) hA hC hε hε1
  have hscale := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul
    (nearConstant M A C (max r 0))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hscale
  have hh : |∫ p, pairing B W i j Φ p| ≤ 0 := by
    apply ge_of_tendsto hscale
    exact Eventually.of_forall fun n => hnear (1 / ((n : ℝ) + 1)) (by positivity)
      ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  exact ⟨pairing_integrable hB hW i j hΦ hc, abs_nonpos_iff.mp hh⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVRawDerivativeWeak
