import MettapediaNS.CIVWeakSliceTests
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial slices of the actual bounded space-time weak limits

Joint measurability and the inherited bounds on a finite cylinder produce
the L2 slices and integrable time observations used by `CIVWeakSliceTests`.
The space-time weak derivative identity is tested with a genuine product
of a temporal and a spatial test. Fubini then supplies its time-tested
spatial identity, without assuming a weak derivative on time slices.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeakSliceFields

open Set Filter Function MeasureTheory CIVPartialDiffusion
open scoped Topology ContDiff NNReal

private theorem compact_test_bound {X : Type*} [TopologicalSpace X]
    {ψ : X → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ D : ℝ≥0, ∀ x, |ψ x| ≤ D := by
  obtain ⟨D, hD⟩ := hc.isCompact.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨D.toNNReal, fun x => ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · have hxD : |ψ x| ≤ D := by simpa only [Real.norm_eq_abs] using hD x hx
    exact hxD.trans (Real.le_coe_toNNReal D)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem bounded_mul_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {a ψ : X → ℝ}
    (ha : Measurable a) (hψ : Measurable ψ) (C D : ℝ≥0)
    (hb : ∀ᵐ x ∂μ, |a x| ≤ C) (hD : ∀ x, |ψ x| ≤ D) :
    Integrable (fun x => a x * ψ x) μ := by
  have hmem : MemLp (fun x => a x * ψ x) 2 μ := by
    apply MemLp.of_bound (ha.mul hψ).aestronglyMeasurable ((C : ℝ) * D)
    filter_upwards [hb] with x hx
    simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using
      mul_le_mul hx (hD x) (abs_nonneg _) C.coe_nonneg
  exact hmem.integrable (by norm_num)

/-- The same inherited cylinder bound gives L2 spatial slices for almost
every time. The actual jointly measurable representative is retained. -/
theorem slices_memLp_of_bound {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] {ν : Measure T} {μ : Measure X}
    [SFinite ν] [IsFiniteMeasure μ] {a : T × X → ℝ}
    (ha : Measurable a) (C : ℝ≥0)
    (hb : ∀ᵐ p ∂ν.prod μ, |a p| ≤ C) :
    ∀ᵐ t ∂ν, MemLp (fun x => a (t, x)) 2 μ := by
  filter_upwards [Measure.ae_ae_of_ae_prod hb] with t ht
  exact MemLp.of_bound
    (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
    (by simpa only [Real.norm_eq_abs] using ht)

private theorem product_test_support {E : Type*} [TopologicalSpace E]
    {ζ : ℝ → ℝ} {φ : E → ℝ} :
    tsupport (fun p : ℝ × E => ζ p.1 * φ p.2) ⊆ tsupport ζ ×ˢ tsupport φ := by
  apply closure_minimal _ ((isClosed_tsupport ζ).prod (isClosed_tsupport φ))
  intro p hp
  have hn : ζ p.1 ≠ 0 ∧ φ p.2 ≠ 0 := mul_ne_zero_iff.mp hp
  exact ⟨subset_tsupport ζ hn.1, subset_tsupport φ hn.2⟩

private theorem product_test_compact {E : Type*} [TopologicalSpace E]
    {ζ : ℝ → ℝ} {φ : E → ℝ} (hζ : HasCompactSupport ζ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun p : ℝ × E => ζ p.1 * φ p.2) :=
  (hζ.isCompact.prod hφ.isCompact).of_isClosed_subset
    (isClosed_tsupport _) product_test_support

private theorem product_test_directional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ζ : ℝ → ℝ} {φ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hφ : ContDiff ℝ ∞ φ)
    (t : ℝ) (x v : E) :
    directional (0, v) (fun p : ℝ × E => ζ p.1 * φ p.2) (t, x) =
      ζ t * directional v φ x := by
  let f : ℝ × E → ℝ := fun p => ζ p.1 * φ p.2
  have hf : ContDiff ℝ ∞ f :=
    (hζ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
  have hs := ((hf.differentiable (by simp) (t, x)).hasFDerivAt).comp x
    (hasFDerivAt_prodMk_right t x)
  have he : directional (0, v) f (t, x) = directional v (fun y => f (t, y)) x :=
    (congrArg (fun A => A v) hs.fderiv).symm
  exact he.trans (congrFun (directional_const_mul hφ (ζ t) v) x)

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {J : Set ℝ} {K : Set E}

/-- A spatial observation of a bounded measurable field is integrable on
the actual finite time cylinder. No time continuity is required. -/
theorem spatial_observation_integrable (hJ : IsCompact J) (hK : IsCompact K)
    {a : ℝ × E → ℝ} (ha : Measurable a) (C : ℝ≥0)
    (hb : ∀ᵐ p ∂(volume.restrict J).prod (μ.restrict K), |a p| ≤ C)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    IntegrableOn (fun t => ∫ x in K, a (t, x) * ψ x ∂μ) J volume := by
  let : IsFiniteMeasure (volume.restrict J) :=
    isFiniteMeasure_restrict.mpr hJ.measure_lt_top.ne
  let : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨D, hD⟩ := compact_test_bound hψ hc
  have hi := bounded_mul_integrable ha (hψ.measurable.comp measurable_snd) C D hb
    (fun p => hD p.2)
  exact hi.integral_prod_left

/-- A space-time weak derivative on a finite cylinder gives one common
set of time slices for all spatial tests in that cylinder. All observation
hypotheses are derived from the same measurable fields and their bounds. -/
theorem ae_all_directional_tests_of_spacetime
    {I : Set ℝ} (hI : IsOpen I) (hJ : IsCompact J) (hK : IsCompact K) (hIJ : I ⊆ J)
    [IsSeparable (μ.restrict K)] {a b : ℝ × E → ℝ}
    (ha : Measurable a) (hb : Measurable b) (A B : ℝ≥0)
    (hbound : ∀ᵐ p ∂(volume.restrict J).prod (μ.restrict K),
      |a p| ≤ A ∧ |b p| ≤ B) (v : E)
    (hweak : ∀ Φ : ℝ × E → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ I ×ˢ K →
        (∫ p, a p * directional (0, v) Φ p ∂(volume.restrict J).prod (μ.restrict K)) =
          -(∫ p, b p * Φ p ∂(volume.restrict J).prod (μ.restrict K))) :
    ∀ᵐ t ∂volume.restrict I, ∀ φ : E → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        (∫ x in K, a (t, x) * directional v φ x ∂μ) +
          (∫ x in K, b (t, x) * φ x ∂μ) = 0 := by
  let : IsFiniteMeasure (volume.restrict J) :=
    isFiniteMeasure_restrict.mpr hJ.measure_lt_top.ne
  let : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have haB : ∀ᵐ p ∂(volume.restrict J).prod (μ.restrict K), |a p| ≤ A :=
    hbound.mono fun _ hp => hp.1
  have hbB : ∀ᵐ p ∂(volume.restrict J).prod (μ.restrict K), |b p| ≤ B :=
    hbound.mono fun _ hp => hp.2
  have hL2J := (slices_memLp_of_bound ha A haB).and (slices_memLp_of_bound hb B hbB)
  have hL2 : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => a (t, x)) 2 (μ.restrict K) ∧
        MemLp (fun x => b (t, x)) 2 (μ.restrict K) :=
    hL2J.filter_mono (ae_mono (Measure.restrict_mono hIJ le_rfl))
  apply CIVWeakSliceTests.ae_all_directional_tests_of_time_pairings hI
    (fun t x => a (t, x)) (fun t x => b (t, x)) v hL2
  · intro φ hφ hc hφK
    have hi1 := spatial_observation_integrable hJ hK ha A haB
      (directional_smooth hφ v).continuous (directional_compact hc v)
    have hi2 := spatial_observation_integrable hJ hK hb B hbB hφ.continuous hc
    exact ((hi1.add hi2).mono_set hIJ).locallyIntegrableOn
  · intro φ hφ hc hφK ζ hζ hζc hζI
    let Φ : ℝ × E → ℝ := fun p => ζ p.1 * φ p.2
    have hΦ : ContDiff ℝ ∞ Φ :=
      (hζ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
    have hΦc : HasCompactSupport Φ := product_test_compact hζc hc
    have hΦK : tsupport Φ ⊆ I ×ˢ K :=
      product_test_support.trans (Set.prod_mono hζI hφK)
    obtain ⟨D1, hD1⟩ := compact_test_bound (directional_smooth hΦ (0, v)).continuous
      (directional_compact hΦc (0, v))
    obtain ⟨D2, hD2⟩ := compact_test_bound hΦ.continuous hΦc
    have hi1 := bounded_mul_integrable ha (directional_smooth hΦ (0, v)).continuous.measurable
      A D1 haB hD1
    have hi2 := bounded_mul_integrable hb hΦ.continuous.measurable B D2 hbB hD2
    have hz : (∫ p, a p * directional (0, v) Φ p + b p * Φ p
        ∂(volume.restrict J).prod (μ.restrict K)) = 0 := by
      rw [integral_add hi1 hi2, hweak Φ hΦ hΦc hΦK]
      ring
    have hdφ : MemLp (directional v φ) 2 (μ.restrict K) :=
      ((directional_smooth hφ v).continuous.memLp_of_hasCompactSupport
        (directional_compact hc v)).restrict K
    have hφ2 : MemLp φ 2 (μ.restrict K) :=
      (hφ.continuous.memLp_of_hasCompactSupport hc).restrict K
    have he : ∀ᵐ t ∂volume.restrict J,
        (∫ x in K, a (t, x) * directional (0, v) Φ (t, x) + b (t, x) * Φ (t, x) ∂μ) =
          ζ t * ((∫ x in K, a (t, x) * directional v φ x ∂μ) +
            (∫ x in K, b (t, x) * φ x ∂μ)) := by
      filter_upwards [hL2J] with t ht
      have hia := ht.1.integrable_mul hdφ
      have hib := ht.2.integrable_mul hφ2
      have hp (x : E) :
          a (t, x) * directional (0, v) Φ (t, x) + b (t, x) * Φ (t, x) =
            ζ t * (a (t, x) * directional v φ x + b (t, x) * φ x) := by
        rw [show directional (0, v) Φ (t, x) = ζ t * directional v φ x from
          product_test_directional hζ hφ t x v]
        dsimp [Φ]
        ring
      simp_rw [hp]
      rw [integral_const_mul]
      simpa only [Pi.mul_apply] using congrArg (fun z => ζ t * z) (integral_add hia hib)
    have htime : (∫ t in J, ζ t * ((∫ x in K, a (t, x) * directional v φ x ∂μ) +
          (∫ x in K, b (t, x) * φ x ∂μ))) = 0 := by
      calc
        _ = ∫ t in J, ∫ x in K,
            a (t, x) * directional (0, v) Φ (t, x) + b (t, x) * Φ (t, x) ∂μ :=
          integral_congr_ae (he.mono fun _ hp => hp.symm)
        _ = ∫ p, a p * directional (0, v) Φ p + b p * Φ p
            ∂(volume.restrict J).prod (μ.restrict K) :=
          (integral_prod _ (hi1.add hi2)).symm
        _ = 0 := hz
    have hout : (∫ t in J, ζ t * ((∫ x in K, a (t, x) * directional v φ x ∂μ) +
          (∫ x in K, b (t, x) * φ x ∂μ))) =
        ∫ t, ζ t * ((∫ x in K, a (t, x) * directional v φ x ∂μ) +
          (∫ x in K, b (t, x) * φ x ∂μ)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have htz : t ∉ tsupport ζ := fun hz => ht (hIJ (hζI hz))
      simp [image_eq_zero_of_notMem_tsupport htz]
    rwa [hout] at htime

end Cylinder

end Mettapedia.FluidDynamics.NavierStokes.CIVWeakSliceFields
