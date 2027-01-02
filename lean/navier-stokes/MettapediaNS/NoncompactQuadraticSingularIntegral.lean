import MettapediaNS.QuadraticSingularIntegral
import NavierStokes.R3PressureCommutator
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Singular integrals of smooth noncompact L2 sources

The singular-integral constants are imported from Alpöge--Buckmaster.
Positive spatial cutoffs approximate the linear source. The inner
principal value is eventually unchanged at each point, while an L2 tail
bound pays the outer integral. These cutoffs are not asserted to preserve
the divergence of a vector source or to define new fluid evolutions.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.NoncompactQuadraticSingularIntegral

open MeasureTheory Set Filter NS.Lit.CZ
open scoped ContDiff Topology ENNReal

abbrev Space := QuadraticSingularIntegral.Space

/-- A global integrable majorant for the squared degree-minus-three
kernel outside the unit ball. -/
theorem integrable_tailWeight :
    Integrable (fun z : Space ↦ (1 + ‖z‖ ^ 2)⁻¹ ^ 3) volume := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Space))
    (r := 6) (by norm_num [Space, QuadraticSingularIntegral.Space])
  convert h using 1
  ext z
  norm_num

theorem norm_homKer_sq_le_tailWeight {L : ℝ} {Ω : Space → ℂ}
    (hΩ : AngularPart L Ω) {z : Space} (hz : 1 ≤ ‖z‖) :
    ‖homKer Ω z‖ ^ 2 ≤ 8 * L ^ 2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 3 := by
  have hn : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
  have hne : z ≠ 0 := norm_pos_iff.mp hn
  have hb : ‖homKer Ω z‖ ≤ L / ‖z‖ ^ 3 := by
    simpa only [Nat.cast_ofNat, Real.rpow_neg (norm_nonneg z), Real.rpow_ofNat,
      div_eq_mul_inv] using norm_homKer_le hΩ hne
  have hpow : (1 + ‖z‖ ^ 2) ^ 3 ≤ 8 * ‖z‖ ^ 6 := by
    have ht : 1 + ‖z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by nlinarith
    calc
      (1 + ‖z‖ ^ 2) ^ 3 ≤ (2 * ‖z‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) ht 3
      _ = _ := by ring
  have hprice : 1 / ‖z‖ ^ 6 ≤ 8 / (1 + ‖z‖ ^ 2) ^ 3 :=
    (div_le_div_iff₀ (pow_pos hn 6) (by positivity)).mpr (by simpa using hpow)
  calc
    ‖homKer Ω z‖ ^ 2 ≤ (L / ‖z‖ ^ 3) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = L ^ 2 / ‖z‖ ^ 6 := by rw [div_pow, ← pow_mul]
    _ ≤ L ^ 2 * (8 / (1 + ‖z‖ ^ 2) ^ 3) := by
      simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left hprice (sq_nonneg L)
    _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring

/-- The far homogeneous kernel is square-integrable; no compact source
or source L1 norm is used. -/
theorem memLp_homKer_outer {L : ℝ} {Ω : Space → ℂ}
    (hΩ : AngularPart L Ω) :
    MemLp (homKer Ω) 2 (volume.restrict {z : Space | 1 ≤ ‖z‖}) := by
  have hS : MeasurableSet {z : Space | 1 ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_norm
  have hm : AEStronglyMeasurable (homKer Ω)
      (volume.restrict {z : Space | 1 ≤ ‖z‖}) :=
    (aestronglyMeasurable_homKer hΩ).restrict
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply ((integrable_tailWeight.const_mul (8 * L ^ 2)).restrict).mono' (hm.norm.pow 2)
  filter_upwards [ae_restrict_mem hS] with z hz
  change ‖‖homKer Ω z‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_homKer_sq_le_tailWeight hΩ hz

theorem integrableOn_pv_outer_of_memLp {L : ℝ} {Ω f : Space → ℂ}
    (hΩ : AngularPart L Ω) (hf : MemLp f 2 volume) (x : Space) :
    IntegrableOn (fun z ↦ homKer Ω z * f (x - z)) {z : Space | 1 ≤ ‖z‖} volume := by
  have ht := hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  exact (memLp_homKer_outer hΩ).integrable_mul (ht.restrict _)

/-- Smooth positive source cutoffs with increasing inner balls. -/
def sourceCutoff (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := (n : ℝ) + 1
  rOut := (n : ℝ) + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def cutoffSource (n : ℕ) (f : Space → ℂ) : Space → ℂ :=
  fun x ↦ sourceCutoff n x • f x

theorem contDiff_cutoffSource {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (cutoffSource n f) := (sourceCutoff n).contDiff.smul hf

theorem hasCompactSupport_cutoffSource (n : ℕ) (f : Space → ℂ) :
    HasCompactSupport (cutoffSource n f) := (sourceCutoff n).hasCompactSupport.smul_right

theorem norm_cutoffSource_le (n : ℕ) (f : Space → ℂ) (x : Space) :
    ‖cutoffSource n f x‖ ≤ ‖f x‖ := by
  rw [cutoffSource, norm_smul, Real.norm_of_nonneg (sourceCutoff n).nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) (sourceCutoff n).le_one

theorem eLpNorm_cutoffSource_le (n : ℕ) (f : Space → ℂ) (p : ℝ≥0∞) :
    eLpNorm (cutoffSource n f) p volume ≤ eLpNorm f p volume :=
  by
    by_cases hf : AEStronglyMeasurable f volume
    · exact eLpNorm_mono ((sourceCutoff n).continuous.aestronglyMeasurable.smul hf)
        (norm_cutoffSource_le n f)
    · rw [eLpNorm_of_not_aestronglyMeasurable hf]
      exact le_top

theorem memLp_cutoffSource {f : Space → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) (n : ℕ) : MemLp (cutoffSource n f) p volume :=
  hf.norm.mono' ((sourceCutoff n).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall (norm_cutoffSource_le n f))

theorem sourceCutoff_one_of_norm_le {n : ℕ} {x : Space} (hx : ‖x‖ ≤ (n : ℝ) + 1) :
    sourceCutoff n x = 1 :=
  (sourceCutoff n).one_of_mem_closedBall (by simpa [sourceCutoff] using hx)

theorem eventually_cutoffSource_eq (f : Space → ℂ) (x : Space) :
    ∀ᶠ n : ℕ in atTop, cutoffSource n f x = f x := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hχ : sourceCutoff n x = 1 := sourceCutoff_one_of_norm_le (by linarith)
  simp only [cutoffSource, hχ, one_smul]

theorem tendsto_cutoffSource (f : Space → ℂ) (x : Space) :
    Tendsto (fun n : ℕ ↦ cutoffSource n f x) atTop (𝓝 (f x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cutoffSource_eq f x] with n hn
  exact hn.symm

/-- The same cutoff is already the identity at the observation and at
every source point in its unit neighborhood, for all sufficiently large n. -/
theorem eventually_cutoffSource_eq_inner (f : Space → ℂ) (x : Space) :
    ∀ᶠ n : ℕ in atTop, cutoffSource n f x = f x ∧
      ∀ z : Space, ‖z‖ < 1 → cutoffSource n f (x - z) = f (x - z) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hχ : sourceCutoff n x = 1 := sourceCutoff_one_of_norm_le (by linarith)
  refine ⟨by simp only [cutoffSource, hχ, one_smul], ?_⟩
  intro z hz
  have hb := norm_sub_le x z
  have hχ' : sourceCutoff n (x - z) = 1 := sourceCutoff_one_of_norm_le (by linarith)
  simp only [cutoffSource, hχ', one_smul]

/-- Local smoothness suffices for the subtracted inner kernel. A single
large compact cutoff agrees with the original integrand throughout the
unit neighborhood of the observation. -/
theorem integrableOn_pv_inner_of_contDiff {L : ℝ} {Ω f : Space → ℂ}
    (hΩ : AngularPart L Ω) (hf : ContDiff ℝ ∞ f) (x : Space) :
    IntegrableOn (fun z ↦ homKer Ω z * (f (x - z) - f x))
      {z : Space | ‖z‖ < 1} volume := by
  obtain ⟨n, hn⟩ := (eventually_cutoffSource_eq_inner f x).exists
  apply (integrableOn_pv_inner hΩ (contDiff_cutoffSource hf n)
    (hasCompactSupport_cutoffSource n f) x).congr
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_norm measurable_const)] with z hz
  rw [hn.1, hn.2 z hz]

theorem eventually_pv_inner_cutoff_eq (Ω f : Space → ℂ) (x : Space) :
    ∀ᶠ n : ℕ in atTop,
      (∫ z in {z : Space | ‖z‖ < 1},
        homKer Ω z * (cutoffSource n f (x - z) - cutoffSource n f x)) =
      ∫ z in {z : Space | ‖z‖ < 1}, homKer Ω z * (f (x - z) - f x) := by
  filter_upwards [eventually_cutoffSource_eq_inner f x] with n hn
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_norm measurable_const)] with z hz
  rw [hn.1, hn.2 z hz]

theorem tendsto_pv_inner_cutoff (Ω f : Space → ℂ) (x : Space) :
    Tendsto (fun n : ℕ ↦ ∫ z in {z : Space | ‖z‖ < 1},
      homKer Ω z * (cutoffSource n f (x - z) - cutoffSource n f x)) atTop
      (𝓝 (∫ z in {z : Space | ‖z‖ < 1}, homKer Ω z * (f (x - z) - f x))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_pv_inner_cutoff_eq Ω f x] with n hn
  exact hn.symm

/-- The entire far tail survives cutoff removal, dominated by the genuine
kernel/source product rather than by a source L1 norm. -/
theorem tendsto_pv_outer_cutoff {L : ℝ} {Ω f : Space → ℂ}
    (hΩ : AngularPart L Ω) (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 volume) (x : Space) :
    Tendsto (fun n : ℕ ↦ ∫ z in {z : Space | 1 ≤ ‖z‖},
      homKer Ω z * cutoffSource n f (x - z)) atTop
      (𝓝 (∫ z in {z : Space | 1 ≤ ‖z‖}, homKer Ω z * f (x - z))) := by
  apply tendsto_integral_of_dominated_convergence (fun z ↦ ‖homKer Ω z * f (x - z)‖)
  · intro n
    exact (aestronglyMeasurable_homKer hΩ).restrict.mul
      (((contDiff_cutoffSource hf n).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.restrict)
  · exact (integrableOn_pv_outer_of_memLp hΩ hf₂ x).norm
  · intro n
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa only [norm_mul] using mul_le_mul_of_nonneg_left
        (norm_cutoffSource_le n f (x - z)) (norm_nonneg (homKer Ω z))
  · exact Filter.Eventually.of_forall fun z ↦
      tendsto_const_nhds.mul (tendsto_cutoffSource f (x - z))

/-- Pointwise recovery of the canonical principal value from compact
sources, with both near and far integrability already supplied. -/
theorem tendsto_pvOp_cutoff {L : ℝ} {Ω f : Space → ℂ}
    (hΩ : AngularPart L Ω) (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 volume) (x : Space) :
    Tendsto (fun n : ℕ ↦ pvOp Ω (cutoffSource n f) x) atTop (𝓝 (pvOp Ω f x)) :=
  (tendsto_pv_inner_cutoff Ω f x).add (tendsto_pv_outer_cutoff hΩ hf hf₂ x)

theorem aestronglyMeasurable_pvOp {L : ℝ} {Ω f : Space → ℂ}
    (hΩ : AngularPart L Ω) (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 volume) :
    AEStronglyMeasurable (pvOp Ω f) volume := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (pvOp_continuous hΩ (contDiff_cutoffSource hf n)
      (hasCompactSupport_cutoffSource n f)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (tendsto_pvOp_cutoff hΩ hf hf₂)

/-- The imported constant for compact sources also controls every smooth
L2 source. It is independent of the source and the removed spatial
cutoffs. The estimate is nontrivial whenever the source belongs to Lp. -/
theorem exists_pv_eLpNorm_bound_noncompact (L p : ℝ) (hL : 0 ≤ L) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : Space → ℂ, AngularPart L Ω →
      ∀ f : Space → ℂ, ContDiff ℝ ∞ f → MemLp f 2 volume →
        eLpNorm (pvOp Ω f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := pvOp_Lp 3 (by decide) L p hL hp
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ f hf hf₂
  have hm (n : ℕ) : AEStronglyMeasurable (pvOp Ω (cutoffSource n f)) volume :=
    (pvOp_continuous hΩ (contDiff_cutoffSource hf n)
      (hasCompactSupport_cutoffSource n f)).aestronglyMeasurable
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm (pvOp Ω f) (aestronglyMeasurable_pvOp hΩ hf hf₂)
    (Filter.Eventually.of_forall (tendsto_pvOp_cutoff hΩ hf hf₂))).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
  exact (hb Ω hΩ (cutoffSource n f) (contDiff_cutoffSource hf n)
    (hasCompactSupport_cutoffSource n f)).trans
      (mul_le_mul' le_rfl (eLpNorm_cutoffSource_le n f _))

theorem memLp_pvOp_of_memLp {L : ℝ} {Ω f : Space → ℂ}
    (hΩ : AngularPart L Ω) (hL : 0 ≤ L) (hf : ContDiff ℝ ∞ f)
    (hf₂ : MemLp f 2 volume) (p : ℝ) (hp : 1 < p)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (pvOp Ω f) (ENNReal.ofReal p) volume := by
  obtain ⟨C, _, hb⟩ := exists_pv_eLpNorm_bound_noncompact L p hL hp
  exact (hb Ω hΩ f hf hf₂).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.eLpNorm_lt_top)

/-- Source removal is strong in L2, using the existing dominated
convergence theorem at exactly that exponent. -/
theorem tendsto_lpNorm_cutoffSource {f : Space → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun n : ℕ ↦ lpNorm (fun x ↦ cutoffSource n f x - f x) 2 volume)
      atTop (𝓝 0) :=
  NavierStokes.R3PressureCommutator.tendsto_lpNorm_two_of_dominated
    (fun n ↦ (memLp_cutoffSource hf n).aestronglyMeasurable) hf.aestronglyMeasurable hf.norm
    (fun n ↦ Filter.Eventually.of_forall (norm_cutoffSource_le n f))
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (Filter.Eventually.of_forall (tendsto_cutoffSource f))

/-- Subtraction is justified by the genuine near and far integrability,
before taking any L2 limit of the singular integral. -/
theorem pvOp_sub {L : ℝ} {Ω f g : Space → ℂ}
    (hΩ : AngularPart L Ω) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    pvOp Ω (f - g) = pvOp Ω f - pvOp Ω g := by
  funext x
  have hi : (fun z : Space ↦ homKer Ω z * ((f - g) (x - z) - (f - g) x)) =
      fun z ↦ homKer Ω z * (f (x - z) - f x) - homKer Ω z * (g (x - z) - g x) := by
    funext z
    simp only [Pi.sub_apply]
    ring
  have ho : (fun z : Space ↦ homKer Ω z * (f - g) (x - z)) =
      fun z ↦ homKer Ω z * f (x - z) - homKer Ω z * g (x - z) := by
    funext z
    simp only [Pi.sub_apply, mul_sub]
  change pvOp Ω (f - g) x = pvOp Ω f x - pvOp Ω g x
  simp only [pvOp]
  rw [hi, ho,
    integral_sub (integrableOn_pv_inner_of_contDiff hΩ hf x)
      (integrableOn_pv_inner_of_contDiff hΩ hg x),
    integral_sub (integrableOn_pv_outer_of_memLp hΩ hf₂ x)
      (integrableOn_pv_outer_of_memLp hΩ hg₂ x)]
  ring

/-- The full kernel converges strongly in L2, not only pointwise. This
allows its pairing with the physical noncompact curl to pass to the limit. -/
theorem tendsto_lpNorm_pvOp_cutoff {L : ℝ} {Ω f : Space → ℂ}
    (hΩ : AngularPart L Ω) (hL : 0 ≤ L) (hf : ContDiff ℝ ∞ f)
    (hf₂ : MemLp f 2 volume) :
    Tendsto (fun n : ℕ ↦ lpNorm
      (fun x ↦ pvOp Ω (cutoffSource n f) x - pvOp Ω f x) 2 volume) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := exists_pv_eLpNorm_bound_noncompact L 2 hL (by norm_num)
  have hlim := (tendsto_lpNorm_cutoffSource hf₂).const_mul C
  apply squeeze_zero (fun _ ↦ lpNorm_nonneg) ?_ (by simpa using hlim)
  intro n
  have hdiff : MemLp (cutoffSource n f - f) 2 volume := (memLp_cutoffSource hf₂ n).sub hf₂
  have h := hb Ω hΩ (cutoffSource n f - f) ((contDiff_cutoffSource hf n).sub hf) hdiff
  norm_num only [ENNReal.ofReal_ofNat] at h
  have ht := ENNReal.toReal_mono
    (ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiff.eLpNorm_lt_top)) h
  rw [pvOp_sub hΩ (contDiff_cutoffSource hf n) hf (memLp_cutoffSource hf₂ n) hf₂] at ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    toReal_eLpNorm, toReal_eLpNorm] at ht
  exact ht

theorem norm_integral_mul_le_lpNorm_two {f g : Space → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖∫ x : Space, f x * g x‖ ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  calc
    ‖∫ x : Space, f x * g x‖ ≤ ∫ x : Space, ‖f x‖ * ‖g x‖ := by
      simpa only [norm_mul] using norm_integral_le_integral_norm (fun x : Space ↦ f x * g x)
    _ ≤ _ := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf.aestronglyMeasurable,
        lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hg.aestronglyMeasurable]
      have h := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure Space))
        (f := f) (g := g) Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, one_div] using h

theorem tendsto_cutoffSource_pair {f g : Space → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : Space, cutoffSource n f x * g x) atTop
      (𝓝 (∫ x : Space, f x * g x)) := by
  have hpair (n : ℕ) :
      ‖(∫ x : Space, cutoffSource n f x * g x) - (∫ x : Space, f x * g x)‖ ≤
        lpNorm (fun x ↦ cutoffSource n f x - f x) 2 volume * lpNorm g 2 volume := by
    have h₁ : Integrable (fun x : Space ↦ cutoffSource n f x * g x) :=
      (memLp_cutoffSource hf n).integrable_mul hg
    have h₂ : Integrable (fun x : Space ↦ f x * g x) := hf.integrable_mul hg
    rw [← integral_sub h₁ h₂]
    simpa only [Pi.sub_def, sub_mul] using
      norm_integral_mul_le_lpNorm_two ((memLp_cutoffSource hf n).sub hf) hg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ ↦ norm_nonneg _) hpair
  simpa using (tendsto_lpNorm_cutoffSource hf).mul_const (lpNorm g 2 volume)

/-- Kernel/source pairings pass to the limit even for noncompact L2
receivers. This retains the exterior contribution to the physical work. -/
theorem tendsto_pvOp_cutoff_pair {L : ℝ} {Ω f g : Space → ℂ}
    (hΩ : AngularPart L Ω) (hL : 0 ≤ L) (hf : ContDiff ℝ ∞ f)
    (hf₂ : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : Space, pvOp Ω (cutoffSource n f) x * g x) atTop
      (𝓝 (∫ x : Space, pvOp Ω f x * g x)) := by
  have hmem {a : Space → ℂ} (ha : ContDiff ℝ ∞ a) (ha₂ : MemLp a 2 volume) :
      MemLp (pvOp Ω a) 2 volume := by
    simpa only [ENNReal.ofReal_ofNat] using
      memLp_pvOp_of_memLp hΩ hL ha ha₂ 2 (by norm_num) (by simpa using ha₂)
  have hpair (n : ℕ) :
      ‖(∫ x : Space, pvOp Ω (cutoffSource n f) x * g x) -
        (∫ x : Space, pvOp Ω f x * g x)‖ ≤
      lpNorm (fun x ↦ pvOp Ω (cutoffSource n f) x - pvOp Ω f x) 2 volume *
        lpNorm g 2 volume := by
    have hcut := hmem (contDiff_cutoffSource hf n) (memLp_cutoffSource hf₂ n)
    have hfull := hmem hf hf₂
    have h₁ : Integrable (fun x : Space ↦ pvOp Ω (cutoffSource n f) x * g x) :=
      hcut.integrable_mul hg
    have h₂ : Integrable (fun x : Space ↦ pvOp Ω f x * g x) := hfull.integrable_mul hg
    rw [← integral_sub h₁ h₂]
    simpa only [Pi.sub_def, sub_mul] using
      norm_integral_mul_le_lpNorm_two (hcut.sub hfull) hg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ ↦ norm_nonneg _) hpair
  simpa using (tendsto_lpNorm_pvOp_cutoff hΩ hL hf hf₂).mul_const (lpNorm g 2 volume)

end Mettapedia.Analysis.NoncompactQuadraticSingularIntegral
