import MettapediaNS.CIVRecedingScalarCompactness
import MettapediaNS.CIVScalarProductLimit

/-!
# Strong scalar and weak drift products in the receding geometry

The scalar is defined on the entire translated spatial plane. Only its
upper time boundary needs an extension for measure-theoretic consumers.
Actual compact convergence and eventual source bounds give strong local
convergence. A weak drift on the same subsequence then has the required
joint products, including bounded measurable test weights.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarProducts

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVRecedingScalarCompactness CIVWeakFieldLimit
open scoped Topology NNReal

/-- Extend only in time. Every spatial point below T retains its value. -/
def timeExtension {T : ℝ} (q : C(AncientDomain T, ℝ)) (p : ProfilePoint) : ℝ := by
  classical
  exact if h : p.1 ≤ T then q ⟨p, h⟩ else 0

theorem measurable_timeExtension {T : ℝ} (q : C(AncientDomain T, ℝ)) :
    Measurable (timeExtension q) := by
  classical
  have hs : MeasurableSet {p : ProfilePoint | p.1 ≤ T} :=
    (isClosed_le continuous_fst continuous_const).measurableSet
  change Measurable (fun p : ProfilePoint => if h : p.1 ≤ T then q ⟨p, h⟩ else 0)
  convert q.continuous.measurable.dite (measurable_const (a := (0 : ℝ))) hs using 1
  funext p
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact False.elim (h₂ h₁)
  · exact False.elim (h₁ h₂)
  · rfl

theorem ae_tendsto_timeExtension {T : ℝ} {f : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => f (σ n) p.1) q atTop S)
    {K : Set ProfilePoint} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T) :
    ∀ᵐ p ∂volume.restrict K,
      Tendsto (fun n => f (σ n) p) atTop (𝓝 (timeExtension q p)) := by
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  let z : AncientDomain T := ⟨p, hKT p hp⟩
  have hz := (hlim {z} isCompact_singleton).tendsto_at (mem_singleton z)
  simpa [timeExtension, hKT p hp, z] using hz

/-- The same compact scalar limit retains the sharp original eventual
bound, with no increase caused by the discarded finite prefix. -/
theorem ae_abs_le_timeExtension {T : ℝ} {f : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => f (σ n) p.1) q atTop S)
    {K : Set ProfilePoint} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hb : ∀ᶠ n in atTop, ∀ p ∈ K, |f n p| ≤ M) :
    ∀ᵐ p ∂volume.restrict K, |timeExtension q p| ≤ M := by
  filter_upwards [ae_tendsto_timeExtension hlim hK hKT,
    ae_restrict_mem hK.measurableSet] with p hp hk
  exact le_of_tendsto hp.abs
    ((hσ.tendsto_atTop.eventually hb).mono (fun n hn => hn p hk))

theorem memLp_timeExtension {T : ℝ} {f : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => f (σ n) p.1) q atTop S)
    {K : Set ProfilePoint} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hb : ∀ᶠ n in atTop, ∀ p ∈ K, |f n p| ≤ M) :
    MemLp (timeExtension q) 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  apply MemLp.of_bound (measurable_timeExtension q).aestronglyMeasurable.restrict (M : ℝ)
  filter_upwards [ae_tendsto_timeExtension hlim hK hKT,
    ae_restrict_mem hK.measurableSet] with p hp hk
  simpa only [Real.norm_eq_abs] using le_of_tendsto hp.abs
    ((hσ.tendsto_atTop.eventually hb).mono (fun n hn => hn p hk))

/-- Strong local convergence of every positive integer moment. The
finite early prefix affects only a dominating bound, not the limit. -/
theorem tendsto_integral_pow_error {T : ℝ} {f : ℕ → Profile}
    (hf : ∀ n, Continuous (f n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => f (σ n) p.1) q atTop S)
    {K : Set ProfilePoint} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hb : ∀ᶠ n in atTop, ∀ p ∈ K, |f n p| ≤ M)
    (m : ℕ) (hm : m ≠ 0) :
    Tendsto (fun n => ∫ p in K, |f (σ n) p - timeExtension q p| ^ m)
      atTop (𝓝 0) := by
  obtain ⟨P, hP⟩ := exists_uniform_bound_of_eventual hK
    (fun n => (hf n).continuousOn) M hb
  let ν := (volume : Measure ProfilePoint).restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hmeas (n : ℕ) : AEStronglyMeasurable (f (σ n)) ν := (hf (σ n)).aestronglyMeasurable
  have hpoint : ∀ᵐ p ∂ν, Tendsto (fun n => f (σ n) p) atTop (𝓝 (timeExtension q p)) :=
    ae_tendsto_timeExtension hlim hK hKT
  have hqm : AEStronglyMeasurable (timeExtension q) ν :=
    (measurable_timeExtension q).aestronglyMeasurable.restrict
  have hqb : ∀ᵐ p ∂ν, |timeExtension q p| ≤ P := by
    filter_upwards [hpoint, ae_restrict_mem hK.measurableSet] with p hp hk
    exact le_of_tendsto hp.abs (Eventually.of_forall fun n => hP (σ n) p hk)
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := ν) (F := fun n p => |f (σ n) p - timeExtension q p| ^ m)
    (f := fun _ => (0 : ℝ)) (fun _ => (2 * (P : ℝ)) ^ m)
    (fun n => by convert ((hmeas n).sub hqm).norm.pow m using 1 <;> rfl)
    (integrable_const _) (by
      intro n
      filter_upwards [hqb, ae_restrict_mem hK.measurableSet] with p hp hk
      have he : |f (σ n) p - timeExtension q p| ≤ 2 * P := by
        have hh := abs_sub (f (σ n) p) (timeExtension q p)
        linarith [hP (σ n) p hk]
      simp only [Real.norm_eq_abs, abs_pow, abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) he _) (by
      filter_upwards [hpoint] with p hp
      have hz := hp.sub (tendsto_const_nhds (x := timeExtension q p))
      simpa only [sub_self, abs_zero, zero_pow hm] using hz.abs.pow m)
  simpa only [integral_zero] using hconv

/-- Weak L2 observations on the SAME subsequence suffice for products
with the strong scalar. The observation's finite early prefix need only
be continuous. The test weight may be merely bounded measurable. -/
theorem tendsto_weighted_product {T : ℝ} {f a : ℕ → Profile}
    (hf : ∀ n, Continuous (f n)) (ha : ∀ n, Continuous (a n))
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => f (σ n) p.1) q atTop S)
    {K : Set ProfilePoint} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M C L : ℝ≥0) (hfb : ∀ᶠ n in atTop, ∀ p ∈ K, |f n p| ≤ M)
    (hab : ∀ᶠ n in atTop, ∀ p ∈ K, |a n p| ≤ C)
    {b ψ : Profile} (hψ : AEStronglyMeasurable ψ (volume.restrict K))
    (hψb : ∀ᵐ p ∂volume.restrict K, |ψ p| ≤ L)
    (hweak : ∀ w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, a (σ n) p * w p) atTop (𝓝 (∫ p in K, b p * w p))) :
    Tendsto (fun n => ∫ p in K, f (σ n) p * a (σ n) p * ψ p) atTop
      (𝓝 (∫ p in K, timeExtension q p * b p * ψ p)) := by
  let ν := (volume : Measure ProfilePoint).restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨D, hD⟩ := exists_uniform_bound_of_eventual hK (fun n => (ha n).continuousOn) C hab
  have hmem := memLp_timeExtension hσ hlim hK hKT M hfb
  have hi := hmem.integrable (by norm_num)
  have hψnorm : ∀ᵐ p ∂ν, ‖ψ p‖ ≤ (L : ℝ) := by
    simpa only [Real.norm_eq_abs] using hψb
  have hwm : MemLp (fun p => timeExtension q p * ψ p) 2 ν := by
    apply (hmem.norm.const_mul (L : ℝ)).mono' (hmem.1.mul hψ)
    filter_upwards [hψb] with p hp
    simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, mul_comm] using
      mul_le_mul_of_nonneg_left hp (abs_nonneg (timeExtension q p))
  have hstrong : Tendsto (fun n => ∫ p in K,
      |f (σ n) p * ψ p - timeExtension q p * ψ p|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_
      (by simpa only [mul_zero, pow_one] using
        (tendsto_integral_pow_error hf hlim hK hKT M hfb 1 (by norm_num)).const_mul (L : ℝ))
    filter_upwards [] with n
    have hdom := (((hf (σ n)).continuousOn.integrableOn_compact hK).sub hi).norm.const_mul (L : ℝ)
    calc
      _ ≤ ∫ p in K, (L : ℝ) * |f (σ n) p - timeExtension q p| := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom
        filter_upwards [hψb] with p hp
        rw [← sub_mul, abs_mul, mul_comm (L : ℝ)]
        exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  have hp := CIVScalarProductLimit.pairing_of_strong (b := b) D
    (fun n => ((hf (σ n)).continuousOn.integrableOn_compact hK).mul_bdd hψ hψnorm)
    (hi.mul_bdd hψ hψnorm) (fun n => (ha (σ n)).aestronglyMeasurable) (fun n => by
      filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
      exact hD (σ n) p hp) hstrong (by
        simpa only [mul_comm, mul_left_comm, mul_assoc] using hweak _ hwm)
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hp

/-- The linear scalar terms use the same strong convergence and may
carry any bounded measurable compact-cylinder weight. -/
theorem tendsto_weighted_scalar {T : ℝ} {f : ℕ → Profile}
    (hf : ∀ n, Continuous (f n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => f (σ n) p.1) q atTop S)
    {K : Set ProfilePoint} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M L : ℝ≥0) (hb : ∀ᶠ n in atTop, ∀ p ∈ K, |f n p| ≤ M)
    {ψ : Profile} (hψ : AEStronglyMeasurable ψ (volume.restrict K))
    (hψb : ∀ᵐ p ∂volume.restrict K, |ψ p| ≤ L) :
    Tendsto (fun n => ∫ p in K, f (σ n) p * ψ p) atTop
      (𝓝 (∫ p in K, timeExtension q p * ψ p)) := by
  have hh := tendsto_weighted_product (a := fun _ _ => 1) (b := fun _ => 1)
    hf (fun _ => continuous_const) hσ hlim hK hKT M 1 L hb
    (Eventually.of_forall fun _ _ _ => by simp) hψ hψb
    (fun w _ => by simpa only [one_mul] using
      (tendsto_const_nhds (x := ∫ p in K, w p)))
  simpa only [mul_one] using hh

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarProducts
