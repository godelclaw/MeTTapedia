import MettapediaNS.CIVIntegratedComparison
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Removing smoothing from the partial-diffusion comparison

Normalized convolution converges almost everywhere. The growing barrier
puts the bounded cubic excess inside one compact ball, so dominated
convergence transfers its integral to the original scalar. The actual
commutator bill vanishes on the time domain of the weak equation.

These are the limiting steps in Constantin--Ignatova--Vicol,
arXiv:2609.20803v2, Lemma 3.3. Uniform scalar boundedness remains an
assumption; this is not an arbitrary-data Navier--Stokes reserve.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVComparisonLimit

open Set Filter Function MeasureTheory ContinuousLinearMap Metric
open CIVMollifier CIVComparisonTrace CIVGrowingBarrier CIVWeakTimeEquation
open CIVIntegratedComparison CIVCommonTimeRepresentative CIVTransportCommutator
open scoped Topology ContDiff Convolution NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- At fixed positive barrier slope, the cubic excess of the actual
convolution converges to that of the original bounded scalar. -/
theorem growing_excess_convolution_limit {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {q : E → ℝ} {M U σ K s t : ℝ}
    (hq : LocallyIntegrable q μ) (hqb : ∀ x, |q x| ≤ U) (hU : 0 ≤ U)
    (hM : 0 ≤ M) (hσ : 0 < σ) (hK : 0 ≤ K) (ht : s ≤ t) :
    Integrable (fun x => (max (q x - (M + σ * (height x + K * (t - s)))) 0)^3) μ ∧
    Tendsto (fun i => ∫ x,
      (max ((q ⋆[lsmul ℝ ℝ, μ] kernel μ (r i) (hrpos i)) x -
        (M + σ * (height x + K * (t - s)))) 0)^3 ∂μ) l
      (𝓝 (∫ x, (max (q x - (M + σ * (height x + K * (t - s)))) 0)^3 ∂μ)) := by
  let ψ : E → ℝ := fun x => M + σ * (height x + K * (t - s))
  let S := closedBall (0 : E) (U / σ)
  let qε := fun i => q ⋆[lsmul ℝ ℝ, μ] kernel μ (r i) (hrpos i)
  let v := fun x => (max (q x - ψ x) 0)^3
  let vε := fun i x => (max (qε i x - ψ x) 0)^3
  have hψ : Continuous ψ := continuous_const.add
    (continuous_const.mul (height_smooth.continuous.add continuous_const))
  have hψ0 (x : E) : 0 ≤ ψ x :=
    add_nonneg hM (mul_nonneg hσ.le
      (add_nonneg (height_pos x).le (mul_nonneg hK (sub_nonneg.mpr ht))))
  have hqεb (i : ι) (x : E) : |qε i x| ≤ U :=
    convolution_bound (r i) (hrpos i) hq hU hqb x
  have houtside {g : E → ℝ} (hg : ∀ x, g x ≤ U) (x : E) (hx : x ∉ S) :
      (max (g x - ψ x) 0)^3 = 0 := by
    have hsup := excess_support_subset hM hσ hK ht hg norm_le_height
    have hz : max (g x - ψ x) 0 = 0 := by
      by_contra hn
      exact hx (hsup hn)
    rw [hz, zero_pow (by norm_num : (3 : ℕ) ≠ 0)]
  have hb {g : E → ℝ} (hg : ∀ x, |g x| ≤ U) (x : E) :
      ‖(max (g x - ψ x) 0)^3‖ ≤ U^3 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_right _ _) 3)]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [le_abs_self (g x), hg x, hψ0 x]) hU) 3
  have hvm : AEStronglyMeasurable v μ :=
    ((hq.aestronglyMeasurable.sub hψ.aestronglyMeasurable).sup
      aestronglyMeasurable_const).pow 3
  have hvεm (i : ι) : AEStronglyMeasurable (vε i) μ := by
    have hc : Continuous (qε i) :=
      (bump (r i) (hrpos i)).hasCompactSupport_normed.continuous_convolution_right
      (lsmul ℝ ℝ) hq (kernel_smooth (r i) (hrpos i)).continuous
    exact (((hc.sub hψ).max continuous_const).pow 3).aestronglyMeasurable
  have hdom : IntegrableOn (fun _ : E => U^3) S μ :=
    integrableOn_const (C := U^3) (isCompact_closedBall _ _).measure_ne_top
  have hvis : IntegrableOn v S μ := hdom.mono' hvm.restrict (Eventually.of_forall (hb hqb))
  have hvi : Integrable v μ := hvis.integrable_of_forall_notMem_eq_zero
    (houtside (fun x => (le_abs_self _).trans (hqb x)))
  have hlim : ∀ᵐ x ∂μ.restrict S, Tendsto (fun i => vε i x) l (𝓝 (v x)) := by
    filter_upwards [ae_restrict_of_ae (ae_tendsto_convolution hrpos hr hq)] with x hx
    exact ((hx.sub tendsto_const_nhds).max tendsto_const_nhds).pow 3
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict S)
    (l := l) (F := vε) (f := v) (fun _ => U^3)
    (Eventually.of_forall fun i => (hvεm i).restrict)
    (Eventually.of_forall fun i => Eventually.of_forall (hb (hqεb i))) hdom hlim
  have hset (i : ι) : ∫ x in S, vε i x ∂μ = ∫ x, vε i x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (houtside (fun x => (le_abs_self _).trans (hqεb i x)))
  have hset0 : ∫ x in S, v x ∂μ = ∫ x, v x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (houtside (fun x => (le_abs_self _).trans (hqb x)))
  rw [hset0] at hh
  simp_rw [hset] at hh
  exact ⟨hvi, hh⟩

/-- One common set of initial times works for every barrier. Removing the
actual commutator yields comparison for the original weak scalar, without
assuming weak divergence outside the equation's time domain. -/
theorem weak_solution_growing_comparison
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {L : ℝ≥0} {U P D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hB : ∀ u, LipschitzWith L (B u))
    (hd : ∀ u, LocallyIntegrable (d u) μ) (hq : ∀ u, LocallyIntegrable (q u) μ)
    (hqd : ∀ u, LocallyIntegrable (fun y => q u y * d u y) μ)
    (hBb : ∀ u y, ‖B u y‖ ≤ P) (hdb : ∀ u y, |d u y| ≤ D)
    (hqb : ∀ u y, |q u y| ≤ U) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∀ᵐ s ∂volume.restrict (Icc a b),
      ∀ M σ K : ℝ, 0 ≤ M → 0 < σ → P + ∑ j, ‖V j‖^2 ≤ K →
        (∀ᵐ x ∂μ, |q s x| ≤ M) →
        ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ,
          q t x ≤ M + σ * (height x + K * (t - s)) := by
  let r : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hrpos (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose C A F hFt hFjoint he hbound using fun i =>
    weak_solution_has_integrated_comparison hab hδ (hrpos i) hweak hBm hdm hqm
      hB hd hq hqd hBb hdb hqb hD hU
  have hcommon := common_traces_for_countable_kernels he
  have hcommonAll := (ae_restrict_iff' measurableSet_Icc).mp hcommon
  filter_upwards [hcommon, ae_restrict_mem measurableSet_Icc] with s hsF hs
  intro M σ K hM hσ hK hsM
  have hP : 0 ≤ P := (norm_nonneg (B 0 0)).trans (hBb 0 0)
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  let J := fun i u => ∫ x in closedBall (0 : E) (U / σ),
    (transportCommutator (μ := μ) (B u) (d u)
      (kernel μ (r i) (hrpos i)) (q u) x)^2 ∂μ
  have hdiv : ∀ᵐ u ∂volume.restrict (Ioc s b), HasWeakDivergence (B u) (d u) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hweak.divergence u ⟨by linarith [hs.1, hu.1], by linarith [hu.2]⟩
  have hfinite : volume (Ioc s b) ≠ ⊤ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Ioc_subset_Icc_self)
  have hbill : Tendsto (fun i => ∫ u in s..b, J i u) atTop (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le hs.2]
    exact CIVSpaceTimeSmoothing.tendsto_cylinder_integral_sq_commutator_of_ae_divergence
      hrpos hr hBm hdm hqm hB hD hU hd hdb hdiv hq hqb hfinite
        (isCompact_closedBall _ _).measure_ne_top
  have hzero (i : ℕ) : (∫ x,
      (max (F i s x - (M + σ * (height x + K * (s - s)))) 0)^3 ∂μ) = 0 := by
    have hz := initial_excess_eq_zero (r i) (hrpos i) hσ.le
      (fun x => (height_pos x).le) hsM (hsF i)
    simp only [sub_self, mul_zero, add_zero]
    simp_rw [hz]
    simp
  filter_upwards [ae_restrict_of_ae hcommonAll,
    ae_restrict_mem measurableSet_Icc] with t htF ht
  specialize htF (show t ∈ Icc a b from ⟨hs.1.trans ht.1, ht.2⟩)
  let E₃ := fun i => ∫ x,
    (max (F i t x - (M + σ * (height x + K * (t - s)))) 0)^3 ∂μ
  have hpay (i : ℕ) : E₃ i ≤ ((3 / 2 : ℝ) * (∫ u in s..b, J i u)) *
      Real.exp ((D + 3 * U / 2) * (t - s)) := by
    have hh := (hbound i M σ K s hM hσ hK hs).2.2.2 t ht
    dsimp only at hh
    rw [hzero i, zero_add] at hh
    exact hh
  have hE0 : Tendsto E₃ atTop (𝓝 0) := squeeze_zero
    (fun i => integral_nonneg fun x => pow_nonneg (le_max_right _ _) 3) hpay
    (by simpa only [mul_zero, zero_mul] using
      (hbill.const_mul (3 / 2 : ℝ)).mul_const (Real.exp ((D + 3 * U / 2) * (t - s))))
  obtain ⟨hi, hlim⟩ := growing_excess_convolution_limit hrpos hr (hq t) (hqb t) hU hM hσ hK0 ht.1
  simp_rw [htF] at hlim
  have hezero : (∫ x, (max (q t x - (M + σ * (height x + K * (t - s)))) 0)^3 ∂μ) = 0 :=
    tendsto_nhds_unique hlim hE0
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => pow_nonneg (le_max_right _ _) 3) hi).mp hezero
  filter_upwards [hae] with x hx
  have hz : max (q t x - (M + σ * (height x + K * (t - s)))) 0 = 0 :=
    (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hx
  linarith [max_eq_right_iff.mp hz]

/-- A countable sequence of positive slopes removes the barrier without
intersecting uncountably many exceptional sets. -/
theorem weak_solution_upper_comparison
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {L : ℝ≥0} {U P D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hB : ∀ u, LipschitzWith L (B u))
    (hd : ∀ u, LocallyIntegrable (d u) μ) (hq : ∀ u, LocallyIntegrable (q u) μ)
    (hqd : ∀ u, LocallyIntegrable (fun y => q u y * d u y) μ)
    (hBb : ∀ u y, ‖B u y‖ ≤ P) (hdb : ∀ u y, |d u y| ≤ D)
    (hqb : ∀ u y, |q u y| ≤ U) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, q t x ≤ M := by
  have hh := weak_solution_growing_comparison hab hδ hweak hBm hdm hqm
    hB hd hq hqd hBb hdb hqb hD hU
  filter_upwards [hh] with s hs
  intro M hM hsM
  let K := P + ∑ j, ‖V j‖^2
  have hseq : ∀ i : ℕ, ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ,
      q t x ≤ M + (1 / ((i : ℝ) + 1)) * (height x + K * (t - s)) :=
    fun i => hs M (1 / ((i : ℝ) + 1)) K hM (by positivity) le_rfl hsM
  filter_upwards [ae_all_iff.2 hseq] with t ht
  filter_upwards [ae_all_iff.2 ht] with x hx
  have hlim : Tendsto (fun i : ℕ => M + (1 / ((i : ℝ) + 1)) *
      (height x + K * (t - s))) atTop (𝓝 M) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
        (height x + K * (t - s))).const_add M
  exact ge_of_tendsto hlim (Eventually.of_forall hx)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Negation preserves the actual distributional equation, including
its flux, weak divergence and correction term. -/
theorem weak_solution_neg {n : ℕ} {I : Set ℝ} {V : Fin n → E}
    {B : ℝ → E → E} {d q : ℝ → E → ℝ}
    (hweak : WeakSolutionOn I V B d q μ) :
    WeakSolutionOn I V B d (fun t x => -q t x) μ := by
  refine ⟨hweak.divergence, hweak.scalar_locallyIntegrable.neg, ?_, ?_, ?_⟩
  · have he : (fun p : ℝ × E => -q p.1 p.2 • B p.1 p.2) =
        -(fun p : ℝ × E => q p.1 p.2 • B p.1 p.2) := by ext p; simp
    rw [he]
    exact hweak.flux_locallyIntegrable.neg
  · have he : (fun p : ℝ × E => -q p.1 p.2 * d p.1 p.2) =
        -(fun p : ℝ × E => q p.1 p.2 * d p.1 p.2) := by ext p; simp
    rw [he]
    exact hweak.correction_locallyIntegrable.neg
  · intro φ hφ hc hs
    simp only [neg_mul, integral_neg, hweak.equation φ hφ hc hs, neg_zero]

/-- The sharp essential initial bound controls later weak-solution slices.
The conclusion has almost-everywhere initial and later times. Bounded
chosen representatives and spatially Lipschitz drift are still hypotheses. -/
theorem weak_solution_abs_comparison
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {L : ℝ≥0} {U P D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hB : ∀ u, LipschitzWith L (B u))
    (hd : ∀ u, LocallyIntegrable (d u) μ) (hq : ∀ u, LocallyIntegrable (q u) μ)
    (hqd : ∀ u, LocallyIntegrable (fun y => q u y * d u y) μ)
    (hBb : ∀ u y, ‖B u y‖ ≤ P) (hdb : ∀ u y, |d u y| ≤ D)
    (hqb : ∀ u y, |q u y| ≤ U) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M := by
  have hu := weak_solution_upper_comparison hab hδ hweak hBm hdm hqm
    hB hd hq hqd hBb hdb hqb hD hU
  have hl := weak_solution_upper_comparison hab hδ (weak_solution_neg hweak)
    hBm hdm hqm.neg hB hd (fun u => (hq u).neg)
    (fun u => by
      have he : (fun y => -q u y * d u y) = -(fun y => q u y * d u y) := by ext y; simp
      rw [he]
      exact (hqd u).neg)
    hBb hdb (fun u y => by simpa only [abs_neg] using hqb u y) hD hU
  filter_upwards [hu, hl] with s hsu hsl
  intro M hM hsM
  have hsMneg : ∀ᵐ x ∂μ, |-q s x| ≤ M := by simpa only [abs_neg] using hsM
  filter_upwards [hsu M hM hsM, hsl M hM hsMneg] with t htu htl
  filter_upwards [htu, htl] with x hxu hxl
  exact abs_le.mpr ⟨by linarith, hxu⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVComparisonLimit
