import MettapediaNS.CIVTransportCommutator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence of the actual transport commutator

The spatial regularization step of Constantin--Ignatova--Vicol,
arXiv:2609.20803v2, Lemma 3.3. A Lipschitz drift and its bounded weak
divergence act on a merely locally integrable scalar. Compact smoothing
kernels have shrinking support and the usual dimensionless bounds on
their amplitude and weighted derivative. No derivative of the scalar
and no divergence-free assumption on the lifted drift are used.

The distributional time equation, its time traces and the positive-part
energy comparison are not assertions of this module.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVTransportCommutator

open Set Filter Function MeasureTheory ContinuousLinearMap
open scoped Topology Convolution NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem locallyIntegrable_mul_bounded {q d : E → ℝ} {D : ℝ}
    (hq : LocallyIntegrable q μ) (hd : LocallyIntegrable d μ)
    (hdb : ∀ y, |d y| ≤ D) : LocallyIntegrable (fun y => q y * d y) μ := by
  intro x
  obtain ⟨s, hs, hi⟩ := hq x
  refine ⟨s, hs, hi.mul_bdd (c := D) hd.aestronglyMeasurable.restrict ?_⟩
  exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hdb y

/-- The actual derivative/weak-transport commutator tends to zero at
almost every spatial point. Its kernel cancellation is derived from the
weak divergence equation, rather than assumed for an unrelated kernel. -/
theorem ae_tendsto_transportCommutator {ι : Type*} {l : Filter ι}
    {B : E → E} {d q : E → ℝ} {η : ι → E → ℝ} {r : ι → ℝ}
    {L : ℝ≥0} {D A : ℝ}
    (hB : LipschitzWith L B) (hD : 0 ≤ D)
    (hd : LocallyIntegrable d μ) (hdb : ∀ y, |d y| ≤ D)
    (hdiv : HasWeakDivergence B d μ) (hq : LocallyIntegrable q μ)
    (hη : ∀ i, ContDiff ℝ 1 (η i))
    (hs : ∀ i, tsupport (η i) ⊆ Metric.closedBall (0 : E) (r i))
    (hr : Tendsto r l (𝓝[>] 0))
    (hη₀ : ∀ i x z, |η i z| ≤ A / μ.real (Metric.closedBall x (r i)))
    (hη₁ : ∀ i x z, ‖fderiv ℝ (η i) z‖ * ‖z‖ ≤
      A / μ.real (Metric.closedBall x (r i))) :
    ∀ᵐ x ∂μ, Tendsto (fun i => transportCommutator (μ := μ) B d (η i) q x)
      l (𝓝 0) := by
  have hc : ∀ i, HasCompactSupport (η i) := fun i =>
    (isCompact_closedBall (0 : E) (r i)).of_isClosed_subset (isClosed_tsupport _) (hs i)
  have hqd := locallyIntegrable_mul_bounded hq hd hdb
  have hk : ∀ i x, Integrable (transportKernel B d (η i) x) μ := by
    intro i x
    simpa only [mul_one] using integrable_transportKernel_mul hB.continuous (hη i) (hc i)
      (locallyIntegrable_const (1 : ℝ)) (by simpa only [one_mul] using hd) x
  have hb : ∀ i x y, |transportKernel B d (η i) x y| ≤
      (A * ((L : ℝ) + D)) / μ.real (Metric.closedBall x (r i)) := by
    intro i x y
    apply transportKernel_bound L.coe_nonneg hD ?_ hdb (hη₀ i x) (hη₁ i x)
    intro z w
    simpa only [dist_eq_norm] using hB.dist_le_mul z w
  have hlim := ae_tendsto_integral_cancellation hq hr hk
    (fun i x => integrable_transportKernel_mul hB.continuous (hη i) (hc i) hq hqd x)
    (fun i x => transportKernel_integral_zero hB.continuous hd hdiv (hη i) (hc i) x)
    (fun i x => support_transportKernel_subset (hs i) x) hb
  filter_upwards [hlim] with x hx
  exact hx.congr' (Eventually.of_forall fun i =>
    (transportCommutator_eq_integral hB.continuous (hη i) (hc i) hq hqd x).symm)

/-- The kernel pairing is measurable as a function of its observation
point, including for a merely measurable weak divergence and scalar. -/
theorem aestronglyMeasurable_transportKernel_pairing {B : E → E} {d η q : E → ℝ}
    (hB : Continuous B) (hη : ContDiff ℝ 1 η)
    (hd : LocallyIntegrable d μ) (hq : LocallyIntegrable q μ) :
    AEStronglyMeasurable (fun x => ∫ y, transportKernel B d η x y * q y ∂μ) μ := by
  have hfirst : Continuous (fun p : E × E => fderiv ℝ η (p.1 - p.2) (B p.1 - B p.2)) :=
    ((hη.continuous_fderiv one_ne_zero).comp (continuous_fst.sub continuous_snd)).clm_apply
      ((hB.comp continuous_fst).sub (hB.comp continuous_snd))
  have heta : Continuous (fun p : E × E => η (p.1 - p.2)) :=
    hη.continuous.comp (continuous_fst.sub continuous_snd)
  have hm : AEStronglyMeasurable
      (fun p : E × E => transportKernel B d η p.1 p.2 * q p.2) (μ.prod μ) :=
    (hfirst.aestronglyMeasurable.add
      (heta.aestronglyMeasurable.mul hd.aestronglyMeasurable.comp_snd)).mul
      hq.aestronglyMeasurable.comp_snd
  exact hm.integral_prod_right'

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A bounded scalar gives a uniform bound on its compact kernel pairing. -/
theorem integral_mul_bound {k q : E → ℝ} {s : Set E} {C M : ℝ}
    (hfin : μ s ≠ ⊤) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hsupp : Function.support k ⊆ s)
    (hk : ∀ y, |k y| ≤ C / μ.real s) (hq : ∀ y, |q y| ≤ M) :
    |∫ y, k y * q y ∂μ| ≤ C * M := by
  have hout : ∀ y, y ∉ s → |k y * q y| = 0 := by
    intro y hy
    have hk0 : k y = 0 := by
      by_contra hn
      exact hy (hsupp hn)
    simp [hk0]
  calc
    _ ≤ ∫ y, |k y * q y| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => k y * q y)
    _ = ∫ y in s, |k y * q y| ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
    _ ≤ ∫ _ in s, C / μ.real s * M ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => abs_nonneg _))
        (integrableOn_const (C := C / μ.real s * M) hfin) (Eventually.of_forall (fun y => ?_))
      dsimp
      rw [abs_mul]
      exact mul_le_mul (hk y) (hq y) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul]
      by_cases hv : μ.real s = 0
      · simp only [hv, zero_mul]
        exact mul_nonneg hC hM
      · exact le_of_eq (by field_simp)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A uniformly bounded measurable family which vanishes almost everywhere
has vanishing squared integral on every finite-measure region. -/
private theorem tendsto_integral_sq_of_bounded_ae {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → E → ℝ} {s : Set E} {K : ℝ}
    (hfin : μ s ≠ ⊤) (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hbound : ∀ i x, |F i x| ≤ K)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in s, (F i x)^2 ∂μ) l (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict s) (l := l)
    (F := fun i x => (F i x)^2) (f := fun _ => (0 : ℝ)) (fun _ => K^2)
    (Eventually.of_forall fun i => (hF i).restrict.pow 2)
    (Eventually.of_forall fun i => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc
        (F i x)^2 = |F i x|^2 := (sq_abs _).symm
        _ ≤ K^2 := pow_le_pow_left₀ (abs_nonneg _) (hbound i x) 2)
    (integrableOn_const (C := K^2) hfin) ?_
  · simpa only [integral_zero] using h
  filter_upwards [ae_restrict_of_ae hlim] with x hx
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hx.pow 2

/-- Uniform scalar bound for the actual transport commutator. The bound
is independent of the smoothing radius. -/
theorem transportCommutator_bound {B : E → E} {d η q : E → ℝ} {r : ℝ}
    {L : ℝ≥0} {D A M : ℝ}
    (hB : LipschitzWith L B) (hD : 0 ≤ D) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hd : LocallyIntegrable d μ) (hdb : ∀ y, |d y| ≤ D)
    (hq : LocallyIntegrable q μ) (hqb : ∀ y, |q y| ≤ M)
    (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ Metric.closedBall (0 : E) r)
    (hη₀ : ∀ x z, |η z| ≤ A / μ.real (Metric.closedBall x r))
    (hη₁ : ∀ x z, ‖fderiv ℝ η z‖ * ‖z‖ ≤ A / μ.real (Metric.closedBall x r))
    (x : E) : |transportCommutator (μ := μ) B d η q x| ≤ A * ((L : ℝ) + D) * M := by
  have hc : HasCompactSupport η :=
    (isCompact_closedBall (0 : E) r).of_isClosed_subset (isClosed_tsupport _) hs
  rw [transportCommutator_eq_integral hB.continuous hη hc hq
    (locallyIntegrable_mul_bounded hq hd hdb) x]
  apply integral_mul_bound (isCompact_closedBall x r).measure_lt_top.ne
    (mul_nonneg hA (add_nonneg L.coe_nonneg hD)) hM (support_transportKernel_subset hs x) ?_ hqb
  intro y
  apply transportKernel_bound L.coe_nonneg hD ?_ hdb (hη₀ x) (hη₁ x)
  intro z w
  simpa only [dist_eq_norm] using hB.dist_le_mul z w

/-- Spatial L2 convergence for the actual transport commutator on every
finite-measure region. The transported scalar may be only bounded and
locally integrable. This is the spatial error required by weak comparison. -/
theorem tendsto_integral_sq_transportCommutator {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {B : E → E} {d q : E → ℝ} {η : ι → E → ℝ} {r : ι → ℝ}
    {L : ℝ≥0} {D A M : ℝ} {s : Set E}
    (hB : LipschitzWith L B) (hD : 0 ≤ D) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hd : LocallyIntegrable d μ) (hdb : ∀ y, |d y| ≤ D)
    (hdiv : HasWeakDivergence B d μ) (hq : LocallyIntegrable q μ)
    (hqb : ∀ y, |q y| ≤ M)
    (hη : ∀ i, ContDiff ℝ 1 (η i))
    (hs : ∀ i, tsupport (η i) ⊆ Metric.closedBall (0 : E) (r i))
    (hr : Tendsto r l (𝓝[>] 0))
    (hη₀ : ∀ i x z, |η i z| ≤ A / μ.real (Metric.closedBall x (r i)))
    (hη₁ : ∀ i x z, ‖fderiv ℝ (η i) z‖ * ‖z‖ ≤ A / μ.real (Metric.closedBall x (r i)))
    (hfin : μ s ≠ ⊤) :
    Tendsto (fun i => ∫ x in s, (transportCommutator (μ := μ) B d (η i) q x)^2 ∂μ)
      l (𝓝 0) := by
  have hc : ∀ i, HasCompactSupport (η i) := fun i =>
    (isCompact_closedBall (0 : E) (r i)).of_isClosed_subset (isClosed_tsupport _) (hs i)
  have hqd := locallyIntegrable_mul_bounded hq hd hdb
  have hm : ∀ i, AEStronglyMeasurable (transportCommutator (μ := μ) B d (η i) q) μ := by
    intro i
    have hi := aestronglyMeasurable_transportKernel_pairing hB.continuous (hη i) hd hq
    apply hi.congr
    exact Eventually.of_forall fun x =>
      (transportCommutator_eq_integral hB.continuous (hη i) (hc i) hq hqd x).symm
  exact tendsto_integral_sq_of_bounded_ae hfin hm
    (fun i x => transportCommutator_bound hB hD hA hM hd hdb hq hqb
      (hη i) (hs i) (hη₀ i) (hη₁ i) x)
    (ae_tendsto_transportCommutator hB hD hd hdb hdiv hq hη hs hr hη₀ hη₁)

end Mettapedia.FluidDynamics.NavierStokes.CIVTransportCommutator
