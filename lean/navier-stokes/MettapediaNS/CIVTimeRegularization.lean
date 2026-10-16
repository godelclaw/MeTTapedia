import MettapediaNS.CIVWeakTimeEquation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Time regularization of the CIV weak equation

The scalar time equation obtained by spatial smoothing is still weak.
Testing it against a translated compact time kernel identifies the actual
derivative of a second convolution. A uniform bound on the weak derivative
then gives a Lipschitz representative on each strictly interior interval.

This is the time-regularization step in Constantin--Ignatova--Vicol,
arXiv:2609.20803v2, Lemma 3.3. The spatial representative, its common initial
trace, and the positive-part energy estimate are separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVTimeRegularization

open Set Filter Function MeasureTheory ContinuousLinearMap Metric
open CIVMollifier CIVWeakTimeEquation CIVPartialDiffusion CIVTransportCommutator
open scoped Topology ContDiff Convolution NNReal

/-- The distributional time derivative, with compact tests inside the
specified time domain. Integrability is supplied by the consuming theorems. -/
def HasWeakDerivativeOn (I : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ I →
    (∫ t, f t * deriv ζ t + g t * ζ t) = 0

/-- The product-test PDE theorem supplies the actual scalar weak derivative
at every spatial observation. No time derivative of the scalar is assumed. -/
theorem weakDerivative_spatial_convolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {n : ℕ} {I : Set ℝ} {V : Fin n → E}
    {B : ℝ → E → E} {d q : ℝ → E → ℝ}
    (hweak : WeakSolutionOn I V B d q μ)
    (hB : ∀ t, Continuous (B t)) (hq : ∀ t, LocallyIntegrable (q t) μ)
    (hqd : ∀ t, LocallyIntegrable (fun y => q t y * d t y) μ)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : E) :
    HasWeakDerivativeOn I (fun t => (q t ⋆[lsmul ℝ ℝ, μ] η) x)
      (fun t => partialLaplacian V (q t ⋆[lsmul ℝ ℝ, μ] η) x -
        smoothedTransport (μ := μ) (B t) (d t) η (q t) x) := by
  intro ζ hζ hζc hζI
  exact convolution_weak_time_equation hweak hB hq hqd hη hc hζ hζc hζI x

/-- A translated time test identifies the genuine derivative of the
convolution, provided its support stays inside the weak-equation domain. -/
theorem hasDerivAt_convolution_of_weak {I : Set ℝ} {f g η : ℝ → ℝ}
    (hweak : HasWeakDerivativeOn I f g)
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (t : ℝ)
    (hs : tsupport (fun s => η (t - s)) ⊆ I) :
    HasDerivAt (f ⋆[lsmul ℝ ℝ] η) ((g ⋆[lsmul ℝ ℝ] η) t) t := by
  let ζ : ℝ → ℝ := fun s => η (t - s)
  have hζ : ContDiff ℝ ∞ ζ := hη.comp (contDiff_const.sub contDiff_id)
  have hζc : HasCompactSupport ζ := hc.comp_homeomorph (Homeomorph.subLeft t)
  have hd (s : ℝ) : deriv ζ s = -deriv η (t - s) := by
    have h := ((hη.differentiable (by simp) (t - s)).hasDerivAt).comp s
      ((hasDerivAt_id s).const_sub t)
    simpa [ζ, Function.comp_def] using h.deriv
  have hi₁ : Integrable (fun s => f s * deriv η (t - s)) := by
    simpa only [smul_eq_mul, mul_comm, Function.comp_def, Pi.sub_apply, id_eq] using
      hf.integrable_smul_left_of_hasCompactSupport
        ((hη.continuous_deriv (by simp)).comp (continuous_const.sub continuous_id))
        (hc.deriv.comp_homeomorph (Homeomorph.subLeft t))
  have hi₂ : Integrable (fun s => g s * η (t - s)) := by
    simpa only [smul_eq_mul, mul_comm] using
      hg.integrable_smul_left_of_hasCompactSupport hζ.continuous hζc
  have heq := hweak ζ hζ hζc hs
  simp only [hd, ζ, mul_neg] at heq
  have hineg : Integrable (fun s => -(f s * deriv η (t - s))) := hi₁.neg
  rw [integral_add hineg hi₂, integral_neg] at heq
  have hid : (f ⋆[lsmul ℝ ℝ] deriv η) t = (g ⋆[lsmul ℝ ℝ] η) t := by
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    linarith
  have h := hc.hasDerivAt_convolution_right (lsmul ℝ ℝ) hf (hη.of_le (by simp)) t
  rwa [hid] at h

private theorem reflected_kernel_support (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    tsupport (fun s => kernel (volume : Measure ℝ) ε hε (t - s)) ⊆
      closedBall t (2 * ε) := by
  intro s hs
  have h := tsupport_comp_subset_preimage (kernel (volume : Measure ℝ) ε hε)
    (continuous_const.sub continuous_id) hs
  have hb := kernel_tsupport (μ := (volume : Measure ℝ)) ε hε
  rw [hb] at h
  change dist (t - s) 0 ≤ 2 * ε at h
  simpa only [mem_closedBall, Real.dist_eq, sub_zero, abs_sub_comm] using h

/-- A bounded weak derivative yields uniformly Lipschitz time smoothings
on a convex set whose kernel supports stay inside the equation domain. -/
theorem lipschitzOnWith_convolution_of_weak {I J : Set ℝ} {f g : ℝ → ℝ} {C : ℝ≥0}
    (hweak : HasWeakDerivativeOn I f g)
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (hgb : ∀ t, |g t| ≤ C) (hJ : Convex ℝ J)
    (ε : ℝ) (hε : 0 < ε) (hJI : ∀ t ∈ J, closedBall t (2 * ε) ⊆ I) :
    LipschitzOnWith C (f ⋆[lsmul ℝ ℝ] kernel volume ε hε) J := by
  have hd (t : ℝ) (ht : t ∈ J) := hasDerivAt_convolution_of_weak hweak hf hg
    (kernel_smooth ε hε) ((bump ε hε).hasCompactSupport_normed (μ := volume)) t
    ((reflected_kernel_support ε hε t).trans (hJI t ht))
  apply hJ.lipschitzOnWith_of_nnnorm_deriv_le (fun t ht => (hd t ht).differentiableAt)
  intro t ht
  rw [(hd t ht).deriv]
  exact_mod_cast convolution_bound (μ := (volume : Measure ℝ)) ε hε hg C.coe_nonneg hgb t

/-- A weak derivative bounded on the real line gives a Lipschitz
representative on every interval with a positive margin inside the weak
equation's domain. Values outside that domain need not obey the equation. -/
theorem exists_lipschitz_representative_of_weak {a b δ : ℝ} (hδ : 0 < δ)
    {f g : ℝ → ℝ} {C : ℝ≥0}
    (hweak : HasWeakDerivativeOn (Ioo (a - δ) (b + δ)) f g)
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (hgb : ∀ t, |g t| ≤ C) :
    ∃ F : ℝ → ℝ, LipschitzWith C F ∧ f =ᵐ[volume.restrict (Icc a b)] F := by
  let r : ℕ → ℝ := fun n => (δ / 4) * (1 / ((n : ℝ) + 1))
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 4)
  let fn : ℕ → ℝ → ℝ := fun n => f ⋆[lsmul ℝ ℝ] kernel volume (r n) (hrpos n)
  have hsmall (n : ℕ) : 2 * r n < δ := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hn
    dsimp [r]
    nlinarith
  have hfn (n : ℕ) : LipschitzOnWith C (fn n) (Icc a b) := by
    apply lipschitzOnWith_convolution_of_weak hweak hf hg hgb (convex_Icc a b)
      (r n) (hrpos n)
    intro t ht s hs
    have hdist : |s - t| ≤ 2 * r n := by simpa only [mem_closedBall, Real.dist_eq] using hs
    rcases abs_le.mp hdist with ⟨hl, hu⟩
    exact ⟨by linarith [ht.1, hsmall n], by linarith [ht.2, hsmall n]⟩
  have hae := ae_tendsto_convolution (μ := (volume : Measure ℝ)) hrpos hr hf
  let G : Set ℝ := {t | Tendsto (fun n => fn n t) atTop (𝓝 (f t))} ∩ Icc a b
  have hG : LipschitzOnWith C f G := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    exact le_of_tendsto (hs.1.dist ht.1)
      (Eventually.of_forall fun n => (hfn n).dist_le_mul s hs.2 t ht.2)
  obtain ⟨F, hF, hEq⟩ := hG.extend_real
  refine ⟨F, hF, ?_⟩
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t ht htJ
  exact hEq ⟨ht, htJ⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVTimeRegularization
