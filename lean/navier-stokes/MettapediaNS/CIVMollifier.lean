import MettapediaNS.CIVTransportConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Normalized smoothing for the CIV comparison argument

The spatial commutator estimates use a genuine family of nonnegative,
unit-mass smooth kernels. We reuse Mathlib's normalized `ContDiffBump`
with inner radius ε and outer radius 2ε. Fixed shape gives uniform
amplitude and weighted-derivative bounds, and convolution recovers every
locally integrable scalar almost everywhere.

This instantiates the spatial regularization in Constantin--Ignatova--Vicol,
arXiv:2609.20803v2, Lemma 3.3. Weak time traces and the partially diffusive
comparison argument remain separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMollifier

open Set Filter Function MeasureTheory ContinuousLinearMap Metric
open scoped Topology Convolution NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A fixed-shape bump: the inner/outer radius ratio is always one half. -/
def bump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E) where
  rIn := ε
  rOut := 2 * ε
  rIn_pos := hε
  rIn_lt_rOut := by linarith

/-- The actual smooth kernel, normalized with respect to the spatial measure. -/
def kernel (μ : Measure E) (ε : ℝ) (hε : 0 < ε) : E → ℝ :=
  (bump ε hε).normed μ

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem kernel_smooth (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (kernel μ ε hε) := (bump ε hε).contDiff_normed

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem kernel_nonneg (ε : ℝ) (hε : 0 < ε) (z : E) :
    0 ≤ kernel μ ε hε z := (bump ε hε).nonneg_normed z

theorem kernel_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ z, kernel μ ε hε z ∂μ) = 1 := (bump ε hε).integral_normed

theorem kernel_tsupport (ε : ℝ) (hε : 0 < ε) :
    tsupport (kernel μ ε hε) = closedBall (0 : E) (2 * ε) :=
  (bump ε hε).tsupport_normed_eq

omit [MeasurableSpace E] [BorelSpace E] in
private theorem bump_scale (ε : ℝ) (hε : 0 < ε) (z : E) :
    bump (E := E) ε hε z = bump (E := E) 1 zero_lt_one (ε⁻¹ • z) := by
  simp [ContDiffBump.apply, bump, hε.ne']

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_unit_lipschitz :
    ∃ L : ℝ≥0, LipschitzWith L (bump (E := E) 1 zero_lt_one) := by
  have hs : ContDiff ℝ 1 (bump (E := E) 1 zero_lt_one) := (bump 1 zero_lt_one).contDiff
  obtain ⟨C, hC⟩ := (hs.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((bump (E := E) 1 zero_lt_one).hasCompactSupport.fderiv ℝ)
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨L, lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable one_ne_zero) ?_⟩
  intro z
  exact_mod_cast (hC z).trans (le_max_left C 0)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem bump_lipschitz {L : ℝ≥0}
    (hL : LipschitzWith L (bump (E := E) 1 zero_lt_one)) (ε : ℝ) (hε : 0 < ε) :
    LipschitzWith ⟨(L : ℝ) / ε, div_nonneg L.coe_nonneg hε.le⟩ (bump (E := E) ε hε) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [bump_scale ε hε x, bump_scale ε hε y]
  change _ ≤ ((L : ℝ) / ε) * ‖x - y‖
  have h := lipschitzWith_iff_norm_sub_le.mp hL (ε⁻¹ • x) (ε⁻¹ • y)
  simpa only [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε,
    div_eq_mul_inv, mul_assoc] using h

private theorem kernel_derivative_bound {L : ℝ≥0}
    (hL : LipschitzWith L (bump (E := E) 1 zero_lt_one)) (ε : ℝ) (hε : 0 < ε) (z : E) :
    ‖fderiv ℝ (kernel μ ε hε) z‖ ≤
      (∫ y, bump (E := E) ε hε y ∂μ)⁻¹ * ((L : ℝ) / ε) := by
  have he : kernel μ ε hε =
      (∫ y, bump (E := E) ε hε y ∂μ)⁻¹ • (bump (E := E) ε hε : E → ℝ) := by
    ext y
    simp [kernel, ContDiffBump.normed_def, div_eq_mul_inv, mul_comm]
  have hs : ContDiff ℝ 1 (bump (E := E) ε hε) := (bump ε hε).contDiff
  rw [he, fderiv_const_smul (hs.differentiable one_ne_zero).differentiableAt,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (bump ε hε).integral_pos]
  exact mul_le_mul_of_nonneg_left
    (norm_fderiv_le_of_lipschitz ℝ (bump_lipschitz hL ε hε))
    (inv_nonneg.mpr (bump ε hε).integral_pos.le)

/-- The dimensionless kernel bounds are derived from one fixed smooth
shape. The same constant works at every positive radius and every center. -/
theorem exists_scaled_bounds : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε (hε : 0 < ε) (x z : E),
    |kernel μ ε hε z| ≤ A / μ.real (closedBall x (2 * ε)) ∧
    ‖fderiv ℝ (kernel μ ε hε) z‖ * ‖z‖ ≤ A / μ.real (closedBall x (2 * ε)) := by
  obtain ⟨L, hL⟩ := exists_unit_lipschitz (E := E)
  let C : ℝ := 2 ^ Module.finrank ℝ E
  have hC : 0 ≤ C := pow_nonneg (by norm_num) _
  refine ⟨C * (1 + 2 * (L : ℝ)), mul_nonneg hC (by positivity), ?_⟩
  intro ε hε x z
  rw [Measure.addHaar_real_closedBall_center μ x]
  have hvol : 0 ≤ μ.real (closedBall (0 : E) (2 * ε)) := measureReal_nonneg
  have hη : ∀ y : E, kernel μ ε hε y ≤ C / μ.real (closedBall (0 : E) (2 * ε)) :=
    fun y => (bump ε hε).normed_le_div_measure_closedBall_rOut μ 2 le_rfl y
  have hI : (∫ y, bump (E := E) ε hε y ∂μ)⁻¹ ≤
      C / μ.real (closedBall (0 : E) (2 * ε)) := by
    have hone : bump (E := E) ε hε (0 : E) = 1 :=
      (bump ε hε).one_of_mem_closedBall (mem_closedBall_self hε.le)
    simpa only [kernel, ContDiffBump.normed_def, hone, one_div] using hη 0
  constructor
  · rw [abs_of_nonneg (kernel_nonneg ε hε z)]
    apply (hη z).trans
    apply div_le_div_of_nonneg_right _ hvol
    nlinarith [L.coe_nonneg]
  · by_cases hz : z ∈ tsupport (kernel μ ε hε)
    · have hzn : ‖z‖ ≤ 2 * ε := by
        simpa only [kernel_tsupport, mem_closedBall, dist_zero_right] using hz
      have hIpos : 0 ≤ (∫ y, bump (E := E) ε hε y ∂μ)⁻¹ :=
        inv_nonneg.mpr (bump ε hε).integral_pos.le
      calc
        ‖fderiv ℝ (kernel μ ε hε) z‖ * ‖z‖ ≤
            ((∫ y, bump (E := E) ε hε y ∂μ)⁻¹ * ((L : ℝ) / ε)) * (2 * ε) :=
          mul_le_mul (kernel_derivative_bound hL ε hε z) hzn (norm_nonneg _)
            (mul_nonneg hIpos (div_nonneg L.coe_nonneg hε.le))
        _ = (2 * (L : ℝ)) * (∫ y, bump (E := E) ε hε y ∂μ)⁻¹ := by
          field_simp [hε.ne']
        _ ≤ (2 * (L : ℝ)) * (C / μ.real (closedBall (0 : E) (2 * ε))) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
        _ ≤ C * (1 + 2 * (L : ℝ)) / μ.real (closedBall (0 : E) (2 * ε)) := by
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hvol
          nlinarith
    · rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero, zero_mul]
      exact div_nonneg (mul_nonneg hC (by positivity)) hvol

private theorem scalar_convolution_comm (f g : E → ℝ) :
    f ⋆[lsmul ℝ ℝ, μ] g = g ⋆[lsmul ℝ ℝ, μ] f := by
  ext x
  conv_lhs => rw [convolution_eq_swap]
  conv_rhs => rw [convolution_def]
  simp only [lsmul_apply, smul_eq_mul, mul_comm]

/-- Normalization supplies recovery of the original locally integrable
scalar, in the convolution order used by the transport commutator. -/
theorem ae_tendsto_convolution {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {q : E → ℝ} (hq : LocallyIntegrable q μ) :
    ∀ᵐ x ∂μ, Tendsto (fun i => (q ⋆[lsmul ℝ ℝ, μ] kernel μ (r i) (hrpos i)) x)
      l (𝓝 (q x)) := by
  have houter : Tendsto (fun i => (bump (E := E) (r i) (hrpos i)).rOut) l (𝓝 0) := by
    simpa only [bump, mul_zero] using hr.const_mul 2
  have hratio : ∀ᶠ i in l, (bump (E := E) (r i) (hrpos i)).rOut ≤
      2 * (bump (E := E) (r i) (hrpos i)).rIn := Eventually.of_forall fun _ => le_rfl
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable houter hratio hq
  filter_upwards [h] with x hx
  simpa only [kernel, scalar_convolution_comm q] using hx

/-- A positive unit-mass kernel preserves the scalar's uniform bound. -/
theorem convolution_bound (ε : ℝ) (hε : 0 < ε) {q : E → ℝ} {M : ℝ}
    (hq : LocallyIntegrable q μ) (hM : 0 ≤ M) (hqb : ∀ y, |q y| ≤ M) (x : E) :
    |(q ⋆[lsmul ℝ ℝ, μ] kernel μ ε hε) x| ≤ M := by
  rw [scalar_convolution_comm q]
  have hb := dist_convolution_le (μ := μ) (f := kernel μ ε hε) (g := q)
    (x₀ := x) (z₀ := (0 : ℝ)) hM
    (by rw [kernel, (bump ε hε).support_normed_eq])
    (kernel_nonneg ε hε) (kernel_integral ε hε) hq.aestronglyMeasurable
    (fun y _ => by simpa only [dist_zero_right, Real.norm_eq_abs] using hqb y)
  simpa only [dist_zero_right, Real.norm_eq_abs] using hb

/-- For bounded scalars, the concrete mollification recovers the field
in local mean square as well as almost everywhere. -/
theorem tendsto_integral_sq_convolution_sub {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {q : E → ℝ} {M : ℝ} {s : Set E}
    (hq : LocallyIntegrable q μ) (hM : 0 ≤ M) (hqb : ∀ y, |q y| ≤ M)
    (hfin : μ s ≠ ⊤) :
    Tendsto (fun i => ∫ x in s,
      ((q ⋆[lsmul ℝ ℝ, μ] kernel μ (r i) (hrpos i)) x - q x)^2 ∂μ) l (𝓝 0) := by
  let F : ι → E → ℝ := fun i x =>
    (q ⋆[lsmul ℝ ℝ, μ] kernel μ (r i) (hrpos i)) x - q x
  have hFm : ∀ i, AEStronglyMeasurable (F i) μ := fun i =>
    ((bump (r i) (hrpos i)).hasCompactSupport_normed.continuous_convolution_right (lsmul ℝ ℝ) hq
      (kernel_smooth (r i) (hrpos i)).continuous).aestronglyMeasurable.sub
      hq.aestronglyMeasurable
  have hFb : ∀ i x, |F i x| ≤ 2 * M := by
    intro i x
    exact (abs_sub _ _).trans (by
      have hk := convolution_bound (r i) (hrpos i) hq hM hqb x
      linarith [hqb x])
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict s) (l := l)
    (F := fun i x => (F i x)^2) (f := fun _ => (0 : ℝ)) (fun _ => (2 * M)^2)
    (Eventually.of_forall fun i => (hFm i).restrict.pow 2)
    (Eventually.of_forall fun i => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFb i x) 2)
    (integrableOn_const (C := (2 * M)^2) hfin) ?_
  · simpa only [integral_zero] using h
  filter_upwards [ae_restrict_of_ae (ae_tendsto_convolution hrpos hr hq)] with x hx
  simpa only [F, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
    (hx.sub (tendsto_const_nhds : Tendsto (fun _ : ι => q x) l (𝓝 (q x)))).pow 2

open CIVTransportCommutator

/-- Concrete spatial smoothing error for a bounded weakly transported
scalar: all kernel estimates follow from the constructed family. -/
theorem tendsto_integral_sq_commutator {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {B : E → E} {d q : E → ℝ} {L : ℝ≥0} {D M : ℝ} {s : Set E}
    (hB : LipschitzWith L B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hd : LocallyIntegrable d μ) (hdb : ∀ y, |d y| ≤ D)
    (hdiv : HasWeakDivergence B d μ) (hq : LocallyIntegrable q μ)
    (hqb : ∀ y, |q y| ≤ M) (hfin : μ s ≠ ⊤) :
    Tendsto (fun i => ∫ x in s,
      (transportCommutator (μ := μ) B d (kernel μ (r i) (hrpos i)) q x)^2 ∂μ)
      l (𝓝 0) := by
  obtain ⟨A, hA, hb⟩ := exists_scaled_bounds (μ := μ)
  have houter : Tendsto (fun i => 2 * r i) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hr.const_mul 2,
      Eventually.of_forall fun i => mul_pos (zero_lt_two : (0 : ℝ) < 2) (hrpos i)⟩
  exact tendsto_integral_sq_transportCommutator hB hD hA hM hd hdb hdiv hq hqb
    (fun i => (bump (r i) (hrpos i)).contDiff_normed)
    (fun i => (kernel_tsupport (μ := μ) (r i) (hrpos i)).subset) houter
    (fun i x z => (hb (r i) (hrpos i) x z).1)
    (fun i x z => (hb (r i) (hrpos i) x z).2) hfin

end Mettapedia.FluidDynamics.NavierStokes.CIVMollifier
