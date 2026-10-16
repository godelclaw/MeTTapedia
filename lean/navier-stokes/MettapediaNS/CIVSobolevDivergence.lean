import MettapediaNS.CIVSobolevComparison
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Weak divergence from the bounded weak spatial derivative

The comparison argument tests divergence against compact C1 multipliers.
Sobolev data initially provide identities against smooth tests. Actual
spatial mollification and dominated convergence extend those identities
to C1 tests. Contracting the weak derivative in an orthonormal basis then
identifies its trace with the weak divergence used by comparison.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSobolevDivergence

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVSobolevRepresentative CIVMollifier CIVTransportCommutator
open scoped Topology NNReal ContDiff Convolution InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Bounded Sobolev data satisfy the same weak derivative identity against
compact C1 tests. The extension follows from actual smoothings of the field. -/
theorem weak_fderiv_identity_C1 {f : E → F} {g : E → E →L[ℝ] F}
    {C : ℝ≥0} {M : ℝ}
    (hw : HasWeakFDeriv f g μ) (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M)
    (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ C)
    (v : E) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, (fderiv ℝ φ x v) • f x + φ x • g x v ∂μ) = 0 := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let fn : ℕ → E → F := fun n => f ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ (r n) (hrpos n)
  let gn : ℕ → E → F := fun n =>
    (fun y => g y v) ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ (r n) (hrpos n)
  have hgi : LocallyIntegrable (fun y => g y v) μ := by
    rw [← locallyIntegrableOn_univ] at hg ⊢
    exact (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hg
  have hfc (n : ℕ) : ContDiff ℝ ∞ (fn n) :=
    (bump (E := E) (r n) (hrpos n)).hasCompactSupport_normed.contDiff_convolution_right
      (lsmul ℝ ℝ).flip hf (kernel_smooth (r n) (hrpos n))
  have hgc (n : ℕ) : Continuous (gn n) :=
    (bump (E := E) (r n) (hrpos n)).hasCompactSupport_normed.continuous_convolution_right
      (lsmul ℝ ℝ).flip hgi (kernel_smooth (r n) (hrpos n)).continuous
  have hd (n : ℕ) (x : E) : fderiv ℝ (fn n) x v = gn n x :=
    fderiv_convolution_of_weak hw hf hg (kernel_smooth (r n) (hrpos n))
      (bump (r n) (hrpos n)).hasCompactSupport_normed x v
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφc := hc.fderiv_apply ℝ v
  have hfirst (n : ℕ) : Integrable (fun x => fderiv ℝ φ x v • fn n x) μ :=
    (hdφ.smul (hfc n).continuous).integrable_of_hasCompactSupport hdφc.smul_right
  have hsecond (n : ℕ) : Integrable (fun x => φ x • gn n x) μ :=
    (hφ.continuous.smul (hgc n)).integrable_of_hasCompactSupport hc.smul_right
  have he (n : ℕ) : (∫ x, fderiv ℝ φ x v • fn n x + φ x • gn n x ∂μ) = 0 := by
    rw [integral_add (hfirst n) (hsecond n)]
    have hsi : Integrable (fun x => φ x • fderiv ℝ (fn n) x v) μ := by
      simpa only [hd] using hsecond n
    have hi := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (hfirst n) hsi
      ((hφ.continuous.smul (hfc n).continuous).integrable_of_hasCompactSupport hc.smul_right)
      (fun _ _ => hφ.differentiable one_ne_zero |>.differentiableAt)
      (fun _ _ => (hfc n).differentiable (by simp) |>.differentiableAt)
    simp only [hd] at hi
    rw [hi, add_neg_cancel]
  let bound : E → ℝ := fun x =>
    ‖fderiv ℝ φ x v‖ * M + ‖φ x‖ * ((C : ℝ) * ‖v‖)
  have hbound : Integrable bound μ :=
    ((hdφ.integrable_of_hasCompactSupport hdφc).norm.mul_const M).add
      ((hφ.continuous.integrable_of_hasCompactSupport hc).norm.mul_const _)
  have hfn (n : ℕ) (x : E) : ‖fn n x‖ ≤ M :=
    convolution_norm_bound_of_ae (r n) (hrpos n) hfb x
  have hgn (n : ℕ) (x : E) : ‖gn n x‖ ≤ (C : ℝ) * ‖v‖ := by
    apply convolution_norm_bound_of_ae (r n) (hrpos n) _ x
    filter_upwards [hgb] with y hy
    exact (g y).le_of_opNorm_le hy v
  have hlim : Tendsto (fun n => ∫ x, fderiv ℝ φ x v • fn n x + φ x • gn n x ∂μ)
      atTop (𝓝 (∫ x, fderiv ℝ φ x v • f x + φ x • g x v ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence bound
      (fun n => ((hfirst n).add (hsecond n)).aestronglyMeasurable) hbound
    · intro n
      exact Eventually.of_forall fun x => (norm_add_le _ _).trans (by
        simp only [norm_smul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hfn n x) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hgn n x) (norm_nonneg _)))
    · filter_upwards [ae_tendsto_vector_convolution hrpos hr hf,
        ae_tendsto_vector_convolution hrpos hr hgi] with x hx hxg
      exact (tendsto_const_nhds.smul hx).add (tendsto_const_nhds.smul hxg)
  simp only [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

section Divergence

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
  {σ : Measure G} [σ.IsAddHaarMeasure]

/-- The trace of the bounded weak spatial derivative is the weak
divergence, including against the C1 multipliers used in comparison. -/
theorem hasWeakDivergence_trace {B : G → G} {g : G → G →L[ℝ] G}
    {C : ℝ≥0} {M : ℝ}
    (hw : HasWeakFDeriv B g σ) (hB : LocallyIntegrable B σ)
    (hg : LocallyIntegrable g σ) (hBb : ∀ᵐ x ∂σ, ‖B x‖ ≤ M)
    (hgb : ∀ᵐ x ∂σ, ‖g x‖ ≤ C) :
    HasWeakDivergence B (fun x => LinearMap.trace ℝ G (g x).toLinearMap) σ := by
  classical
  intro φ hφ hc
  let e := stdOrthonormalBasis ℝ G
  have hi (v : G) : Integrable (fun x => fderiv ℝ φ x v • B x + φ x • g x v) σ := by
    have hgi : LocallyIntegrable (fun x => g x v) σ := by
      rw [← locallyIntegrableOn_univ] at hg ⊢
      exact (ContinuousLinearMap.apply ℝ G v).locallyIntegrableOn_comp hg
    exact (hB.integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hc.fderiv_apply ℝ v)).add
      (hgi.integrable_smul_left_of_hasCompactSupport hφ.continuous hc)
  let f : Fin (Module.finrank ℝ G) → G → ℝ := fun i x =>
    fderiv ℝ φ x (e i) * ⟪e i, B x⟫_ℝ + φ x * ⟪e i, g x (e i)⟫_ℝ
  have hfi (i : Fin (Module.finrank ℝ G)) : Integrable (f i) σ := by
    simpa only [f, innerSL_apply_apply, inner_add_right, real_inner_smul_right] using
      (innerSL ℝ (e i)).integrable_comp (hi (e i))
  have he (i : Fin (Module.finrank ℝ G)) : (∫ x, f i x ∂σ) = 0 := by
    have h := (innerSL ℝ (e i)).integral_comp_comm (hi (e i))
    rw [weak_fderiv_identity_C1 hw hB hg hBb hgb (e i) hφ hc, map_zero] at h
    simpa only [f, innerSL_apply_apply, inner_add_right, real_inner_smul_right] using h
  have hex (x : G) : fderiv ℝ φ x (B x) +
      φ x * LinearMap.trace ℝ G (g x).toLinearMap = ∑ i, f i x := by
    rw [LinearMap.trace_eq_sum_inner _ e]
    have hb : fderiv ℝ φ x (B x) = ∑ i, fderiv ℝ φ x (e i) * ⟪e i, B x⟫_ℝ := by
      conv_lhs => rw [← e.sum_repr' (B x)]
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    rw [hb, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  simp_rw [hex]
  rw [integral_finsetSum _ (fun i _ => hfi i)]
  simp only [he, Finset.sum_const_zero]

omit [MeasurableSpace G] [BorelSpace G] in
/-- The derived divergence inherits the dimensional operator-norm bound. -/
theorem abs_trace_le_finrank_mul_norm (A : G →L[ℝ] G) :
    |LinearMap.trace ℝ G A.toLinearMap| ≤ (Module.finrank ℝ G : ℝ) * ‖A‖ := by
  classical
  let e := stdOrthonormalBasis ℝ G
  rw [LinearMap.trace_eq_sum_inner _ e]
  calc
    _ ≤ ∑ i, |⟪e i, A (e i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ G), ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖e i‖ * ‖A (e i)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖e i‖ * (‖A‖ * ‖e i‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ := by rw [e.norm_eq_one, mul_one, one_mul]
    _ = _ := by simp

/-- A jointly measurable weak derivative has a measurable trace. -/
theorem measurable_trace {T : Type*} [MeasurableSpace T]
    {A : T → G →L[ℝ] G} (hA : Measurable A) :
    Measurable (fun t => LinearMap.trace ℝ G (A t).toLinearMap) := by
  let e := stdOrthonormalBasis ℝ G
  simp_rw [LinearMap.trace_eq_sum_inner _ e]
  exact Finset.measurable_sum _ fun i _ => measurable_const.inner
    ((ContinuousLinearMap.apply ℝ G (e i)).continuous.measurable.comp hA)

end Divergence

end Mettapedia.FluidDynamics.NavierStokes.CIVSobolevDivergence
