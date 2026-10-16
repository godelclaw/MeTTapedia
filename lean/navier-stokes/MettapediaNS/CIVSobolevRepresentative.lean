import MettapediaNS.CIVComparisonTrace
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Lipschitz representatives from bounded weak spatial derivatives

The drift in Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Lemma 3.3
is given by Sobolev slices. The construction below begins with the actual
compact-test weak derivative. Its normalized smoothings have the same
derivative bound, and their almost-everywhere limit has a unique continuous
Lipschitz representative. No classical derivative of the original field
is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSobolevRepresentative

open Set Filter Function MeasureTheory ContinuousLinearMap Metric
open CIVMollifier
open scoped Topology Convolution NNReal ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The weak spatial derivative, tested in every constant direction
against smooth compactly supported scalar functions. -/
def HasWeakFDeriv (f : E → F) (g : E → E →L[ℝ] F) (μ : Measure E) : Prop :=
  ∀ v : E, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ y, (fderiv ℝ φ y v) • f y + φ y • g y v ∂μ) = 0

omit [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] [μ.IsAddHaarMeasure] in
private theorem locallyIntegrable_eval {g : E → E →L[ℝ] F}
    (hg : LocallyIntegrable g μ) (v : E) : LocallyIntegrable (fun y => g y v) μ := by
  rw [← locallyIntegrableOn_univ] at hg ⊢
  exact (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hg

omit [CompleteSpace F] in
/-- Testing the weak derivative with the reflected kernel identifies
the actual classical derivative of the convolution. -/
theorem fderiv_convolution_of_weak {f : E → F} {g : E → E →L[ℝ] F}
    (hw : HasWeakFDeriv f g μ) (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x v : E) :
    fderiv ℝ (f ⋆[(lsmul ℝ ℝ).flip, μ] η) x v =
      ∫ y, η (x - y) • g y v ∂μ := by
  let φ : E → ℝ := fun y => η (x - y)
  have hφ : ContDiff ℝ ∞ φ := hη.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hd (y : E) : fderiv ℝ φ y v = -fderiv ℝ η (x - y) v := by
    have h := ((hη.differentiable (by simp) (x - y)).hasFDerivAt).comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    simpa [φ] using! congrArg (fun A : E →L[ℝ] ℝ => A v) h.fderiv
  have hdc : Continuous (fun y => fderiv ℝ η (x - y) v) :=
    ((hη.continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const
  have hdcs : HasCompactSupport (fun y => fderiv ℝ η (x - y) v) :=
    (hc.fderiv_apply ℝ v).comp_homeomorph (Homeomorph.subLeft x)
  have hi₁ := hf.integrable_smul_left_of_hasCompactSupport hdc hdcs
  have hi₂ := (locallyIntegrable_eval hg v).integrable_smul_left_of_hasCompactSupport
    hφ.continuous hφc
  have he := hw v φ hφ hφc
  simp only [hd, neg_smul] at he
  have hineg : Integrable (fun y => -(fderiv ℝ η (x - y) v • f y)) μ := hi₁.neg
  rw [integral_add hineg hi₂, integral_neg] at he
  have hder := (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hf
    (hη.of_le (by simp)) x).fderiv
  rw [hder, convolution_precompR_apply (lsmul ℝ ℝ).flip hf (hc.fderiv ℝ)
    (hη.continuous_fderiv (by simp)) x v]
  simpa only [convolution_def, flip_apply, lsmul_apply, φ] using
    (neg_add_eq_zero.mp he)

omit [CompleteSpace F] in
/-- A normalized nonnegative kernel preserves an essential vector norm
bound, including when the supplied field has arbitrary values on a null set. -/
theorem convolution_norm_bound_of_ae (ε : ℝ) (hε : 0 < ε)
    {f : E → F} {M : ℝ} (hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ M) (x : E) :
    ‖(f ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ ε hε) x‖ ≤ M := by
  have hi : Integrable (kernel μ ε hε) μ :=
    (kernel_smooth ε hε).continuous.integrable_of_hasCompactSupport
      (bump ε hε).hasCompactSupport_normed
  simp only [convolution_def, flip_apply, lsmul_apply]
  calc
    _ ≤ ∫ y, ‖kernel μ ε hε (x - y) • f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, kernel μ ε hε (x - y) * M ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((hi.comp_sub_left x).mul_const M)
      filter_upwards [hb] with y hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg ε hε (x - y))]
      exact mul_le_mul_of_nonneg_left hy (kernel_nonneg ε hε (x - y))
    _ = M := by
      rw [integral_mul_const, integral_sub_left_eq_self, kernel_integral, one_mul]

omit [CompleteSpace F] in
/-- Bounded weak derivatives give a scale-independent Lipschitz bound
for every actual normalized smoothing. -/
theorem lipschitz_convolution_of_weak {f : E → F} {g : E → E →L[ℝ] F} {C : ℝ≥0}
    (hw : HasWeakFDeriv f g μ) (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (hgb : ∀ᵐ y ∂μ, ‖g y‖ ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    LipschitzWith C (f ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ ε hε) := by
  have hc := (bump (E := E) ε hε).hasCompactSupport_normed (μ := μ)
  have hη := kernel_smooth (μ := μ) ε hε
  apply lipschitzWith_of_nnnorm_fderiv_le
    (hc.contDiff_convolution_right (lsmul ℝ ℝ).flip hf hη |>.differentiable (by simp))
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ (f ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ ε hε) x‖ ≤ (C : ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro v
  rw [fderiv_convolution_of_weak hw hf hg hη hc x v]
  have hgv : ∀ᵐ y ∂μ, ‖g y v‖ ≤ (C : ℝ) * ‖v‖ := by
    filter_upwards [hgb] with y hy
    exact (g y).le_of_opNorm_le hy v
  exact convolution_norm_bound_of_ae ε hε hgv x

omit [CompleteSpace F] in
private theorem convolution_flip (f : E → F) (η : E → ℝ) :
    f ⋆[(lsmul ℝ ℝ).flip, μ] η = η ⋆[lsmul ℝ ℝ, μ] f := by
  ext x
  rw [convolution_eq_swap, convolution_def]
  rfl

/-- Concrete vector-valued mollification recovers the original field
almost everywhere. -/
theorem ae_tendsto_vector_convolution {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {f : E → F} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto
      (fun i => (f ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ (r i) (hrpos i)) x) l (𝓝 (f x)) := by
  have houter : Tendsto (fun i => (bump (E := E) (r i) (hrpos i)).rOut) l (𝓝 0) := by
    simpa only [bump, mul_zero] using hr.const_mul 2
  have hratio : ∀ᶠ i in l, (bump (E := E) (r i) (hrpos i)).rOut ≤
      2 * (bump (E := E) (r i) (hrpos i)).rIn := Eventually.of_forall fun _ => le_rfl
  simpa only [convolution_flip, kernel] using
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable houter hratio hf

/-- A field with bounded weak spatial derivative has a Lipschitz
representative equal to the original field almost everywhere. -/
theorem exists_lipschitz_representative_of_weak
    {f : E → F} {g : E → E →L[ℝ] F} {C : ℝ≥0}
    (hw : HasWeakFDeriv f g μ) (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (hgb : ∀ᵐ y ∂μ, ‖g y‖ ≤ C) :
    ∃ f' : E → F, LipschitzWith C f' ∧ f =ᵐ[μ] f' := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let fn : ℕ → E → F := fun n => f ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ (r n) (hrpos n)
  have hfn (n : ℕ) : LipschitzWith C (fn n) :=
    lipschitz_convolution_of_weak hw hf hg hgb (r n) (hrpos n)
  have hae := ae_tendsto_vector_convolution hrpos hr hf
  let S : Set E := {x | Tendsto (fun n => fn n x) atTop (𝓝 (f x))}
  have hS : Dense S := Measure.dense_of_ae hae
  have hl : LipschitzWith C (fun x : S => f x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto (x.property.dist y.property)
      (Eventually.of_forall fun n => (hfn n).dist_le_mul x y)
  refine ⟨hS.extend (fun x : S => f x), hS.lipschitzWith_extend hl, ?_⟩
  filter_upwards [hae] with x hx
  exact (hS.extend_eq hl.continuous ⟨x, hx⟩).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedSpace ℝ F] [CompleteSpace F] in
/-- An essential norm bound becomes a pointwise bound for a continuous
representative. Values on exceptional spatial sets do not enlarge it. -/
theorem representative_norm_bound {f f' : E → F} {M : ℝ}
    (hf' : Continuous f') (he : f =ᵐ[μ] f') (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    ∀ x, ‖f' x‖ ≤ M := by
  have hmax : (fun x => max ‖f' x‖ M) =ᵐ[μ] (fun _ => M) := by
    filter_upwards [he, hb] with x hx hbx
    exact max_eq_right (by rwa [← hx])
  have hh := Measure.eq_of_ae_eq hmax (hf'.norm.sup continuous_const) continuous_const
  intro x
  exact max_eq_right_iff.mp (congrFun hh x)

/-- Every actual smoothing converges at every spatial observation to
the continuous representative. This removes arbitrary representative
choices from the subsequent joint measurability argument. -/
theorem tendsto_convolution_representative {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {f f' : E → F} (hf' : Continuous f') (he : f =ᵐ[μ] f') (x : E) :
    Tendsto (fun i => (f ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ (r i) (hrpos i)) x)
      l (𝓝 (f' x)) := by
  have houter : Tendsto (fun i => (bump (E := E) (r i) (hrpos i)).rOut) l (𝓝 0) := by
    simpa only [bump, mul_zero] using hr.const_mul 2
  have hh := ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ) houter hf' x
  have hc (i : ι) : f ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ (r i) (hrpos i) =
      kernel μ (r i) (hrpos i) ⋆[lsmul ℝ ℝ, μ] f' := by
    rw [convolution_congr (lsmul ℝ ℝ).flip he EventuallyEq.rfl, convolution_flip]
  simp_rw [hc]
  exact hh

variable {T : Type*} [MeasurableSpace T]

omit [CompleteSpace F] in
/-- Actual vector-valued spatial smoothing retains joint measurability
in the history parameter and observation point. -/
theorem stronglyMeasurable_vector_convolution {f : T → E → F} {η : E → ℝ}
    (hf : StronglyMeasurable (uncurry f)) (hη : Continuous η) :
    StronglyMeasurable (fun p : T × E => (f p.1 ⋆[(lsmul ℝ ℝ).flip, μ] η) p.2) := by
  have hm : StronglyMeasurable (fun p : (T × E) × E => η (p.1.2 - p.2) • f p.1.1 p.2) :=
    ((hη.measurable.comp (measurable_fst.snd.sub measurable_snd)).stronglyMeasurable).smul
      (hf.comp_measurable (measurable_fst.fst.prodMk measurable_snd))
  simpa only [convolution_def, flip_apply, lsmul_apply] using
    hm.integral_prod_right' (ν := μ)

/-- Bounded weak spatial derivatives along a measurable history produce
jointly measurable Lipschitz representatives. The derivative bounds may
vary with time; each spatial essential norm bound is preserved exactly. -/
theorem exists_measurable_lipschitz_representatives
    {f : T → E → F} {g : T → E → E →L[ℝ] F} {C : T → ℝ≥0}
    (hfm : StronglyMeasurable (uncurry f))
    (hw : ∀ t, HasWeakFDeriv (f t) (g t) μ)
    (hf : ∀ t, LocallyIntegrable (f t) μ) (hg : ∀ t, LocallyIntegrable (g t) μ)
    (hgb : ∀ t, ∀ᵐ y ∂μ, ‖g t y‖ ≤ C t) :
    ∃ f' : T → E → F, StronglyMeasurable (uncurry f') ∧
      (∀ t, LipschitzWith (C t) (f' t) ∧ f t =ᵐ[μ] f' t) ∧
      ∀ t M, (∀ᵐ x ∂μ, ‖f t x‖ ≤ M) → ∀ x, ‖f' t x‖ ≤ M := by
  classical
  choose f' hl he using fun t => exists_lipschitz_representative_of_weak
    (hw t) (hf t) (hg t) (hgb t)
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : StronglyMeasurable (uncurry f') := by
    apply stronglyMeasurable_of_tendsto atTop
      (fun n => stronglyMeasurable_vector_convolution (μ := μ) hfm
        (kernel_smooth (μ := μ) (r n) (hrpos n)).continuous)
    apply tendsto_pi_nhds.mpr
    intro p
    exact tendsto_convolution_representative hrpos hr (hl p.1).continuous (he p.1) p.2
  exact ⟨f', hm, fun t => ⟨hl t, he t⟩,
    fun t _ hb => representative_norm_bound (hl t).continuous (he t) hb⟩

/-- The spatial weak derivative need only exist at almost every time.
A measurable full-measure set of good times is retained; the constructed
history is still jointly measurable and Lipschitz at every time. -/
theorem exists_bounded_measurable_lipschitz_representatives_ae
    {ρ : Measure T} {f : T → E → F} {g : T → E → E →L[ℝ] F} {C : T → ℝ≥0}
    {M : ℝ} (hM : 0 ≤ M) (hfm : StronglyMeasurable (uncurry f))
    (hgood : ∀ᵐ t ∂ρ, HasWeakFDeriv (f t) (g t) μ ∧
      LocallyIntegrable (f t) μ ∧ LocallyIntegrable (g t) μ ∧
      ∀ᵐ x ∂μ, ‖g t x‖ ≤ C t)
    (hfb : ∀ᵐ t ∂ρ, ∀ᵐ x ∂μ, ‖f t x‖ ≤ M) :
    ∃ f' : T → E → F, StronglyMeasurable (uncurry f') ∧
      (∀ t, LipschitzWith (C t) (f' t)) ∧ (∀ t x, ‖f' t x‖ ≤ M) ∧
      ∀ᵐ t ∂ρ, f t =ᵐ[μ] f' t ∧
        ∀ A, (∀ᵐ x ∂μ, ‖f t x‖ ≤ A) → ∀ x, ‖f' t x‖ ≤ A := by
  classical
  obtain ⟨S, hSae, hSm, hSall⟩ := (hgood.and hfb).exists_measurable_mem
  have hS (t : T) (ht : t ∈ S) := (hSall t ht).1
  let fc : T → E → F := fun t x => if t ∈ S then f t x else 0
  let gc : T → E → E →L[ℝ] F := fun t x => if t ∈ S then g t x else 0
  have hfc (t : T) (ht : t ∈ S) : fc t = f t := by funext x; simp [fc, ht]
  have hgc (t : T) (ht : t ∈ S) : gc t = g t := by funext x; simp [gc, ht]
  have hfc0 (t : T) (ht : t ∉ S) : fc t = fun _ => 0 := by funext x; simp [fc, ht]
  have hgc0 (t : T) (ht : t ∉ S) : gc t = fun _ => 0 := by funext x; simp [gc, ht]
  have hcm : StronglyMeasurable (uncurry fc) := by
    exact hfm.ite (hSm.preimage measurable_fst) stronglyMeasurable_const
  have hw (t : T) : HasWeakFDeriv (fc t) (gc t) μ := by
    by_cases ht : t ∈ S
    · rw [hfc t ht, hgc t ht]
      exact (hS t ht).1
    · rw [hfc0 t ht, hgc0 t ht]
      intro v φ hφ hc
      simp
  have hfi (t : T) : LocallyIntegrable (fc t) μ := by
    by_cases ht : t ∈ S
    · rw [hfc t ht]; exact (hS t ht).2.1
    · rw [hfc0 t ht]; exact locallyIntegrable_zero
  have hgi (t : T) : LocallyIntegrable (gc t) μ := by
    by_cases ht : t ∈ S
    · rw [hgc t ht]; exact (hS t ht).2.2.1
    · rw [hgc0 t ht]
      exact continuous_const.locallyIntegrable
  have hgb (t : T) : ∀ᵐ x ∂μ, ‖gc t x‖ ≤ C t := by
    by_cases ht : t ∈ S
    · rw [hgc t ht]; exact (hS t ht).2.2.2
    · rw [hgc0 t ht]
      exact Eventually.of_forall fun _ => by simp
  obtain ⟨f', hm, hl, hb⟩ := exists_measurable_lipschitz_representatives hcm hw hfi hgi hgb
  have hcb (t : T) : ∀ᵐ x ∂μ, ‖fc t x‖ ≤ M := by
    by_cases ht : t ∈ S
    · rw [hfc t ht]; exact (hSall t ht).2
    · rw [hfc0 t ht]
      exact Eventually.of_forall fun _ => by simpa using hM
  refine ⟨f', hm, fun t => (hl t).1, fun t => hb t M (hcb t), ?_⟩
  filter_upwards [hSae] with t ht
  have he : f t =ᵐ[μ] f' t := by simpa only [hfc t ht] using (hl t).2
  exact ⟨he, fun A hA => representative_norm_bound (hl t).1.continuous he hA⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVSobolevRepresentative
