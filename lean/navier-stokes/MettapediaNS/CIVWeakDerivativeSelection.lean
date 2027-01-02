import MettapediaNS.CIVEssentialComparison
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Joint selection of weak spatial derivatives

Spatial Sobolev slices need not come with a jointly measurable derivative.
The derivative selected here is constructed from the original measurable
field: differentiate its actual normalized spatial smoothings and take a
pointwise limit. On every slice possessing a locally integrable weak
derivative, this selected field agrees with that derivative almost
everywhere. No measurable choice of slice derivatives is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeakDerivativeSelection

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVSobolevRepresentative CIVMollifier
open scoped Topology NNReal ContDiff Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The differentiated spatial smoothing, expressed as an actual
convolution with the derivative of the normalized kernel. -/
def gradientSmoothing (f : E → F) (μ : Measure E) (ε : ℝ) (hε : 0 < ε) :
    E → E →L[ℝ] F :=
  f ⋆[((lsmul ℝ ℝ).flip).precompR E, μ] fderiv ℝ (kernel μ ε hε)

omit [CompleteSpace F] in
/-- Differentiating the actual convolution gives the selected smoothing. -/
theorem gradientSmoothing_eq_fderiv {f : E → F} (hf : LocallyIntegrable f μ)
    (ε : ℝ) (hε : 0 < ε) (x : E) :
    gradientSmoothing f μ ε hε x =
      fderiv ℝ (f ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ ε hε) x := by
  exact ((bump ε hε).hasCompactSupport_normed.hasFDerivAt_convolution_right
    (lsmul ℝ ℝ).flip hf ((kernel_smooth ε hε).of_le (by simp)) x).fderiv.symm

omit [CompleteSpace F] in
/-- A weak derivative commutes with actual smoothing as an operator-valued
identity, not only separately in a chosen direction. -/
theorem gradientSmoothing_eq_weak_convolution {f : E → F} {g : E → E →L[ℝ] F}
    (hw : HasWeakFDeriv f g μ) (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (ε : ℝ) (hε : 0 < ε) (x : E) :
    gradientSmoothing f μ ε hε x =
      (g ⋆[(lsmul ℝ ℝ).flip, μ] kernel μ ε hε) x := by
  rw [gradientSmoothing_eq_fderiv hf]
  ext v
  rw [fderiv_convolution_of_weak hw hf hg (kernel_smooth ε hε)
    (bump ε hε).hasCompactSupport_normed x v]
  have hi := ((bump (E := E) ε hε).hasCompactSupport_normed (μ := μ)).convolutionExists_right
    (lsmul ℝ ℝ).flip hg (kernel_smooth ε hε).continuous x
  change Integrable (fun y => kernel μ ε hε (x - y) • g y) μ at hi
  simp only [convolution_def, flip_apply, lsmul_apply]
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

variable {T : Type*} [MeasurableSpace T]

omit [CompleteSpace F] in
/-- Differentiated smoothing is jointly measurable even when no time
regularity or jointly measurable weak derivative is supplied. -/
theorem stronglyMeasurable_gradientSmoothing {f : T → E → F}
    (hf : StronglyMeasurable (uncurry f)) (ε : ℝ) (hε : 0 < ε) :
    StronglyMeasurable (fun p : T × E => gradientSmoothing (f p.1) μ ε hε p.2) := by
  let L : F →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] F :=
    ((lsmul ℝ ℝ).flip).precompR E
  have hm : StronglyMeasurable (fun p : (T × E) × E =>
      L (f p.1.1 p.2) (fderiv ℝ (kernel μ ε hε) (p.1.2 - p.2))) := by
    have h₁ : StronglyMeasurable (fun p : (T × E) × E => f p.1.1 p.2) := by
      simpa only [Function.comp_def, uncurry] using
        hf.comp_measurable ((measurable_fst.fst : Measurable (fun p : (T × E) × E => p.1.1)).prodMk measurable_snd)
    have h₂ : Measurable (fun p : (T × E) × E => p.1.2 - p.2) :=
      measurable_fst.snd.sub measurable_snd
    have h₃ := (((kernel_smooth (μ := μ) ε hε).continuous_fderiv (by simp)).measurable.comp h₂).stronglyMeasurable
    simpa only [Function.comp_def, uncurry] using L.continuous₂.comp_stronglyMeasurable (h₁.prodMk h₃)
  simpa only [gradientSmoothing, convolution_def, L] using
    hm.integral_prod_right' (ν := μ)

/-- A spatial weak derivative selected from the field's differentiated
smoothings. Nonconvergent points receive the ordinary `limUnder` value. -/
def selectedDerivative (f : T → E → F) (μ : Measure E) : T → E → E →L[ℝ] F :=
  fun t x => limUnder atTop (fun n : ℕ =>
    gradientSmoothing (f t) μ (1 / ((n : ℝ) + 1)) (by positivity) x)

/-- Joint measurability follows from the actual measurable smoothings. -/
theorem stronglyMeasurable_selectedDerivative {f : T → E → F}
    (hf : StronglyMeasurable (uncurry f)) :
    StronglyMeasurable (uncurry (selectedDerivative f μ)) := by
  exact StronglyMeasurable.limUnder
    (fun n => stronglyMeasurable_gradientSmoothing hf (1 / ((n : ℝ) + 1)) (by positivity))

omit [MeasurableSpace T] in
/-- On each Sobolev slice, the selected derivative equals every locally
integrable weak derivative almost everywhere. -/
theorem selectedDerivative_ae_eq {f : T → E → F} (t : T)
    {g : E → E →L[ℝ] F} (hw : HasWeakFDeriv (f t) g μ)
    (hf : LocallyIntegrable (f t) μ) (hg : LocallyIntegrable g μ) :
    selectedDerivative f μ t =ᵐ[μ] g := by
  have hrpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hh := ae_tendsto_vector_convolution hrpos tendsto_one_div_add_atTop_nhds_zero_nat hg
  filter_upwards [hh] with x hx
  change limUnder atTop (fun n : ℕ =>
    gradientSmoothing (f t) μ (1 / ((n : ℝ) + 1)) (hrpos n) x) = g x
  simp_rw [gradientSmoothing_eq_weak_convolution hw hf hg]
  exact hx.limUnder_eq

omit [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] [μ.IsAddHaarMeasure] in
/-- Almost-everywhere replacement of the derivative preserves its
compact-test identity. -/
theorem weak_fderiv_congr_derivative {f : E → F} {g g' : E → E →L[ℝ] F}
    (hw : HasWeakFDeriv f g μ) (he : g =ᵐ[μ] g') : HasWeakFDeriv f g' μ := by
  intro v φ hφ hc
  rw [← hw v φ hφ hc]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

/-- A jointly measurable derivative is selected without any measurable
choice of the individual Sobolev derivatives. Local integrability and
the weak derivative identity are inherited on every valid slice. -/
theorem exists_measurable_weak_derivative {f : T → E → F}
    (hf : StronglyMeasurable (uncurry f)) :
    ∃ g : T → E → E →L[ℝ] F, StronglyMeasurable (uncurry g) ∧
      ∀ t, ∀ g₀ : E → E →L[ℝ] F, HasWeakFDeriv (f t) g₀ μ →
        LocallyIntegrable (f t) μ → LocallyIntegrable g₀ μ →
        g t =ᵐ[μ] g₀ ∧ HasWeakFDeriv (f t) (g t) μ ∧ LocallyIntegrable (g t) μ := by
  refine ⟨selectedDerivative f μ, stronglyMeasurable_selectedDerivative hf, ?_⟩
  intro t g₀ hw hfi hgi
  have he := selectedDerivative_ae_eq t hw hfi hgi
  exact ⟨he, weak_fderiv_congr_derivative hw he.symm, hgi.congr he.symm⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVWeakDerivativeSelection
