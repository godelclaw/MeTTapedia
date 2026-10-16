import MettapediaNS.CIVSpaceTimeSmoothing

/-!
# Partial diffusion and actual spatial convolution

Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Lemma 3.3, retain
diffusion in a fixed subset of the spatial directions. The Laplacian
below is a finite sum of genuine second directional derivatives.

The convolution argument uses Mathlib's compact-kernel differentiation,
as in the upstream `EulerMeanHarmonic` convolution lemmas, with a generic
family of directions instead of all three physical coordinate directions.
No spatial derivatives of the transported locally integrable scalar are
assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPartialDiffusion

open Set Filter Function MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine derivative along a fixed spatial vector. -/
def directional (v : E) (f : E → ℝ) : E → ℝ := fun x => fderiv ℝ f x v

/-- The constant-coefficient diffusion in the selected directions. -/
def partialLaplacian {n : ℕ} (V : Fin n → E) (f : E → ℝ) : E → ℝ :=
  fun x => ∑ j, directional (V j) (directional (V j) f) x

theorem directional_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (directional v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem directional_compact {f : E → ℝ} (hc : HasCompactSupport f) (v : E) :
    HasCompactSupport (directional v f) := hc.fderiv_apply ℝ v

theorem partialLaplacian_smooth {n : ℕ} {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (V : Fin n → E) : ContDiff ℝ ∞ (partialLaplacian V f) :=
  ContDiff.sum fun j _ => directional_smooth (directional_smooth hf (V j)) (V j)

theorem partialLaplacian_compact {n : ℕ} {f : E → ℝ} (hc : HasCompactSupport f)
    (V : Fin n → E) : HasCompactSupport (partialLaplacian V f) := by
  have he : partialLaplacian V f =
      ∑ j : Fin n, directional (V j) (directional (V j) f) := by
    funext x
    simp [partialLaplacian]
  rw [he]
  exact HasCompactSupport.finset_sum fun j (_ : j ∈ Finset.univ) =>
    directional_compact (directional_compact hc (V j)) (V j)

theorem directional_const_mul {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (v : E) :
    directional v (fun x => c * f x) = fun x => c * directional v f x := by
  funext x
  unfold directional
  rw [fderiv_const_mul (hf.differentiable (by simp)).differentiableAt]
  rfl

theorem partialLaplacian_const_mul {n : ℕ} {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (V : Fin n → E) (c : ℝ) :
    partialLaplacian V (fun x => c * f x) = fun x => c * partialLaplacian V f x := by
  funext x
  simp only [partialLaplacian, directional_const_mul hf,
    directional_const_mul (directional_smooth hf _), Finset.mul_sum]

/-- Reflection changes the sign of the first derivative. -/
theorem directional_reflect {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a v : E) :
    directional v (fun y => f (a - y)) = fun y => -directional v f (a - y) := by
  funext y
  have h := ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
    ((hasFDerivAt_const a y).sub (hasFDerivAt_id y))
  simpa [directional, Function.comp_def, Pi.sub_apply, id_eq] using
    congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv

/-- Two reflected derivatives give the original diffusion sign. -/
theorem partialLaplacian_reflect {n : ℕ} {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (V : Fin n → E) (a : E) :
    partialLaplacian V (fun y => f (a - y)) = fun y => partialLaplacian V f (a - y) := by
  funext y
  unfold partialLaplacian
  apply Finset.sum_congr rfl
  intro j _
  rw [directional_reflect hf a (V j)]
  have hn : (fun z => -directional (V j) f (a - z)) =
      fun z => (-1 : ℝ) * directional (V j) f (a - z) := by funext z; ring
  have hs : ContDiff ℝ ∞ (fun z => directional (V j) f (a - z)) :=
    (directional_smooth hf (V j)).comp (contDiff_const.sub contDiff_id)
  rw [hn, directional_const_mul hs]
  rw [directional_reflect (directional_smooth hf (V j)) a (V j)]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Differentiation of the convolution moves onto the actual compact
kernel, while the scalar itself may be only locally integrable. -/
theorem directional_convolution {q η : E → ℝ} (hq : LocallyIntegrable q μ)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (v : E) :
    directional v (q ⋆[lsmul ℝ ℝ, μ] η) = q ⋆[lsmul ℝ ℝ, μ] directional v η := by
  funext x
  unfold directional
  rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hq (hη.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hq (hc.fderiv ℝ)
    (hη.fderiv_right (m := ∞) (by simp)).continuous x v

/-- The selected partial Laplacian commutes with compact smooth
convolution by two genuine differentiations and a finite integral sum. -/
theorem partialLaplacian_convolution {n : ℕ} (V : Fin n → E)
    {q η : E → ℝ} (hq : LocallyIntegrable q μ)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    partialLaplacian V (q ⋆[lsmul ℝ ℝ, μ] η) =
      q ⋆[lsmul ℝ ℝ, μ] partialLaplacian V η := by
  funext x
  unfold partialLaplacian
  simp_rw [directional_convolution hq hη hc,
    directional_convolution hq (directional_smooth hη _) (directional_compact hc _)]
  simp only [convolution_def, lsmul_apply, smul_eq_mul, Finset.mul_sum]
  have hi (j : Fin n) : Integrable (fun y =>
      q y * directional (V j) (directional (V j) η) (x - y)) μ :=
    (directional_compact (directional_compact hc _) _).convolutionExists_right
      (lsmul ℝ ℝ) hq (directional_smooth (directional_smooth hη _) _).continuous x
  exact (integral_finsetSum Finset.univ (fun j _ => hi j)).symm

end Mettapedia.FluidDynamics.NavierStokes.CIVPartialDiffusion
