import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expectations of coordinate Taylor remainders

The linear term uses the signed means. A coordinatewise quadratic envelope
pays the nonlinear part using second moments on its declared coordinates.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Finset

namespace Mettapedia.ProbabilityTheory

/-- A supported diagonal remainder envelope gives a bound on the expected
increment with separate costs for the signed first and absolute second moments. -/
theorem abs_integral_sub_le_of_coordinate_quadratic_remainder
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ι → ℝ)
    (f : Ω → ℝ) (f₀ : ℝ) (a w u v : ι → ℝ)
    (hf : Integrable f μ) (hX : ∀ i, MemLp (fun x => X x i) 2 μ)
    (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, |∫ x, X x i ∂μ| ≤ u i)
    (hv : ∀ i, (∫ x, (X x i)^2 ∂μ) ≤ v i)
    (hrem : ∀ᵐ x ∂μ, |f x - f₀ - ∑ i, a i * X x i| ≤ ∑ i, w i * (X x i)^2) :
    |(∫ x, f x ∂μ) - f₀| ≤ ∑ i, (|a i| * u i + w i * v i) := by
  let linear (x : Ω) := ∑ i, a i * X x i
  let error (x : Ω) := f x - f₀ - linear x
  have hXi (i : ι) : Integrable (fun x => X x i) μ := (hX i).integrable (by norm_num)
  have hL (i : ι) : Integrable (fun x => a i * X x i) μ := (hXi i).const_mul _
  have hQ (i : ι) : Integrable (fun x => w i * (X x i)^2) μ := (hX i).integrable_sq.const_mul _
  have hlin : Integrable linear μ := integrable_finsetSum _ (fun i _ => hL i)
  have hF₀ : Integrable (fun x => f x - f₀) μ := hf.sub (integrable_const _)
  have herr : Integrable error μ := hF₀.sub hlin
  have hint : (∫ x, error x ∂μ) = (∫ x, f x ∂μ) - f₀ - ∑ i, a i * ∫ x, X x i ∂μ := by
    change (∫ x, (f x - f₀) - linear x ∂μ) = _
    rw [integral_sub hF₀ hlin, integral_sub hf (integrable_const f₀)]
    dsimp only [linear]
    rw [integral_finsetSum _ (fun i _ => hL i)]
    simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hE : |∫ x, error x ∂μ| ≤ ∑ i, w i * v i := by
    apply abs_integral_le_integral_abs.trans
    have hh := integral_mono_ae herr.abs (integrable_finsetSum _ (fun i _ => hQ i)) hrem
    rw [integral_finsetSum _ (fun i _ => hQ i)] at hh
    simp only [integral_const_mul] at hh
    exact hh.trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (hw i)))
  have hM : |∑ i, a i * ∫ x, X x i ∂μ| ≤ ∑ i, |a i| * u i := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _))
  have heq : (∫ x, f x ∂μ) - f₀ = (∑ i, a i * ∫ x, X x i ∂μ) + ∫ x, error x ∂μ := by
    rw [hint]
    ring
  rw [heq, sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add hM hE)

end Mettapedia.ProbabilityTheory
