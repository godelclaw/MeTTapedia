import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Exact relative entropy of an exponential tilt

The original probability law is compared to its normalized exponential
tilt. Integrability of the source and its exponential makes the divergence
finite. Its real value is exactly the logarithmic moment minus the source
mean. No compactness, density lower bound or asymptotic approximation is
assumed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Mettapedia.ProbabilityTheory.ExponentialTiltEntropy

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (f : Ω → ℝ)

lemma llr_tilted (he : Integrable (fun x=>Real.exp (f x)) μ) :
    llr μ (μ.tilted f)=ᵐ[μ] fun x=>Real.log (∫y,Real.exp (f y) ∂μ)-f x:=by
  have h:=toReal_rnDeriv_tilted_right μ μ he
  filter_upwards [h,Measure.rnDeriv_self μ] with x hx hself
  rw [llr,hx,hself,ENNReal.toReal_one,mul_one,
    Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos he).ne',Real.log_exp]
  ring

lemma integrable_llr_tilted (hf : Integrable f μ) (he : Integrable (fun x=>Real.exp (f x)) μ) :
    Integrable (llr μ (μ.tilted f)) μ:=
  ((integrable_const (Real.log (∫y,Real.exp (f y) ∂μ))).sub hf).congr
    (llr_tilted μ f he).symm

theorem klDiv_tilted_ne_top (hf : Integrable f μ) (he : Integrable (fun x=>Real.exp (f x)) μ) :
    InformationTheory.klDiv μ (μ.tilted f)≠∞:=
  InformationTheory.klDiv_ne_top (absolutelyContinuous_tilted he)
    (integrable_llr_tilted μ f hf he)

/-- The exact variational slack is the genuine finite KL divergence,
with its orientation fixed as original law relative to tilted law. -/
theorem klDiv_tilted_toReal (hf : Integrable f μ) (he : Integrable (fun x=>Real.exp (f x)) μ) :
    (InformationTheory.klDiv μ (μ.tilted f)).toReal=
      Real.log (∫x,Real.exp (f x) ∂μ)-(∫x,f x ∂μ):=by
  let _ := isProbabilityMeasure_tilted he
  rw [InformationTheory.toReal_klDiv (absolutelyContinuous_tilted he)
    (integrable_llr_tilted μ f hf he),integral_congr_ae (llr_tilted μ f he),
    integral_sub (integrable_const _) hf]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,add_sub_cancel_right]

theorem log_integral_exp_eq_mean_add_klDiv (hf : Integrable f μ)
    (he : Integrable (fun x=>Real.exp (f x)) μ) :
    Real.log (∫x,Real.exp (f x) ∂μ)=(∫x,f x ∂μ)+
      (InformationTheory.klDiv μ (μ.tilted f)).toReal:=by
  rw [klDiv_tilted_toReal μ f hf he]
  ring

theorem mean_le_log_integral_exp (hf : Integrable f μ)
    (he : Integrable (fun x=>Real.exp (f x)) μ) :
    (∫x,f x ∂μ)≤Real.log (∫x,Real.exp (f x) ∂μ):=by
  rw [log_integral_exp_eq_mean_add_klDiv μ f hf he]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

end Mettapedia.ProbabilityTheory.ExponentialTiltEntropy
