import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fractional insertions from selected-set exponential sources

Selected-set source bounds extend to every fractional insertion in the
unit cube, with the same entropy per unit total weight. Normalizing each
vertex source before the finite Bernoulli expansion avoids an exponential
loss in the entropy constant. No independence of the original observables
is assumed. Integrability of the fractional source is part of the result.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.ProbabilityTheory.FiniteExponentialSources

def mixtureWeight {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ)
    (t : Finset ι) : ℝ := (∏ i∈t, w i)*(∏ i∈s\t, (1-w i))

lemma mixtureWeight_nonneg {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    {w : ι → ℝ} (hw0 : ∀ i,0≤w i) (hw1 : ∀ i,w i≤1) :
    0≤mixtureWeight s w t := by
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => hw0 i))
    (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hw1 i)))

lemma sum_mixtureWeight {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) :
    (∑ t∈s.powerset, mixtureWeight s w t)=1 := by
  unfold mixtureWeight
  rw [←Finset.prod_add]
  simp

lemma mixture_expansion {ι Ω : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (g : ι → Ω → ℝ) (x : Ω) :
    (∏ i∈s, (w i*g i x+(1-w i)))=
      ∑ t∈s.powerset, mixtureWeight s w t*(∏ i∈t,g i x) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_mul_distrib]
  unfold mixtureWeight
  ring

lemma mixture_integrable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (w : ι → ℝ) (g : ι → Ω → ℝ)
    (hi : ∀t∈s.powerset,Integrable (fun x => ∏i∈t,g i x) μ) :
    Integrable (fun x => ∏i∈s,(w i*g i x+(1-w i))) μ := by
  simp_rw [mixture_expansion]
  exact integrable_finsetSum _ (fun t ht => (hi t ht).const_mul _)

lemma integral_mixture_le_one {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (w : ι → ℝ) (g : ι → Ω → ℝ)
    (hw0 : ∀i,0≤w i) (hw1 : ∀i,w i≤1)
    (hi : ∀t∈s.powerset,Integrable (fun x => ∏i∈t,g i x) μ)
    (hb : ∀t∈s.powerset,(∫x,∏i∈t,g i x ∂μ)≤1) :
    (∫x,∏i∈s,(w i*g i x+(1-w i)) ∂μ)≤1 := by
  simp_rw [mixture_expansion]
  rw [integral_finsetSum _ (fun t ht => (hi t ht).const_mul _)]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∑t∈s.powerset,mixtureWeight s w t*1 :=
      Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hb t ht)
        (mixtureWeight_nonneg s t hw0 hw1))
    _ = 1 := by simp only [mul_one];exact sum_mixtureWeight s w

/-- Fractional sources retain the same entropy budget as selected sets.
The empty-set hypotheses also retain the normalization of the measure. -/
theorem fractional_source {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) (h w : ι → ℝ)
    (hfm : ∀i,Measurable (f i)) (hw0 : ∀i,0≤w i) (hw1 : ∀i,w i≤1)
    (hi : ∀t∈s.powerset,Integrable (fun x => Real.exp (∑i∈t,f i x)) μ)
    (hb : ∀t∈s.powerset,(∫x,Real.exp (∑i∈t,f i x) ∂μ)≤Real.exp (∑i∈t,h i)) :
    Integrable (fun x => Real.exp (∑i∈s,w i*f i x)) μ ∧
      (∫x,Real.exp (∑i∈s,w i*f i x) ∂μ)≤Real.exp (∑i∈s,w i*h i) := by
  let g := fun i x => Real.exp (f i x-h i)
  have he (t : Finset ι) (x : Ω) : (∏i∈t,g i x)=
      Real.exp (-(∑i∈t,h i))*Real.exp (∑i∈t,f i x) := by
    change (∏i∈t,Real.exp (f i x-h i))=_
    rw [←Real.exp_sum,Finset.sum_sub_distrib,Real.exp_sub,Real.exp_neg]
    ring
  have hgi (t : Finset ι) (ht : t∈s.powerset) : Integrable (fun x => ∏i∈t,g i x) μ := by
    simp_rw [he]
    exact (hi t ht).const_mul _
  have hgb (t : Finset ι) (ht : t∈s.powerset) : (∫x,∏i∈t,g i x ∂μ)≤1 := by
    simp_rw [he,integral_const_mul]
    calc
      _ ≤ Real.exp (-(∑i∈t,h i))*Real.exp (∑i∈t,h i) :=
        mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_nonneg _)
      _ = 1 := by rw [←Real.exp_add];simp
  have hc (x : Ω) : Real.exp (∑i∈s,w i*(f i x-h i))≤
      ∏i∈s,(w i*g i x+(1-w i)) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod (fun i _ => Real.exp_nonneg _)
    intro i hi
    have hh := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (f i x-h i))
      (sub_nonneg.mpr (hw1 i)) (hw0 i) (show (1-w i)+w i=1 by ring)
    simpa only [g,smul_eq_mul,mul_zero,zero_add,add_zero,Real.exp_zero,mul_one,add_comm] using hh
  have hmix := mixture_integrable μ s w g hgi
  have hcm : Measurable (fun x => Real.exp (∑i∈s,w i*(f i x-h i))) :=
    (Finset.measurable_sum _ (fun i _ => ((hfm i).sub measurable_const).const_mul _)).exp
  have hci : Integrable (fun x => Real.exp (∑i∈s,w i*(f i x-h i))) μ :=
    hmix.mono' hcm.aestronglyMeasurable (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact hc x))
  have hcb : (∫x,Real.exp (∑i∈s,w i*(f i x-h i)) ∂μ)≤1 :=
    (integral_mono hci hmix hc).trans (integral_mixture_le_one μ s w g hw0 hw1 hgi hgb)
  have hx (x : Ω) : Real.exp (∑i∈s,w i*f i x)=
      Real.exp (∑i∈s,w i*h i)*Real.exp (∑i∈s,w i*(f i x-h i)) := by
    rw [←Real.exp_add]
    congr 1
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    ring
  constructor
  · simp_rw [hx]
    exact hci.const_mul _
  · simp_rw [hx,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hcb (Real.exp_nonneg _)).trans_eq (mul_one _)

#print axioms fractional_source


/-- An order-explicit shifted exponential envelope for a nonnegative power. -/
lemma power_le_shifted_exp {x h : ℝ} (hx : 0≤x) (hh : 0≤h) (k : ℕ) :
    x^k≤(2*h)^k+(2^k*(k.factorial:ℝ))*Real.exp (x-h) :=by
  by_cases hsmall : x≤2*h
  · exact (pow_le_pow_left₀ hx hsmall k).trans (le_add_of_nonneg_right (by positivity))
  have hp:=Real.pow_div_factorial_le_exp (x/2) (by positivity) k
  have he : Real.exp (x/2)≤Real.exp (x-h):=Real.exp_le_exp.mpr (by linarith only [hsmall])
  have hfact : (0:ℝ)<(k.factorial:ℝ):=by positivity
  calc
    x^k=2^k*(x/2)^k:=by rw [div_pow];field_simp
    _≤2^k*((k.factorial:ℝ)*Real.exp (x/2)):=
      mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using (div_le_iff₀ hfact).mp hp) (by positivity)
    _=(2^k*(k.factorial:ℝ))*Real.exp (x/2):=by ring
    _≤(2^k*(k.factorial:ℝ))*Real.exp (x-h):=
      mul_le_mul_of_nonneg_left he (by positivity)
    _≤(2*h)^k+(2^k*(k.factorial:ℝ))*Real.exp (x-h):=
      le_add_of_nonneg_left (by positivity)


/-- A common external mark retains the selected-set expectation budget. -/
lemma integral_weighted_mixture_le {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (w : ι→ℝ) (g : ι→Ω→ℝ) (G : Ω→ℝ) (M : ℝ)
    (hw0 : ∀i,0≤w i) (hw1 : ∀i,w i≤1)
    (hi : ∀t∈s.powerset,Integrable (fun x=>G x*(∏i∈t,g i x)) μ)
    (hb : ∀t∈s.powerset,(∫x,G x*(∏i∈t,g i x) ∂μ)≤M) :
    (∫x,G x*(∏i∈s,(w i*g i x+(1-w i))) ∂μ)≤M :=by
  simp_rw [mixture_expansion,Finset.mul_sum]
  have he (t : Finset ι) (x : Ω) : G x*(mixtureWeight s w t*(∏i∈t,g i x))=
      mixtureWeight s w t*(G x*(∏i∈t,g i x)):=by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun t ht=>(hi t ht).const_mul _)]
  simp_rw [integral_const_mul]
  calc
    _≤∑t∈s.powerset,mixtureWeight s w t*M:=
      sum_le_sum (fun t ht=>mul_le_mul_of_nonneg_left (hb t ht) (mixtureWeight_nonneg s t hw0 hw1))
    _=M:=by rw [←Finset.sum_mul,sum_mixtureWeight,one_mul]

/-- Affine products require selected-set moment bounds, without independence. -/
lemma integral_weighted_affine_product_le {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (g : ι→Ω→ℝ) (G : Ω→ℝ) (M : ℝ)
    {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (hi : ∀t∈s.powerset,Integrable (fun x=>G x*(∏i∈t,g i x)) μ)
    (hbound : ∀t∈s.powerset,(∫x,G x*(∏i∈t,g i x) ∂μ)≤M) :
    (∫x,G x*(∏i∈s,(a+b*g i x)) ∂μ)≤(a+b)^s.card*M :=by
  have hc : 0<a+b:=by linarith
  have hw0 : 0≤b/(a+b):=div_nonneg hb hc.le
  have hw1 : b/(a+b)≤1:=(div_le_one hc).mpr (by linarith)
  have he (i : ι) (x : Ω) : a+b*g i x=(a+b)*((b/(a+b))*g i x+(1-b/(a+b))) :=by
    field_simp
    ring
  simp_rw [he,Finset.prod_mul_distrib]
  simp only [Finset.prod_const]
  have hx (x : Ω) : G x*((a+b)^s.card*(∏i∈s,((b/(a+b))*g i x+(1-b/(a+b)))))=
      (a+b)^s.card*(G x*(∏i∈s,((b/(a+b))*g i x+(1-b/(a+b))))) :=by ring
  simp_rw [hx]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_weighted_mixture_le μ s (fun _=>b/(a+b)) g G M
    (fun _=>hw0) (fun _=>hw1) hi hbound) (pow_nonneg hc.le _)

end Mettapedia.ProbabilityTheory.FiniteExponentialSources
