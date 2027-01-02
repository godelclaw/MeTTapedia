import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.L2Space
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
    apply Finset.prod_le_prod₀ (fun i _ => Real.exp_nonneg _)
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

/-- A bounded nonnegative mark retains a square-root fraction of its
unweighted rarity when charged a fractional exponential source. The
selected-set source bound is under the same law as the mark. -/
theorem integral_mul_fractional_source_le {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Ω → ℝ) (h w : ι → ℝ) (M : Ω → ℝ)
    (hfm : ∀ i, Measurable (f i)) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1/2)
    (hMm : Measurable M) (hM : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∀ t ∈ s.powerset, Integrable (fun x => Real.exp (∑ i ∈ t, f i x)) μ)
    (hb : ∀ t ∈ s.powerset, (∫ x, Real.exp (∑ i ∈ t, f i x) ∂μ) ≤
      Real.exp (∑ i ∈ t, h i)) :
    (∫ x, M x * Real.exp (∑ i ∈ s, w i * f i x) ∂μ) ≤
      Real.sqrt (∫ x, M x ∂μ) * Real.exp (∑ i ∈ s, w i * h i) := by
  let g (x : Ω) := Real.exp (∑ i ∈ s, w i * f i x)
  let C := Real.exp (∑ i ∈ s, w i * h i)
  have hI : Integrable M μ := (integrable_const (1 : ℝ)).mono'
    hMm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hM x).1]
      exact (hM x).2)
  have hsq (x : Ω) : (M x)^2 ≤ M x := by
    simpa only [pow_two, one_mul] using
      mul_le_mul_of_nonneg_right (hM x).2 (hM x).1
  have hI2 : Integrable (fun x => (M x)^2) μ := hI.mono'
    (hMm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq x)
  have he (v : ι → ℝ) : (∑ i ∈ s, (2*w i)*v i) = 2*(∑ i ∈ s, w i*v i) := by
    rw [mul_sum]
    simp_rw [mul_assoc]
  have hexp (x : ℝ) : Real.exp (2*x) = (Real.exp x)^2 := by
    rw [two_mul, Real.exp_add, pow_two]
  obtain ⟨hg, hh⟩ := fractional_source μ s f h (fun i => 2*w i) hfm
    (fun i => by linarith only [hw0 i]) (fun i => by linarith only [hw1 i]) hi hb
  have hg2 : Integrable (fun x => (g x)^2) μ := by
    simpa only [he, hexp, g] using hg
  have hC2 : (∫ x, (g x)^2 ∂μ) ≤ C^2 := by
    simpa only [he, hexp, g, C] using hh
  have hgp : Measurable g := (Finset.measurable_sum _ (fun i _ => (hfm i).const_mul _)).exp
  have hMp := (memLp_two_iff_integrable_sq hMm.aestronglyMeasurable).2 hI2
  have hgp' := (memLp_two_iff_integrable_sq hgp.aestronglyMeasurable).2 hg2
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr
    ⟨by norm_num, by norm_num⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hconj
    (ae_of_all _ fun x => (hM x).1) (ae_of_all _ fun x => Real.exp_nonneg _)
    (by simpa using hMp) (by simpa using hgp')
  change (∫ x, M x * g x ∂μ) ≤ _ * C
  refine (by simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hholder :
    (∫ x, M x * g x ∂μ) ≤ Real.sqrt (∫ x, (M x)^2 ∂μ) *
      Real.sqrt (∫ x, (g x)^2 ∂μ)).trans ?_
  refine mul_le_mul (Real.sqrt_le_sqrt (integral_mono hI2 hI hsq))
    (Real.sqrt_le_sqrt hC2 |>.trans_eq (Real.sqrt_sq (Real.exp_nonneg _)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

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

/-- The exponential series gives a separate factorial for each coordinate. -/
theorem prod_pow_le_factorial_mul_exp_sum {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (k : ι → ℕ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, (x i) ^ (k i)) ≤
      (∏ i ∈ s, ((k i).factorial : ℝ)) * Real.exp (∑ i ∈ s, x i) := by
  calc
    _ ≤ ∏ i ∈ s, ((k i).factorial : ℝ) * Real.exp (x i) :=
      Finset.prod_le_prod₀ (fun i hi => pow_nonneg (hx i hi) _)
        (fun i hi => by
          simpa only [mul_comm] using
            (div_le_iff₀ (by positivity : (0 : ℝ) < ((k i).factorial : ℝ))).mp
              (Real.pow_div_factorial_le_exp (x i) (hx i hi) (k i)))
    _ = _ := by rw [Finset.prod_mul_distrib, Real.exp_sum]

/-- A shared exponential cost pays arbitrary mixed powers with one
factorial per coordinate. The positive rates allocate the cost. -/
theorem prod_pow_mul_exp_neg_le_of_sum_mul_le {ι : Type*} (s : Finset ι)
    (x t : ι → ℝ) (k : ι → ℕ) {B : ℝ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (ht : ∀ i ∈ s, 0 < t i) (hB : (∑ i ∈ s, t i * x i) ≤ B) :
    (∏ i ∈ s, (x i) ^ (k i)) * Real.exp (-B) ≤
      ∏ i ∈ s, ((k i).factorial : ℝ) / (t i) ^ (k i) := by
  have hpow := prod_pow_le_factorial_mul_exp_sum s (fun i => t i * x i) k
    (fun i hi => mul_nonneg (ht i hi).le (hx i hi))
  have hpos : 0 < ∏ i ∈ s, (t i) ^ (k i) :=
    Finset.prod_pos (fun i hi => pow_pos (ht i hi) _)
  simp only [mul_pow, Finset.prod_mul_distrib] at hpow
  calc
    _ ≤ ((∏ i ∈ s, ((k i).factorial : ℝ)) *
          Real.exp (∑ i ∈ s, t i * x i) / (∏ i ∈ s, (t i) ^ (k i))) *
          Real.exp (-B) :=
      mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hpow))
        (Real.exp_nonneg _)
    _ = ((∏ i ∈ s, ((k i).factorial : ℝ)) / (∏ i ∈ s, (t i) ^ (k i))) *
          Real.exp ((∑ i ∈ s, t i * x i) - B) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ ((∏ i ∈ s, ((k i).factorial : ℝ)) / (∏ i ∈ s, (t i) ^ (k i))) * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hB))
        (div_nonneg (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hpos.le)
    _ = _ := by rw [mul_one, Finset.prod_div_distrib]

/-- One selected-set exponential moment bounds all mixed powers on that
set with a separate factorial for each coordinate. The positive orders
allow the entropy of the set to be bounded by the total order. -/
theorem integral_prod_pow_le_of_exp_sum_le {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (X : ι → Ω → ℝ) (k : ι → ℕ) {H : ℝ}
    (hH : 0 ≤ H) (hX : ∀ i ∈ s, ∀ x, 0 ≤ X i x)
    (hk : ∀ i ∈ s, 0 < k i)
    (hi : Integrable (fun x => Real.exp (∑ i ∈ s, X i x)) μ)
    (hm : (∫ x, Real.exp (∑ i ∈ s, X i x) ∂μ) ≤ Real.exp (H*s.card)) :
    (∫ x, ∏ i ∈ s, (X i x)^(k i) ∂μ) ≤
      (∏ i ∈ s, ((k i).factorial:ℝ)) * Real.exp (H*∑ i ∈ s, (k i:ℝ)) := by
  let C : ℝ := ∏ i ∈ s, ((k i).factorial:ℝ)
  have hC : 0 ≤ C := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hprod (x : Ω) : (∏ i ∈ s, (X i x)^(k i)) ≤ C * Real.exp (∑ i ∈ s, X i x) :=
    prod_pow_le_factorial_mul_exp_sum s (fun i => X i x) k (fun i hi => hX i hi x)
  have hn : (s.card:ℝ) ≤ ∑ i ∈ s, (k i:ℝ) := by
    calc
      (s.card:ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => by exact_mod_cast (Nat.succ_le_of_lt (hk i hi)))
  calc
    _ ≤ ∫ x, C * Real.exp (∑ i ∈ s, X i x) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun x =>
        Finset.prod_nonneg (fun i hi => pow_nonneg (hX i hi x) _)) (hi.const_mul C)
          (ae_of_all _ hprod)
    _ = C * (∫ x, Real.exp (∑ i ∈ s, X i x) ∂μ) := integral_const_mul ..
    _ ≤ C * Real.exp (H*s.card) := mul_le_mul_of_nonneg_left hm hC
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hH)) hC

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
