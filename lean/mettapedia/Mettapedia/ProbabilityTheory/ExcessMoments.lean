import Mettapedia.ProbabilityTheory.FiniteExponentialSources

/-!
# Exponential moments above simultaneous thresholds

A family of exponential tests on all subsets bounds the sum of
positive excesses at a cost independent of the original thresholds.
Extra margins can make the new logarithmic cost summable over bands.
The selected subsets may vary with the sample. No independence is used.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.ProbabilityTheory.FiniteExponentialSources

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma excess_exp_le (s : Finset ι) (f : ι → ℝ) :
    exp (∑ i ∈ s, max (f i) 0) ≤ ∑ t ∈ s.powerset, exp (∑ i ∈ t, f i) := by
  let t := s.filter (fun i => 0 ≤ f i)
  have he : ∑ i ∈ s, max (f i) 0 = ∑ i ∈ t, f i := by
    unfold t
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact max_eq_left h
    · exact max_eq_right (not_le.mp h).le
  rw [he]
  exact single_le_sum (f := fun u => exp (∑ i ∈ u, f i)) (fun _ _ => exp_nonneg _)
    (mem_powerset.mpr (filter_subset _ s))

/-- The extra margins need not be constant. In particular a margin
proportional to the rank can absorb the choice of a spectral band. -/
theorem excess_source (s : Finset ι) (f : ι → Ω → ℝ) (price margin : ι → ℝ)
    (hf : ∀ i ∈ s, Measurable (f i))
    (hi : ∀ t ⊆ s, Integrable (fun x => exp (∑ i ∈ t, f i x)) μ)
    (hb : ∀ t ⊆ s, (∫ x, exp (∑ i ∈ t, f i x) ∂μ) ≤ exp (∑ i ∈ t, price i)) :
    Integrable (fun x => exp (∑ i ∈ s, max (f i x - price i - margin i) 0)) μ ∧
    (∫ x, exp (∑ i ∈ s, max (f i x - price i - margin i) 0) ∂μ) ≤
      ∏ i ∈ s, (exp (-margin i) + 1) := by
  let g (t : Finset ι) (x : Ω) :=
    exp (-∑ i ∈ t, price i - ∑ i ∈ t, margin i) * exp (∑ i ∈ t, f i x)
  have hg (t) (ht : t ∈ s.powerset) : Integrable (g t) μ :=
    (hi t (mem_powerset.mp ht)).const_mul _
  have hx (x : Ω) : exp (∑ i ∈ s, max (f i x - price i - margin i) 0) ≤
      ∑ t ∈ s.powerset, g t x := by
    refine le_trans (excess_exp_le s (fun i => f i x - price i - margin i)) ?_
    apply le_of_eq
    refine sum_congr rfl fun t _ => ?_
    unfold g
    rw [← exp_add, sum_sub_distrib, sum_sub_distrib]
    congr 1
    ring
  have hm : Measurable (fun x => exp (∑ i ∈ s, max (f i x - price i - margin i) 0)) :=
    (Finset.measurable_sum _ fun i h =>
      (((hf i h).sub measurable_const).sub measurable_const).max measurable_const).exp
  have ht := integrable_finsetSum s.powerset hg
  have hI := ht.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hx x)
  refine ⟨hI,(integral_mono hI ht hx).trans ?_⟩
  rw [integral_finsetSum _ hg, prod_add]
  refine sum_le_sum fun t h => ?_
  simp only [prod_const_one, mul_one, g, integral_const_mul]
  have hs := mul_le_mul_of_nonneg_left (hb t (mem_powerset.mp h))
    (exp_nonneg (-∑ i ∈ t, price i - ∑ i ∈ t, margin i))
  refine hs.trans_eq ?_
  rw [← exp_add, ← Real.exp_sum, sum_neg_distrib]
  congr 1
  ring

/-- With no margin the factor is exactly two per test. -/
theorem excess_moment (s : Finset ι) (f : ι → Ω → ℝ) (price : ι → ℝ)
    (hf : ∀ i ∈ s, Measurable (f i))
    (hi : ∀ t ⊆ s, Integrable (fun x => exp (∑ i ∈ t, f i x)) μ)
    (hb : ∀ t ⊆ s, (∫ x, exp (∑ i ∈ t, f i x) ∂μ) ≤ exp (∑ i ∈ t, price i)) :
    Integrable (fun x => exp (∑ i ∈ s, max (f i x - price i) 0)) μ ∧
    (∫ x, exp (∑ i ∈ s, max (f i x - price i) 0) ∂μ) ≤ 2 ^ s.card := by
  simpa only [sub_zero, neg_zero, exp_zero, one_add_one_eq_two, prod_const] using
    excess_source s f price (fun _ => 0) hf hi hb

/-- The selected sets and the rates can change at every layer.
A convex average of the excesses still costs just two per site
independently of the number of layers. -/
theorem weighted_excess {J : Type*} (r : Finset J) (w : J → ℝ)
    (hw : ∀ j ∈ r, 0 ≤ w j) (hw' : ∑ j ∈ r, w j = 1)
    (s : Finset ι) (f : J → ι → Ω → ℝ) (price : J → ι → ℝ)
    (hf : ∀ j ∈ r, ∀ i ∈ s, Measurable (f j i))
    (hi : ∀ j ∈ r, ∀ t ⊆ s, Integrable (fun x => exp (∑ i ∈ t, f j i x)) μ)
    (hb : ∀ j ∈ r, ∀ t ⊆ s, (∫ x, exp (∑ i ∈ t, f j i x) ∂μ) ≤
      exp (∑ i ∈ t, price j i)) :
    Integrable (fun x => exp (∑ i ∈ s, ∑ j ∈ r, w j * max (f j i x - price j i) 0)) μ ∧
    (∫ x, exp (∑ i ∈ s, ∑ j ∈ r, w j * max (f j i x - price j i) 0) ∂μ) ≤
        2 ^ s.card := by
  let e (j : J) (x : Ω) := ∑ i ∈ s, max (f j i x - price j i) 0
  have he (j) (hj : j ∈ r) : Integrable (fun x => exp (e j x)) μ ∧
      (∫ x, exp (e j x) ∂μ) ≤ 2 ^ s.card :=
    excess_moment s (f j) (price j) (hf j hj) (hi j hj) (hb j hj)
  have hk (j) (hj : j ∈ r) : Integrable (fun x => w j * exp (e j x)) μ :=
    (he j hj).1.const_mul _
  have hx (x : Ω) : exp (∑ i ∈ s, ∑ j ∈ r, w j * max (f j i x - price j i) 0) ≤
      ∑ j ∈ r, w j * exp (e j x) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    simpa only [smul_eq_mul] using
      convexOn_exp.map_sum_le (p := fun j => e j x) hw hw' (fun _ _ => Set.mem_univ _)
  have hm : Measurable (fun x => exp (∑ i ∈ s, ∑ j ∈ r, w j *
      max (f j i x - price j i) 0)) :=
    (Finset.measurable_sum _ fun i hi' => Finset.measurable_sum _ fun j hj =>
      (((hf j hj i hi').sub measurable_const).max measurable_const).const_mul _).exp
  have ht := integrable_finsetSum r hk
  have hI := ht.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hx x)
  refine ⟨hI,(integral_mono hI ht hx).trans ?_⟩
  rw [integral_finsetSum _ hk]
  simp_rw [integral_const_mul]
  refine (sum_le_sum (s := r) fun j hj =>
    mul_le_mul_of_nonneg_left (he j hj).2 (hw j hj)).trans_eq ?_
  rw [← sum_mul, hw', one_mul]

end Mettapedia.ProbabilityTheory.FiniteExponentialSources
