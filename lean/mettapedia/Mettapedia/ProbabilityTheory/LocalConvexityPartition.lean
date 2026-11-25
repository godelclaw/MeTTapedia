import Mettapedia.ProbabilityTheory.LocalConvexity

/-! A squared partition of unity transfers local quadratic lower bounds.
The error charges only rows that couple different local weights. -/

noncomputable section
set_option autoImplicit false

open Finset
open scoped Classical

namespace Mettapedia.ProbabilityTheory.LocalConvexity

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] [DecidableEq ι] in
private theorem overlap_defect (w : κ → ι → ℝ)
    (hw : ∀ i, ∑ c, (w c i)^2 = 1) (i k : ι) :
    1 - ∑ c, w c i * w c k = (∑ c, (w c i - w c k)^2) / 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, hw]
  ring

/-- Combining local lower bounds on a selected set costs the overlap
defect times the absolute row and column bound on the full space. -/
theorem lower_of_square_partition
    (B : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ)
    (a : ι → ι → ℝ) (w : κ → ι → ℝ) (A : ι → E) (P : Finset ι)
    {K ε γ : ℝ} (hε : 0 ≤ ε) (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i, ∑ k, a i k ≤ K) (hcol : ∀ k, ∑ i, a i k ≤ K)
    (hentry : ∀ i k, |B (Pi.single i (A i)) (Pi.single k (A k))| ≤
      a i k * ‖A i‖ * ‖A k‖)
    (hw : ∀ i, ∑ c, (w c i)^2 = 1)
    (hdefect : ∀ i k, a i k ≠ 0 → (∑ c, (w c i - w c k)^2) / 2 ≤ ε)
    (hlocal : ∀ c, γ * (∑ i ∈ P, ‖scale (w c) A i‖^2) ≤
      B (scale (w c) A) (scale (w c) A)) :
    γ * (∑ i ∈ P, ‖A i‖^2) - ε * K * mass A ≤ B A A := by
  have hmass :
      (∑ c, γ * (∑ i ∈ P, ‖scale (w c) A i‖^2)) =
        γ * (∑ i ∈ P, ‖A i‖^2) := by
    simp only [scale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_sum]
    congr 1
    rw [sum_comm]
    simp only [← sum_mul, hw, one_mul]
  have hsum : γ * (∑ i ∈ P, ‖A i‖^2) ≤
      ∑ c, B (scale (w c) A) (scale (w c) A) := by
    rw [← hmass]
    exact sum_le_sum (fun c _ => hlocal c)
  let b (i k : ι) := B (Pi.single i (A i)) (Pi.single k (A k))
  have hform : (∑ c, B (scale (w c) A) (scale (w c) A)) - B A A =
      ∑ i, ∑ k, ((∑ c, w c i * w c k) - 1) * b i k := by
    simp_rw [bilinear_scale]
    change (∑ c, ∑ i, ∑ k, (w c i * w c k) * b i k) - B A A = _
    rw [bilinear_sum B A A, sum_comm, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_comm, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [← sum_mul, sub_mul, one_mul]
  have hpair (i k : ι) :
      ((∑ c, w c i * w c k) - 1) * b i k ≤
        ε * (a i k * ‖A i‖ * ‖A k‖) := by
    by_cases h : a i k = 0
    · have hz : b i k = 0 := by
        have he := hentry i k
        simpa only [h, zero_mul, abs_nonpos_iff] using he
      simp [hz, h]
    · have he := overlap_defect w hw i k
      have hn : 0 ≤ (∑ c, (w c i - w c k)^2) / 2 := by positivity
      have hd : |(∑ c, w c i * w c k) - 1| ≤ ε := by
        rw [abs_sub_comm, he, abs_of_nonneg hn]
        exact hdefect i k h
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hd (hentry i k) (abs_nonneg _) hε
  have herr :
      (∑ c, B (scale (w c) A) (scale (w c) A)) - B A A ≤ ε * K * mass A := by
    rw [hform]
    calc
      _ ≤ ∑ i, ∑ k, ε * (a i k * ‖A i‖ * ‖A k‖) :=
        sum_le_sum (fun i _ => sum_le_sum (fun k _ => hpair i k))
      _ ≤ _ := by
        simp only [← mul_sum, mul_assoc]
        have hs := row_column_bound a (fun i => ‖A i‖) ha hrow hcol
        simpa only [abs_of_nonneg (norm_nonneg _), mass, mul_assoc]
          using mul_le_mul_of_nonneg_left hs hε
  linarith only [hsum, herr]

omit [Fintype ι] [DecidableEq ι] in
/-- Uniformly covering windows give a squared partition whose defect
is the fraction of windows containing the first point alone. -/
theorem uniform_cover_identity (inside : κ → ι → Prop) {N : ℕ} (hN : 0 < N)
    (hcount : ∀ i, (univ.filter (fun c => inside c i)).card = N) :
    let w (c : κ) (i : ι) := if inside c i then (Real.sqrt (N : ℝ))⁻¹ else 0
    (∀ i, ∑ c, (w c i)^2 = 1) ∧
      ∀ i k, (∑ c, (w c i - w c k)^2) / 2 =
        ((univ.filter (fun c => inside c i ∧ ¬inside c k)).card : ℝ) / N := by
  intro w
  classical
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hwidth : ((Real.sqrt (N : ℝ))⁻¹)^2 = (N : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hN'.le]
  have hdiag (i : ι) : ∑ c, (w c i)^2 = 1 := by
    have hf (c : κ) : (w c i)^2 = if inside c i then (N : ℝ)⁻¹ else 0 := by
      by_cases hc : inside c i <;> simp [w, hc, hwidth]
    simp only [hf, ← sum_filter, sum_const, nsmul_eq_mul, hcount,
      mul_inv_cancel₀ hN'.ne']
  refine ⟨hdiag, fun i k => ?_⟩
  have hp (c : κ) : w c i * w c k =
      if inside c i ∧ inside c k then (N : ℝ)⁻¹ else 0 := by
    by_cases hi : inside c i <;> by_cases hk : inside c k
    all_goals simp [w, hi, hk, ← pow_two, hwidth]
  have hc := card_filter_add_card_filter_not
    (s := univ.filter (fun c : κ => inside c i)) (fun c => inside c k)
  rw [hcount i] at hc
  have hf₁ : (univ.filter (fun c : κ => inside c i)).filter (fun c => inside c k) =
      univ.filter (fun c : κ => inside c i ∧ inside c k) := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
  have hf₂ : (univ.filter (fun c : κ => inside c i)).filter (fun c => ¬inside c k) =
      univ.filter (fun c : κ => inside c i ∧ ¬inside c k) := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
  rw [hf₁, hf₂] at hc
  have hc' := congrArg (fun n : ℕ => (n : ℝ)) hc
  push_cast at hc'
  rw [← overlap_defect w hdiag, show (∑ c, w c i * w c k) =
      ((univ.filter (fun c => inside c i ∧ inside c k)).card : ℝ) * (N : ℝ)⁻¹ by
    simp only [hp, ← sum_filter, sum_const, nsmul_eq_mul]]
  apply (eq_div_iff hN'.ne').mpr
  rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hN'.ne', mul_one]
  linarith only [hc']

end Mettapedia.ProbabilityTheory.LocalConvexity
