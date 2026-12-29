import Mettapedia.Analysis.LogDetVariation
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Jacobian bounds from rows and return paths

For a perturbation with small absolute row sums we keep the signed
divergence term in the real logarithm of the determinant. Any nonnegative
majorant for the return paths bounds the remainder. A uniform estimate
only needs a maximum entry in the returning column. Neither symmetry
nor small column sums are required.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.RowLogDet

open Matrix Finset Set LogDetVariation
open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι}

/-- The bound on a column after the perturbation returns along paths
of positive length. -/
def Majorizes (A B : Mat ι) : Prop :=
  ∀ i j, |A i j| + ∑ k, |A i k| * B k j ≤ B i j

theorem unit_segment (ha : ∀ i, ∑ j, |A i j| < 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (1 + t • A).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hoff : ∀ j ∈ univ.erase i, ‖(1 + t • A) i j‖ = t * |A i j| := by
    intro j hj
    have hij := (ne_of_mem_erase hj).symm
    simp [hij, Real.norm_eq_abs, abs_of_nonneg ht.1]
  rw [sum_congr rfl hoff, ← Finset.mul_sum, sum_erase_eq_sub (mem_univ i)]
  have hs : t * ∑ j, |A i j| < 1 :=
    (mul_le_of_le_one_left (by positivity) ht.2).trans_lt (ha i)
  have he := abs_add_le (1 + t * A i i) (-(t * A i i))
  rw [add_neg_cancel_right, abs_one, abs_neg, abs_mul, abs_of_nonneg ht.1] at he
  rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  linarith

theorem majorant_resolvent (ha : ∀ i, ∑ j, |A i j| < 1)
    (hm : Majorizes A B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i j : ι) :
    |((1 + t • A)⁻¹ * A) i j| ≤ B i j := by
  let R := (1 + t • A)⁻¹ * A
  have he : R + t • (A * R) = A := by
    rw [← Matrix.smul_mul]
    nth_rw 1 [← Matrix.one_mul R]
    rw [← Matrix.add_mul]
    unfold R
    rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (unit_segment ha ht)), Matrix.one_mul]
  let d (k : ι) := |R k j| - B k j
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (univ : Finset ι) d ⟨i, mem_univ i⟩
  suffices d k ≤ 0 from sub_nonpos.mp ((hk i (mem_univ i)).trans this)
  by_contra! h
  have hu : |(A * R) k j| ≤ ∑ u, |A k u| * (B u j + d k) := by
    rw [Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro u hu
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (hk u hu)) (abs_nonneg _)
  have hl : |R k j| ≤ |A k j| + |(A * R) k j| := by
    have ht' := congrArg (fun M : Mat ι => M k j) he
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ht'
    conv_lhs => rw [show R k j = A k j - t * (A * R) k j by linarith]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ht.2)
  simp_rw [mul_add] at hu
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hu
  have hlt := mul_lt_of_lt_one_left h (ha k)
  dsimp only [d] at hlt hu
  linarith [hm k j]

/-- The nonlocal correction only pays for pairs of outgoing and returning entries. -/
theorem log_det_sub_trace (ha : ∀ i, ∑ j, |A i j| < 1)
    (hm : Majorizes A B) :
    |Real.log (1 + A).det - A.trace| ≤ (∑ i, ∑ j, |A i j| * B j i) / 2 := by
  let C := ∑ i, ∑ j, |A i j| * B j i
  let R (t : ℝ) := (1 + t • A)⁻¹ * A
  let f (t : ℝ) := cost (1 + t • A) - t * A.trace
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f ((R t).trace - A.trace) t := by
    intro t ht
    have hg : HasDerivAt (fun t : ℝ => 1 + t • A) A t := by
      simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const A).const_add (1 : Mat ι))
    exact (hasDerivAt_cost hg (unit_segment ha ht)).sub
      (by simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const A.trace))
  have hb : ∀ t ∈ Ico (0:ℝ) 1, ‖(R t).trace - A.trace‖ ≤ t * C := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have he : R t - A = -(t • (A * R t)) := by
      have he' : (1 + t • A) * R t = A := by
        unfold R
        rw [← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (unit_segment ha ht')), Matrix.one_mul]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at he'
      simpa using (congrArg (fun x : Mat ι => R t - x) he').symm
    rw [← trace_sub, he, trace_neg, trace_smul, smul_eq_mul, norm_neg, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg ht.1]
    apply mul_le_mul_of_nonneg_left _ ht.1
    rw [Matrix.trace]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (majorant_resolvent ha hm ht' j i) (abs_nonneg _)
  have hc : ∀ x : ℝ, HasDerivAt (fun t => t^2 * C / 2) (x * C) x := by
    intro x
    convert (((hasDerivAt_id' x).pow 2).mul_const C).div_const 2 using 1
    all_goals first | rfl | (norm_num; ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [f, cost]) hc hb (x := 1) (right_mem_Icc.mpr zero_le_one)
  simpa [f, C, cost, Real.norm_eq_abs] using h

/-- The entry bound can vary with the returning column. -/
theorem column_bound {r : ℝ} (hr : r < 1) (ha : ∀ i, ∑ j, |A i j| ≤ r)
    {e : ι → ℝ} (he : ∀ i j, |A i j| ≤ e j) :
    |Real.log (1 + A).det - A.trace| ≤
      (∑ i, (∑ j, |A i j|) * (e i / (1 - r))) / 2 := by
  let B : Mat ι := Matrix.of fun _ j => e j / (1 - r)
  have hm : Majorizes A B := by
    intro i j
    simp only [B, of_apply, ← Finset.sum_mul]
    have hn := (abs_nonneg _).trans (he i j)
    have hd := sub_pos.mpr hr
    calc
      _ ≤ e j + r * (e j / (1 - r)) :=
        add_le_add (he i j) (mul_le_mul_of_nonneg_right (ha i) (by positivity))
      _ = _ := by field_simp; ring
  simpa only [B, of_apply, Finset.sum_mul] using
    log_det_sub_trace (fun i => (ha i).trans_lt hr) hm

/-- Under a common entry bound the second-order loss uses one row sum
and one entry, even for an arbitrarily nonsymmetric matrix. -/
theorem uniform_bound {r E : ℝ} (hr : r < 1) (ha : ∀ i, ∑ j, |A i j| ≤ r)
    (he : ∀ i j, |A i j| ≤ E) :
    |Real.log (1 + A).det - A.trace| ≤ Fintype.card ι * r * E / (2 * (1 - r)) := by
  refine (column_bound hr ha (e := fun _ => E) he).trans ?_
  calc
    _ ≤ (∑ _i : ι, r * (E / (1 - r))) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      have hn := (abs_nonneg _).trans (he i i)
      exact mul_le_mul_of_nonneg_right (ha i) (div_nonneg hn (sub_nonneg.mpr hr.le))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, div_mul_eq_div_div_swap]; ring

end Mettapedia.Analysis.RowLogDet
