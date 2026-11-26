/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonAxialBoundary

/-!
# Axial profiles with a globally quiet boundary

A finite translate average reduces the second difference of the axial
slope. One rescaling then places the full corrected coarse slope in
the half-threshold plateau while preserving the slope on affine strips
up to an explicit loss.
-/

noncomputable section
set_option autoImplicit false

open Finset

namespace Mettapedia.QuantumTheory.YangMills.WilsonAxialBoundary

variable {ι : Type*} [AddCommGroup ι] [One ι]

/-- Average an axial profile over consecutive translates. -/
def shiftAverage (R : ℕ) (h : ι → ℝ) (x : ι) : ℝ :=
  (∑ i ∈ range R, h (x + i • (1 : ι))) / (R : ℝ)

def plateauScale (R : ℕ) : ℝ := 3 * (R : ℝ) / (3 * (R : ℝ) + 2)

def plateauProfile (R : ℕ) (h : ι → ℝ) (x : ι) : ℝ :=
  plateauScale R * shiftAverage R h x

private lemma shiftAverage_firstDifference (R : ℕ) (h : ι → ℝ) (x : ι) :
    shiftAverage R h (x + 1) - shiftAverage R h x =
      shiftAverage R (fun y => h (y + 1) - h y) x := by
  rw [shiftAverage, shiftAverage, shiftAverage, ← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [add_right_comm x 1 (i • (1 : ι))]

private lemma abs_shiftAverage_le {R : ℕ} (hR : 0 < R) {g : ι → ℝ} {M : ℝ}
    (hg : ∀ x, |g x| ≤ M) (x : ι) : |shiftAverage R g x| ≤ M := by
  have hRp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [shiftAverage, abs_div, abs_of_pos hRp, div_le_iff₀ hRp]
  calc
    |∑ i ∈ range R, g (x + i • (1 : ι))| ≤ ∑ i ∈ range R, |g (x + i • (1 : ι))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range R, M := sum_le_sum (fun i _ => hg _)
    _ = M * R := by simp [mul_comm]

private lemma sum_shift_sub (R : ℕ) (g : ι → ℝ) (x : ι) :
    (∑ i ∈ range R, g ((x + 1) + i • (1 : ι))) -
       ∑ i ∈ range R, g (x + i • (1 : ι)) =
         g (x + R • (1 : ι)) - g x := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, sum_range_succ, succ_nsmul]
    have he : ((x + 1) + R • (1 : ι)) = x + (R • (1 : ι) + 1) := by abel
    rw [he]
    linarith only [ih]

/-- The average has a first-difference bound even if the original field
has sharp turns. -/
theorem shiftAverage_step_le {R : ℕ} (hR : 0 < R) {g : ι → ℝ} {M : ℝ}
    (hg : ∀ x, |g x| ≤ M) (x : ι) :
    |shiftAverage R g (x + 1) - shiftAverage R g x| ≤ (2 * M) / R := by
  have hRp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [shiftAverage, shiftAverage, ← sub_div, sum_shift_sub, abs_div, abs_of_pos hRp]
  apply div_le_div_of_nonneg_right _ hRp.le
  exact (abs_sub _ _).trans (by linarith only [hg (x + R • (1 : ι)), hg x])

private lemma coarseProfile_firstDifference (c : ℝ) (h : ι → ℝ) (x : ι) :
    coarseProfile c h (x + 1) - coarseProfile c h x =
      (h (x + 1) - h x) + c * laplacian (fun y => h (y + 1) - h y) x := by
  simp only [coarseProfile, laplacian, add_sub_cancel_right, sub_add_cancel]
  ring

private lemma plateauScale_nonneg (R : ℕ) : 0 ≤ plateauScale R := by
  unfold plateauScale
  positivity

/-- At every lattice position, the corrected slope is in the plateau for
every classical history coefficient between zero and one sixth. -/
theorem coarseProfile_plateau_step_le {R : ℕ} (hR : 0 < R) (h : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hc_max : c ≤ 1 / 6)
    (hh : ∀ x, |h (x + 1) - h x| ≤ 1 / 2) (x : ι) :
    |coarseProfile c (plateauProfile R h) (x + 1) -
      coarseProfile c (plateauProfile R h) x| ≤ 1 / 2 := by
  let g (y : ι) := h (y + 1) - h y
  let a := shiftAverage R g
  have hstep (y : ι) :
      plateauProfile R h (y + 1) - plateauProfile R h y = plateauScale R * a y := by
    rw [plateauProfile, plateauProfile, ← mul_sub, shiftAverage_firstDifference]
  rw [coarseProfile_firstDifference]
  simp only [hstep, laplacian]
  have he : plateauScale R * a x + c *
      (2 * (plateauScale R * a x) - plateauScale R * a (x - 1) -
          plateauScale R * a (x + 1)) =
      plateauScale R * (a x + c * ((a x - a (x - 1)) + (a x - a (x + 1)))) := by ring
  rw [he, abs_mul, abs_of_nonneg (plateauScale_nonneg R)]
  have hl : |a x - a (x - 1)| ≤ 1 / (R : ℝ) := by
    have hb := shiftAverage_step_le hR hh (x - 1)
    norm_num at hb
    simpa only [a, g, one_div, sub_add_cancel] using hb
  have hr : |a x - a (x + 1)| ≤ 1 / (R : ℝ) := by
    rw [abs_sub_comm]
    have hb := shiftAverage_step_le hR hh x
    norm_num at hb
    simpa only [a, g, one_div] using hb
  have hd : |(a x - a (x - 1)) + (a x - a (x + 1))| ≤ 2 / (R : ℝ) := by
    apply (abs_add_le _ _).trans
    linarith only [hl, hr, show 1 / (R : ℝ) + 1 / R = 2 / R by ring]
  calc
    _ ≤ plateauScale R * (|a x| + c * (2 / (R : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (plateauScale_nonneg R)
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg hc]
      gcongr
    _ ≤ plateauScale R * (1 / 2 + (1 / 6) * (2 / (R : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (plateauScale_nonneg R)
      exact add_le_add (abs_shiftAverage_le hR hh x)
        (mul_le_mul_of_nonneg_right hc_max (by positivity))
    _ = 1 / 2 := by
      unfold plateauScale
      have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR)
      have hp : (3 : ℝ) * R + 2 ≠ 0 := by positivity
      field_simp
      ring

/-- On an affine strip long enough to contain the averaging interval the
slope loses exactly the common rescaling factor. -/
theorem plateauProfile_step_of_affine {R : ℕ} (hR : 0 < R)
    (h : ι → ℝ) (x : ι) (a : ℝ)
    (hh : ∀ i ∈ range R, h (x + i • (1 : ι) + 1) - h (x + i • (1 : ι)) = a) :
    plateauProfile R h (x + 1) - plateauProfile R h x = plateauScale R * a := by
  rw [plateauProfile, plateauProfile, ← mul_sub, shiftAverage_firstDifference, shiftAverage]
  congr 1
  rw [sum_congr rfl hh]
  simp only [sum_const, card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ a (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR))

theorem plateauSlope_deficit (R : ℕ) :
    1 / 2 - plateauScale R * (1 / 2) = 1 / (3 * (R : ℝ) + 2) := by
  have hp : (3 : ℝ) * R + 2 ≠ 0 := by positivity
  unfold plateauScale
  field_simp
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonAxialBoundary
