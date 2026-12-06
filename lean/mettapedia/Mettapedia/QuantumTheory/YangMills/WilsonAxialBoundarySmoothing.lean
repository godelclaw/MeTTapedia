/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonAxialBoundary
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Axial profiles with a globally quiet boundary

A finite translate average reduces the second difference of the axial
slope. One rescaling then places the full corrected coarse slope in
the half-threshold plateau while preserving the slope on affine strips
up to an explicit loss.

For an alternating retained profile the same axial recurrence gives
an exact reverse transfer coefficient, including the older variance shifts.

For a transverse Fourier mode, the pinned even-odd pair has a
uniform quadratic lower bound. On a free slab the reflected harmonic
mode has an exact recurrence and an explicit normal response.
-/

noncomputable section
set_option autoImplicit false

open Finset

namespace Mettapedia.QuantumTheory.YangMills.WilsonAxialBoundary

open WilsonDyadicGeometry

/-- Quantify the transferred amplitude for an alternating retained profile
using the same variance shift as the general axial recurrence. -/
theorem alternating_fineProfile_ratio {n : ℕ} (h : ZMod (n + 3) → ℝ)
    (halt : ∀ x, h (x + 1) = -h x) (c : ℝ) (z : ZMod (doubleIndex n + 3)) :
    2 * (3 + 2 * c) * coarseProfile c (fineProfile h) z =
      (1 + 2 * c) * coarseProfile (1 / 8 + c / 4) h (halfCoordinate n z) := by
  have hleft (x : ZMod (n + 3)) : h (x - 1) = -h x := by
    have hr := halt (x - 1)
    rw [sub_add_cancel] at hr
    linarith only [hr]
  have hΔ (x : ZMod (n + 3)) : laplacian h x = 4 * h x := by
    unfold laplacian
    rw [hleft, halt]
    ring
  unfold coarseProfile
  rw [fineProfile_laplacian, hΔ]
  dsimp only [fineProfile]
  rw [hleft, halt]
  split_ifs <;> ring

/-- Two older eliminations and the next kernel give a current amplitude
of exactly twenty-one over one hundred and six times the retained one. -/
theorem alternating_threeKernel_ratio {n : ℕ} (h : ZMod (n + 3) → ℝ)
    (halt : ∀ x, h (x + 1) = -h x) (z : ZMod (doubleIndex n + 3)) :
    coarseProfile (5 / 32) (fineProfile h) z =
      (21 / 106) * coarseProfile (21 / 128) h (halfCoordinate n z) := by
  have hr := alternating_fineProfile_ratio h halt (5 / 32) z
  norm_num at hr ⊢
  linarith only [hr]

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

/-- The pinned pair controls its low and high transverse aliases.
The pair observation and normal difference control the low alias,
and the transverse potential controls the high alias. -/
theorem pinnedAliasPair_mass_le (a b mass u₀ u₁ v₀ v₁ : ℝ)
    (ha : 1 / 2 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1) (hmass : 3 ≤ mass) :
    (u₀ ^ 2 + u₁ ^ 2 + v₀ ^ 2 + v₁ ^ 2) / 4 ≤
      2 * (u₀ - u₁) ^ 2 + 2 * mass * (v₀ ^ 2 + v₁ ^ 2) +
        (a * (u₀ + u₁) + b * (v₀ + v₁)) ^ 2 := by
  let low := u₀ + u₁
  let high := v₀ + v₁
  let obs := a * low + b * high
  have ha₂ : (1 / 4 : ℝ) ≤ a ^ 2 := by
    nlinarith only [ha, mul_nonneg (show 0 ≤ a - 1 / 2 by linarith)
      (show 0 ≤ a + 1 / 2 by linarith)]
  have hb₂ : b ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ 1 + b by linarith)]
  have hlow : low ^ 2 / 4 ≤ (a * low) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha₂ (sq_nonneg low)]
  have hsplit : (a * low) ^ 2 ≤ 2 * (obs ^ 2 + (b * high) ^ 2) := by
    dsimp only [obs]
    nlinarith only [sq_nonneg (a * low + 2 * (b * high))]
  have hhigh : (b * high) ^ 2 ≤ 2 * (v₀ ^ 2 + v₁ ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hb₂ (sq_nonneg high)
    dsimp only [high] at h ⊢
    nlinarith only [h, sq_nonneg (v₀ - v₁)]
  have hcontrol : (u₀ + u₁) ^ 2 ≤ 8 * obs ^ 2 + 16 * (v₀ ^ 2 + v₁ ^ 2) := by
    dsimp only [low] at hlow
    linarith only [hlow, hsplit, hhigh]
  change _ ≤ 2 * (u₀ - u₁) ^ 2 + 2 * mass * (v₀ ^ 2 + v₁ ^ 2) + obs ^ 2
  nlinarith only [hcontrol, sq_nonneg (u₀ - u₁), sq_nonneg v₀, sq_nonneg v₁,
    mul_le_mul_of_nonneg_right hmass (add_nonneg (sq_nonneg v₀) (sq_nonneg v₁))]

/-- The even solution of the scalar free-slab difference equation,
normalized to one at the two endpoints. -/
def reflectedHarmonicMode (κ length x : ℝ) : ℝ :=
  Real.cosh (κ * (length / 2 - x)) / Real.cosh (κ * (length / 2))

theorem reflectedHarmonicMode_endpoints (κ length : ℝ) :
    reflectedHarmonicMode κ length 0 = 1 ∧ reflectedHarmonicMode κ length length = 1 := by
  have hn := (Real.cosh_pos (κ * (length / 2))).ne'
  constructor
  · simp [reflectedHarmonicMode, hn]
  · rw [reflectedHarmonicMode, show κ * (length / 2 - length) = -(κ * (length / 2)) by ring,
      Real.cosh_neg, div_self hn]

theorem reflectedHarmonicMode_recurrence (κ length x : ℝ) :
    reflectedHarmonicMode κ length (x - 1) + reflectedHarmonicMode κ length (x + 1) =
      2 * Real.cosh κ * reflectedHarmonicMode κ length x := by
  unfold reflectedHarmonicMode
  rw [show κ * (length / 2 - (x - 1)) = κ * (length / 2 - x) + κ by ring,
    show κ * (length / 2 - (x + 1)) = κ * (length / 2 - x) - κ by ring,
    Real.cosh_add, Real.cosh_sub, ← add_div]
  ring

theorem reflectedHarmonicMode_sub_two (κ length x : ℝ) :
    reflectedHarmonicMode κ length x - reflectedHarmonicMode κ length (x + 2) =
      2 * Real.sinh κ * Real.sinh (κ * (length / 2 - (x + 1))) /
        Real.cosh (κ * (length / 2)) := by
  unfold reflectedHarmonicMode
  rw [show κ * (length / 2 - x) = κ * (length / 2 - (x + 1)) + κ by ring,
    show κ * (length / 2 - (x + 2)) = κ * (length / 2 - (x + 1)) - κ by ring,
    Real.cosh_add, Real.cosh_sub, ← sub_div]
  ring

/-- A fixed fraction of the normal mode survives within a quarter decay
length of the nearer end, when the other end is sufficiently far away. -/
theorem sinh_sub_ge_cosh_eighth {height displacement : ℝ}
    (hh : 3 / 4 ≤ height) (hd : displacement ≤ 1 / 4) :
    Real.cosh height / 8 ≤ Real.sinh (height - displacement) := by
  have htail : 1 / 2 ≤ height - displacement := by linarith only [hh, hd]
  have hlead : 3 / 4 * Real.exp height ≤ Real.exp (height - displacement) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm (3 / 4 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (-displacement), hd]
  have hdecay : Real.exp (-(height - displacement)) ≤
      Real.exp (height - displacement) / 2 := by
    have h := Real.add_one_le_exp (2 * (height - displacement))
    have htwo : 2 ≤ Real.exp (2 * (height - displacement)) := by linarith only [htail, h]
    have hmul := mul_le_mul_of_nonneg_left htwo (Real.exp_pos (-(height - displacement))).le
    rw [← Real.exp_add, show -(height - displacement) + 2 * (height - displacement) =
      height - displacement by ring] at hmul
    linarith only [hmul]
  have hcosh : Real.exp (-height) ≤ Real.exp height :=
    Real.exp_le_exp.mpr (by linarith only [hh])
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith only [hlead, hdecay, hcosh, (Real.exp_pos height).le]

section AxialDirichlet

variable {n : ℕ}

private theorem axialDirichlet_nonneg (D : Finset (ZMod (n + 3))) (h : ZMod (n + 3) → ℝ)
    (hheld : ∃ x, x ∉ D) (hfree : ∀ x ∈ D, laplacian h x = 0)
    (hdata : ∀ x ∉ D, 0 ≤ coarseProfile (1 / 8) h x) : ∀ x, 0 ≤ h x := by
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image univ h (by exact univ_nonempty)
  have hle (y : ZMod (n + 3)) := hmin y (mem_univ y)
  by_contra! hnegative
  obtain ⟨y, hy⟩ := hnegative
  have hx : h x < 0 := (hle y).trans_lt hy
  have hstep (i : ZMod (n + 3)) (hi : h i = h x) : h (i + 1) = h x := by
    have hΔ : laplacian h i ≤ 0 := by
      unfold laplacian
      linarith only [hle (i - 1), hle (i + 1), hi]
    have hiD : i ∈ D := by
      by_contra hout
      have hB := hdata i hout
      unfold coarseProfile at hB
      linarith only [hB, hi, hx, hΔ]
    have hzero := hfree i hiD
    unfold laplacian at hzero
    linarith only [hzero, hi, hle (i - 1), hle (i + 1)]
  have hind (k : ℕ) : h (x + (k : ZMod (n + 3))) = h x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact hstep _ ih
  obtain ⟨b, hb⟩ := hheld
  have hh : h b = h x := by
    have ht := hind (b - x).val
    rwa [ZMod.natCast_zmod_val, show x + (b - x) = b by abel] at ht
  have hbP := hdata b hb
  unfold coarseProfile laplacian at hbP
  linarith only [hbP, hh, hx, hle (b - 1), hle (b + 1)]

/-- The axial field is harmonic on the free mask and has a positive
zeroth-order term at each held site. The data therefore bound its range. -/
theorem axialDirichlet_mem_Icc (D : Finset (ZMod (n + 3))) (h : ZMod (n + 3) → ℝ)
    (hheld : ∃ x, x ∉ D) (hfree : ∀ x ∈ D, laplacian h x = 0)
    (hdata : ∀ x ∉ D, coarseProfile (1 / 8) h x ∈ Set.Icc (0 : ℝ) 1) (x : ZMod (n + 3)) :
    h x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨axialDirichlet_nonneg D h hheld hfree (fun y hy => (hdata y hy).1) x, ?_⟩
  have hu := axialDirichlet_nonneg D (fun y => 1 - h y) hheld
    (fun y hy => by
      have hh := hfree y hy
      unfold laplacian at hh ⊢
      linarith only [hh])
    (fun y hy => by
      have hh := (hdata y hy).2
      unfold coarseProfile laplacian at hh ⊢
      linarith only [hh]) x
  linarith only [hu]

/-- Two held sites with values one and zero differ by at least three
fifths in the harmonic coordinate of the exact axial mode. -/
theorem axialDirichlet_endpoint_drop (D : Finset (ZMod (n + 3))) (h : ZMod (n + 3) → ℝ)
    (hfree : ∀ x ∈ D, laplacian h x = 0)
    (hdata : ∀ x ∉ D, coarseProfile (1 / 8) h x ∈ Set.Icc (0 : ℝ) 1)
    {a b : ZMod (n + 3)} (ha : a ∉ D)
    (hleft : coarseProfile (1 / 8) h a = 1) (hright : coarseProfile (1 / 8) h b = 0) :
    3 / 5 ≤ h a - h b := by
  have hbox := axialDirichlet_mem_Icc D h ⟨a, ha⟩ hfree hdata
  unfold coarseProfile laplacian at hleft hright
  linarith only [hleft, hright, (hbox (a - 1)).1, (hbox (a + 1)).1,
    (hbox (b - 1)).2, (hbox (b + 1)).2]

/-- The drop between the two held endpoints is distributed evenly over
the edges of a harmonic one-dimensional interval. -/
theorem harmonicSlab_step_drop (N : ℕ) (h : ℕ → ℝ)
    (hfree : ∀ k < N, 2 * h (k + 1) - h k - h (k + 2) = 0)
    (hend : 3 / 5 ≤ h 0 - h (N + 1)) (j : ℕ) (hj : j ≤ N) :
    3 / (5 * ((N : ℝ) + 1)) ≤ h j - h (j + 1) := by
  have hstep (k : ℕ) (hk : k ≤ N) : h k - h (k + 1) = h 0 - h 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have ht := hfree k (by omega)
      have hs := ih (by omega)
      change h (k + 1) - h (k + 2) = _
      linarith only [ht, hs]
  have htotal (k : ℕ) (hk : k ≤ N + 1) :
      h 0 - h k = (k : ℝ) * (h 0 - h 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := hstep k (by omega)
      have hh := ih (by omega)
      rw [Nat.cast_succ]
      change h 0 - h (k + 1) = _
      nlinarith only [hd, hh]
  have he := htotal (N + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at he
  rw [hstep j hj, div_le_iff₀ (by positivity)]
  nlinarith only [hend, he]

end AxialDirichlet

end Mettapedia.QuantumTheory.YangMills.WilsonAxialBoundary
