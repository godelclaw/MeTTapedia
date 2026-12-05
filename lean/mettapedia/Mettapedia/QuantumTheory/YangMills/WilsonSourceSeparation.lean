/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonMaxwellBlock
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Separation of two Wilson curvature sources

Pinning the coordinate cycles leaves the range of the linear curl
unchanged. A neutral covariance row with a nonzero long-wave mode has
a distant entry whenever the near part of the mode test is small.
For three independent colors the Gaussian log determinant of a pair
of square sources is bounded below by six times the squared product
of source strength and this covariance entry.
-/

noncomputable section
set_option autoImplicit false

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonSourceSeparation

open StrongCouplingCrossing (Site Link Plaquette step)
open WilsonMaxwellBlock (curl curlAt)

/-- A point on the coordinate cycle through the origin in direction μ. -/
def axisSite {d n : ℕ} (μ : Fin d) (t : ZMod (n + 3)) : Site d n :=
  Function.update 0 μ t

/-- Subtract the parallel link on the coordinate cycle. -/
def pinAxes {d n : ℕ} {V : Type*} [AddCommGroup V] (A : Link d n → V) :
    Link d n → V := fun l => A l - A (axisSite l.2 (l.1 l.2), l.2)

@[simp] theorem pinAxes_axis {d n : ℕ} {V : Type*} [AddCommGroup V]
    (A : Link d n → V) (μ : Fin d) (t : ZMod (n + 3)) :
    pinAxes A (axisSite μ t, μ) = 0 := by
  simp [pinAxes, axisSite]

/-- The linear restriction to the pinned cycles leaves every plaquette
curl unchanged, including on the periodic seam. -/
theorem curl_pinAxes {d n : ℕ} {V : Type*} [AddCommGroup V] (A : Link d n → V) :
    curl (pinAxes A) = curl A := by
  funext p
  let μ := p.2.1.1
  let ν := p.2.1.2
  have h : μ < ν := p.2.2
  have hμ : (p.1 + step ν : Site d n) μ = p.1 μ := by
    simp [step, ne_of_lt h]
  have hν : (p.1 + step μ : Site d n) ν = p.1 ν := by
    simp [step, (ne_of_lt h).symm]
  change curlAt (pinAxes A) p.1 μ ν = curlAt A p.1 μ ν
  simp only [curlAt, pinAxes, hμ, hν]
  abel

/-- Any periodic linear curvature can be represented with all coordinate
cycles held at zero. -/
theorem exists_axis_pinned_with_curl {d n : ℕ} {V : Type*} [AddCommGroup V]
    (A : Link d n → V) :
    ∃ B : Link d n → V, (∀ μ t, B (axisSite μ t, μ) = 0) ∧ curl B = curl A :=
  ⟨pinAxes A, pinAxes_axis A, curl_pinAxes A⟩

/-- The spatially constant mode of any periodic plane curl vanishes. -/
theorem sum_plane_curl {d n : ℕ} {V : Type*} [AddCommGroup V]
    (A : Link d n → V) (μ ν : Fin d) :
    ∑ x : Site d n, curlAt A x μ ν = 0 := by
  have hshift (i j : Fin d) :
      (∑ x : Site d n, A (x + step i, j)) = ∑ x : Site d n, A (x, j) :=
    Equiv.sum_comp (Equiv.addRight (step i)) (fun x : Site d n => A (x, j))
  simp only [curlAt, sum_add_distrib, sum_sub_distrib, hshift]
  abel

section FiniteRow

variable {ι : Type*} [Fintype ι]

/-- A neutral row tested by a bounded mode has a distant entry if the
near contribution is at most half of the test value. -/
theorem exists_covariance_outside [Nonempty ι]
    (c mode : ι → ℝ) (near : Finset ι) {δ : ℝ}
    (hδ : 0 < δ) (hzero : ∑ i, c i = 0) (hmode : ∀ i, |mode i| ≤ 1)
    (htest : δ ≤ ∑ i, mode i * c i)
    (hnear : (∑ i ∈ near, |mode i - 1| * |c i|) ≤ δ / 2) :
    ∃ i ∉ near, δ / (8 * Fintype.card ι) ≤ |c i| := by
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let u := δ / (8 * N)
  have hu : 0 ≤ u := by exact div_nonneg hδ.le (by positivity)
  let f : ι → ℝ := fun i => (mode i - 1) * c i
  have hsum : δ ≤ ∑ i, f i := by
    simpa only [f, sub_mul, one_mul, sum_sub_distrib, hzero, sub_zero] using htest
  by_contra! hfar
  have hbounded (i : ι) : |mode i - 1| ≤ 2 := by
    have h := abs_sub (mode i) (1 : ℝ)
    rw [abs_one] at h
    linarith only [h, hmode i]
  have hnear' : ∑ i ∈ near, f i ≤ δ / 2 := by
    refine le_trans (sum_le_sum fun i _ => ?_) hnear
    simpa only [f, abs_mul] using le_abs_self (f i)
  have hfar' : ∑ i ∈ nearᶜ, f i ≤ δ / 4 := by
    calc
      ∑ i ∈ nearᶜ, f i ≤ ∑ _i ∈ nearᶜ, 2 * u := by
        apply sum_le_sum
        intro i hi
        have hc : |c i| ≤ u := (hfar i (mem_compl.mp hi)).le
        calc
          f i ≤ |mode i - 1| * |c i| := by simpa only [f, abs_mul] using le_abs_self (f i)
          _ ≤ 2 * u := mul_le_mul (hbounded i) hc (abs_nonneg _) (by norm_num)
      _ ≤ N * (2 * u) := by
        have hcard : ((nearᶜ : Finset ι).card : ℝ) ≤ N := by
          dsimp only [N]
          exact_mod_cast card_le_univ (nearᶜ : Finset ι)
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = δ / 4 := by dsimp [u]; field_simp; ring
  rw [← sum_add_sum_compl near f] at hsum
  linarith only [hsum, hnear', hfar', hδ]

/-- The near contribution can be checked by a whole-row square sum and
a uniform bound on the change of the mode on the near set. -/
theorem near_mode_le (c mode : ι → ℝ) (near : Finset ι) {M r : ℝ}
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hrow : ∑ i, c i ^ 2 ≤ M ^ 2)
    (hchange : ∀ i ∈ near, |mode i - 1| ≤ r) :
    (∑ i ∈ near, |mode i - 1| * |c i|) ≤ r * (√(near.card : ℝ) * M) := by
  have hsq : ∑ i ∈ near, c i ^ 2 ≤ M ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ near) (fun _ _ _ => sq_nonneg _)).trans hrow
  have hsqrt : √(∑ i ∈ near, |c i| ^ 2) ≤ M := by
    simp only [sq_abs]
    exact (Real.sqrt_le_left hM).mpr hsq
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt near (fun _ => (1 : ℝ)) (fun i => |c i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hCS
  calc
    ∑ i ∈ near, |mode i - 1| * |c i| ≤ ∑ i ∈ near, r * |c i| :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hchange i hi) (abs_nonneg _)
    _ ≤ r * (√(near.card : ℝ) * M) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hCS.trans (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))) hr

end FiniteRow

/-- The normalized three-color Gaussian square-source determinant
retains a contribution at least quadratic in the cross covariance.
The single-source diagonal q equals one minus twice the tilted variance. -/
theorem three_color_log_cross_lower (v c q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hc : |2 * v * c| < q) :
    6 * v ^ 2 * c ^ 2 ≤ -(3 / 2 : ℝ) * Real.log (1 - ((2 * v * c) / q) ^ 2) := by
  have hsq : (2 * v * c) ^ 2 < q ^ 2 := by
    rw [← sq_abs (2 * v * c)]
    exact sq_lt_sq' (by linarith only [hq, abs_nonneg (2 * v * c)]) hc
  have hsmall : ((2 * v * c) / q) ^ 2 < 1 := by
    rw [div_pow, div_lt_iff₀ (by positivity : 0 < q ^ 2), one_mul]
    exact hsq
  have hlarge : (2 * v * c) ^ 2 ≤ ((2 * v * c) / q) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity : 0 < q ^ 2)]
    have hq2 : q ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hq.le (sub_nonneg.mpr hq1), hq1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq2 (sq_nonneg (2 * v * c))
  have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hsmall)
  nlinarith only [hlarge, hlog]

/-- The Gaussian determinant of a positive cross block is bounded by
its trace with a constant depending on its spectral cap. -/
theorem three_color_log_det_sum_le {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    {r : ℝ} (hr : r < 1) (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ r) :
    0 ≤ ∑ i ∈ s, -(3 / 2 : ℝ) * Real.log (1 - z i) ∧
      (∑ i ∈ s, -(3 / 2 : ℝ) * Real.log (1 - z i)) ≤
        ((3 / 2 : ℝ) / (1 - r)) * ∑ i ∈ s, z i := by
  have hterm (i : ι) (hi : i ∈ s) :
      0 ≤ -(3 / 2 : ℝ) * Real.log (1 - z i) ∧
        -(3 / 2 : ℝ) * Real.log (1 - z i) ≤ ((3 / 2 : ℝ) / (1 - r)) * z i := by
    obtain ⟨hi0, hir⟩ := hz i hi
    have hpos : 0 < 1 - z i := sub_pos.mpr (hir.trans_lt hr)
    have hlog : Real.log (1 - z i) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
    have hinv := Real.one_sub_inv_le_log_of_pos hpos
    have heq : (1 - z i)⁻¹ - 1 = z i / (1 - z i) := by
      field_simp [hpos.ne']
      ring
    have hx : z i / (1 - z i) ≤ z i / (1 - r) :=
      div_le_div_of_nonneg_left hi0 (sub_pos.mpr hr) (by linarith)
    have hbound : -Real.log (1 - z i) ≤ z i / (1 - r) := by
      refine le_trans ?_ hx
      linarith only [hinv, heq]
    constructor
    · linarith only [hlog]
    · calc
        _ ≤ (3 / 2 : ℝ) * (z i / (1 - r)) := by linarith only [hbound]
        _ = _ := by ring
  refine ⟨sum_nonneg (fun i hi => (hterm i hi).1), ?_⟩
  rw [mul_sum]
  exact sum_le_sum (fun i hi => (hterm i hi).2)

end Mettapedia.QuantumTheory.YangMills.WilsonSourceSeparation
