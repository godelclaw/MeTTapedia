import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith

/-!
# Zeros of a holomorphic pencil with a real parameter

A perturbation vanishing to positive order can force a complex zero
for a real coefficient in a prescribed interval. The test only uses
its first potentially nonzero coefficient at the origin.
-/

noncomputable section
set_option autoImplicit false

open Metric Set Complex

namespace Mettapedia.Analysis.PencilZeros

variable {R : ℝ} {k : ℕ} {f B Q : ℂ → ℂ}

private lemma re_nonneg (u : ℂ) : 0 ≤ (sqrt u).re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  exact Real.sqrt_nonneg _

private lemma denom (u : ℂ) : 1 + sqrt u ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [add_re, one_re, zero_re] at he
  linarith [re_nonneg u]

private lemma barrier (w : ℂ) : ‖w / (1 + sqrt (1 + w)) ^ 2‖ ≤ 1 := by
  have hs : sqrt (1 + w) ^ 2 = 1 + w := by
    rw [Complex.sqrt, ← cpow_mul_nat]
    norm_num
  have hn : ‖sqrt (1 + w) - 1‖ ≤ ‖1 + sqrt (1 + w)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [add_re, sub_re, add_im, sub_im, one_re, one_im]
    nlinarith [re_nonneg (1 + w)]
  have he : w / (1 + sqrt (1 + w)) ^ 2 =
      (sqrt (1 + w) - 1) / (1 + sqrt (1 + w)) := by
    have := denom (1 + w)
    field_simp
    linear_combination -hs
  rw [he, norm_div]
  exact (div_le_one (norm_pos_iff.mpr (denom _))).mpr hn

/-- Slit avoidance bounds the leading coefficient with constant four. -/
theorem slit_bound (hR : 0 < R) (hk : k ≠ 0)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hcut : ∀ z ∈ closedBall (0 : ℂ) R, 1 + z ^ k * f z ∈ slitPlane) :
    R ^ k * ‖f 0‖ ≤ 4 := by
  let g (z : ℂ) := 1 + z ^ k * f z
  let u (z : ℂ) := f z / (1 + sqrt (g z)) ^ 2
  have hg : DifferentiableOn ℂ g (closedBall 0 R) :=
    (differentiableOn_const (1 : ℂ)).add ((differentiableOn_id.pow k).mul hf)
  have hs := Complex.differentiableOn_sqrt.comp hg (show MapsTo g (closedBall 0 R) slitPlane from hcut)
  have hu : DifferentiableOn ℂ u (closedBall 0 R) :=
    hf.div (((differentiableOn_const (1 : ℂ)).add hs).pow 2) (fun _ _ ↦ pow_ne_zero _ (denom _))
  have hd : DiffContOnCl ℂ u (ball 0 R) := hu.diffContOnCl_ball subset_rfl
  have hb (z : ℂ) (hz : z ∈ frontier (ball 0 R)) : ‖u z‖ ≤ 1 / R ^ k := by
    have he : ‖z‖ = R := by simpa using mem_sphere.mp (frontier_ball_subset_sphere hz)
    rw [le_div_iff₀ (by positivity), mul_comm, ← he, ← norm_pow, ← norm_mul]
    unfold u g
    rw [← mul_div_assoc]
    exact barrier _
  have hx := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hb
    (subset_closure (mem_ball_self hR))
  have hh : ‖u 0‖ = ‖f 0‖ / 4 := by
    unfold u g
    rw [zero_pow hk, zero_mul, add_zero, sqrt_one, norm_div, norm_pow, one_add_one_eq_two]
    norm_num
  rw [hh, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm] at hx
  exact hx

private lemma slit_of_segment {v : ℂ} (h : ∀ t ∈ Icc (0 : ℝ) 1, 1 + (t : ℂ) * v ≠ 0) :
    1 + v ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! hneg
  simp only [add_re, add_im, one_re, one_im, zero_add] at hneg
  have hn : v.re < 0 := by linarith [hneg.1]
  have ht : -1 / v.re ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg_of_nonpos (by norm_num) hn.le, by rw [div_le_iff_of_neg hn]; linarith [hneg.1]⟩
  apply h _ ht
  apply Complex.ext <;> simp [hneg.2, div_mul_cancel₀ _ hn.ne]

/-- If the interval length times the scaled leading coefficient exceeds
four, a member of the real pencil has a zero in the specified disk.
The interval can exclude zero, and the denominator can have zeros. -/
theorem exists_zero {a b : ℝ} (hab : a ≤ b) (hR : 0 < R) (hk : k ≠ 0)
    (hB : DifferentiableOn ℂ B (closedBall 0 R))
    (hQ : DifferentiableOn ℂ Q (closedBall 0 R))
    (h : 4 < R ^ k * ((b - a) * ‖Q 0 / B 0‖)) :
    ∃ t ∈ Icc a b, ∃ z ∈ closedBall (0 : ℂ) R, B z + (t : ℂ) * z ^ k * Q z = 0 := by
  by_contra! hzero
  let G (z : ℂ) := B z + (a : ℂ) * z ^ k * Q z
  have hn : ∀ z ∈ closedBall (0 : ℂ) R, G z ≠ 0 := hzero _ (left_mem_Icc.mpr hab)
  have hg : DifferentiableOn ℂ G (closedBall 0 R) :=
    hB.add (((differentiableOn_const (a : ℂ)).mul (differentiableOn_id.pow k)).mul hQ)
  let v (z : ℂ) := ((b - a : ℝ) : ℂ) * (Q z / G z)
  have hv : DifferentiableOn ℂ v (closedBall 0 R) :=
    (differentiableOn_const _).mul (hQ.div hg hn)
  have hc (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : 1 + z ^ k * v z ∈ slitPlane := by
    apply slit_of_segment
    intro t ht he
    have hu : a + t * (b - a) ∈ Icc a b :=
      ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hab)),
       by linarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hab)]⟩
    apply hzero _ hu z hz
    push_cast
    have hz' := hn z hz
    unfold v at he
    field_simp at he
    unfold G at he
    push_cast at he
    linear_combination he
  apply h.not_ge
  have hz : G 0 = B 0 := by simp [G, zero_pow hk]
  simpa only [v, norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hab), hz]
    using slit_bound hR hk hv hc

end Mettapedia.Analysis.PencilZeros
