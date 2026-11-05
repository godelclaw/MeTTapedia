import Mettapedia.ProbabilityTheory.LocalConvexity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Localization for exponentially summable Hessians

A spatially weighted row and column bound controls the error made by
localizing a coercive bilinear form. The localization rate can be smaller
than the summability rate. No finite interaction range is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Finset Set
open scoped Classical

namespace Mettapedia.ProbabilityTheory.ExponentialHessianLocalization

open LocalConvexity

lemma abs_exp_sub_one_le_exp_abs (x : ℝ) :
    |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hx', abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx'))]
    linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

/-- An exponential tail absorbs the relative oscillation at any slower
localization rate, with a factor proportional to the ratio of rates. -/
lemma exp_oscillation {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η) (hρη : ρ ≤ η)
    {X : Type*} [PseudoMetricSpace X] (o i k : X) :
    |Real.exp (-ρ * dist o i) - Real.exp (-ρ * dist o k)| ≤
      (ρ / η) * Real.exp (η * dist i k) * Real.exp (-ρ * dist o k) := by
  have ht : 0 ≤ ρ / η := div_nonneg hρ hη.le
  have ht1 : ρ / η ≤ 1 := (div_le_one hη).mpr hρη
  have hd : |dist o i - dist o k| ≤ dist i k := by
    simpa only [dist_comm] using abs_dist_sub_le i k o
  have hx : |(-ρ * dist o i) - (-ρ * dist o k)| ≤ ρ * dist i k := by
    rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_left hd hρ
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (η * dist i k)) (sub_nonneg.mpr ht1) ht
    (show (1 - ρ / η) + ρ / η = 1 by ring)
  have he : (1 - ρ / η) * 0 + (ρ / η) * (η * dist i k) = ρ * dist i k := by
    field_simp
    ring
  simp only [smul_eq_mul, he, Real.exp_zero, mul_one] at hc
  have hh : |Real.exp ((-ρ * dist o i) - (-ρ * dist o k)) - 1| ≤
      (ρ / η) * Real.exp (η * dist i k) := by
    calc
      _ ≤ Real.exp |(-ρ * dist o i) - (-ρ * dist o k)| - 1 :=
        abs_exp_sub_one_le_exp_abs _
      _ ≤ Real.exp (ρ * dist i k) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hx) _
      _ ≤ _ := by linarith
  have hid : Real.exp (-ρ * dist o i) - Real.exp (-ρ * dist o k) =
      (Real.exp ((-ρ * dist o i) - (-ρ * dist o k)) - 1) *
        Real.exp (-ρ * dist o k) := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    congr 2
    ring
  rw [hid, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] in
/-- A unit-block estimate extends by bilinearity to arbitrary blocks. -/
lemma bilinear_single_bound_of_unit
    (B : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ) (i k : ι) {C : ℝ}
    (hunit : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |B (Pi.single i u) (Pi.single k v : ι → E)| ≤ C) (u v : E) :
    |B (Pi.single i u) (Pi.single k v : ι → E)| ≤ C * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · subst u; simp
  by_cases hv : v = 0
  · subst v; simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h := hunit (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
    (by simp [norm_smul, hnu.ne'])
    (by simp [norm_smul, hnv.ne'])
  simp only [Pi.single_smul, map_smul, _root_.smul_apply, smul_eq_mul,
    abs_mul, abs_inv, abs_of_pos hnu, abs_of_pos hnv] at h
  have hh := mul_le_mul_of_nonneg_left h (mul_pos hnu hnv).le
  field_simp at hh
  nlinarith only [hh]

/-- The oscillation is charged to a summable majorant `b`, which may
include a spatial exponential absent from the entry majorant `a`. -/
theorem bilinear_localization_error
    (B : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ)
    (a b : ι → ι → ℝ) (s : ι → ℝ) (A : ι → E) {K ε : ℝ}
    (hb : ∀ i k, 0 ≤ b i k)
    (hs : ∀ i, 0 ≤ s i) (hε : 0 ≤ ε)
    (hrow : ∀ i, ∑ k, b i k ≤ K) (hcol : ∀ k, ∑ i, b i k ≤ K)
    (hentry : ∀ i k, |B (Pi.single i (A i)) (Pi.single k (A k))| ≤
      a i k * ‖A i‖ * ‖A k‖)
    (hosc : ∀ i k, a i k * |s i - s k| ≤ ε * b i k * s k) :
    |B (scale (fun i => (s i) ^ 2) A) A - B (scale s A) (scale s A)| ≤
      ε * K * mass (scale s A) := by
  have he : B (scale (fun i => (s i) ^ 2) A) A - B (scale s A) (scale s A) =
      ∑ i, ∑ k, (s i * (s i - s k)) *
        B (Pi.single i (A i)) (Pi.single k (A k)) := by
    have hA : A = scale (fun _ => (1 : ℝ)) A := by ext i; simp [scale]
    conv_lhs => lhs; rhs; rw [hA]
    rw [bilinear_scale, bilinear_scale, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [he]
  calc
    _ ≤ ∑ i, ∑ k, |s i * (s i - s k) *
        B (Pi.single i (A i)) (Pi.single k (A k))| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i, ∑ k, ε * (b i k * |s i * ‖A i‖| * |s k * ‖A k‖|) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro k _
      rw [abs_mul, abs_mul, abs_of_nonneg (hs i)]
      calc
        _ ≤ s i * |s i - s k| * (a i k * ‖A i‖ * ‖A k‖) :=
          mul_le_mul_of_nonneg_left (hentry i k) (mul_nonneg (hs i) (abs_nonneg _))
        _ = (a i k * |s i - s k|) * (s i * ‖A i‖ * ‖A k‖) := by ring
        _ ≤ (ε * b i k * s k) * (s i * ‖A i‖ * ‖A k‖) :=
          mul_le_mul_of_nonneg_right (hosc i k)
            (mul_nonneg (mul_nonneg (hs i) (norm_nonneg _)) (norm_nonneg _))
        _ = _ := by
          rw [abs_of_nonneg (mul_nonneg (hs i) (norm_nonneg _)),
            abs_of_nonneg (mul_nonneg (hs k) (norm_nonneg _))]
          ring
    _ = ε * ∑ i, ∑ k, b i k * |s i * ‖A i‖| * |s k * ‖A k‖| := by
      simp_rw [← mul_sum]
    _ ≤ ε * (K * ∑ i, (s i * ‖A i‖) ^ 2) :=
      mul_le_mul_of_nonneg_left (row_column_bound b (fun i => s i * ‖A i‖) hb hrow hcol) hε
    _ = _ := by
      simp only [mass, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs _)]
      ring

/-- Exponential row summability gives localized coercivity at every
slower rate. The cost is linear in the ratio of the two rates. -/
theorem weighted_coercivity [PseudoMetricSpace ι]
    (B : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ)
    (a : ι → ι → ℝ) (o : ι) (A : ι → E) {γ K ρ η : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hρη : ρ ≤ η)
    (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i, ∑ k, a i k * Real.exp (η * dist i k) ≤ K)
    (hcol : ∀ k, ∑ i, a i k * Real.exp (η * dist i k) ≤ K)
    (hentry : ∀ i k, |B (Pi.single i (A i)) (Pi.single k (A k))| ≤
      a i k * ‖A i‖ * ‖A k‖)
    (hgap : γ * mass (scale (localWeight ρ o) A) ≤
      B (scale (localWeight ρ o) A) (scale (localWeight ρ o) A)) :
    (γ - (ρ / η) * K) * mass (scale (localWeight ρ o) A) ≤
      B (scale (fun i => (localWeight ρ o i) ^ 2) A) A := by
  have he := bilinear_localization_error B a
    (fun i k => a i k * Real.exp (η * dist i k)) (localWeight ρ o) A
    (fun i k => mul_nonneg (ha i k) (Real.exp_pos _).le)
    (fun i => (localWeight_pos ρ o i).le) (div_nonneg hρ hη.le) hrow hcol hentry
    (fun i k => by
      have hh := mul_le_mul_of_nonneg_left (exp_oscillation hρ hη hρη o i k) (ha i k)
      simpa only [localWeight, mul_assoc, mul_left_comm, mul_comm] using hh)
  have hh := (abs_le.mp he).1
  nlinarith only [hh, hgap]

end Mettapedia.ProbabilityTheory.ExponentialHessianLocalization
