/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedActionTaylor
import Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy

/-!
# Plaquette curvature under a tapered log field

Common scaling retains the first oriented plaquette sum. Changes of the
scaling weight across a cell cost its slope times the link amplitude. This
lets a regular box be completed across a collar with a curvature bound
independent of its diameter at the thermal scale.
-/

noncomputable section
set_option autoImplicit false

open Finset
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonThermalCompletion

open StrongCouplingCrossing SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedCurvature (product4)
open WilsonCycleResponse (expChart_neg expChart_chord_global)

private theorem imaginary_expChart_error (a : Vector) (ha : ‖a‖ ≤ 1) :
    ‖(quaternion (expChart a)).im - imaginary a‖ ≤ ‖a‖ ^ 2 := by
  rw [← imaginary_vectorL (quaternion (expChart a))]
  change ‖imaginary (vector (expChart a)) - imaginary a‖ ≤ _
  rw [vector_expChart, map_smul, show Real.sinc ‖a‖ • imaginary a - imaginary a =
    (Real.sinc ‖a‖ - 1) • imaginary a by rw [sub_smul, one_smul],
    norm_smul, norm_imaginary, Real.norm_eq_abs]
  by_cases h : ‖a‖ = 0
  · simp [h]
  have hs : (Real.sinc ‖a‖ - 1) * ‖a‖ = Real.sin ‖a‖ - ‖a‖ := by
    rw [Real.sinc_of_ne_zero h, sub_mul, div_mul_cancel₀ _ h, one_mul]
  calc
    _ = |(Real.sinc ‖a‖ - 1) * ‖a‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg a)]
    _ ≤ ‖a‖ ^ 3 / 6 := by
      rw [hs, abs_sub_comm]
      simpa [abs_of_nonneg (norm_nonneg a)] using Real.abs_sub_sin_le ‖a‖
    _ ≤ ‖a‖ ^ 2 := by nlinarith only [sq_nonneg ‖a‖, mul_le_mul_of_nonneg_right ha (sq_nonneg ‖a‖)]

private theorem product_remainder (a : Fin 4 → Vector) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖product4 (fun i => quaternion (expChart (a i))) - 1 - ∑ i, imaginary (a i)‖ ≤
      3 * ∑ i, ‖a i‖ ^ 2 := by
  let q := fun i => quaternion (expChart (a i))
  have he : product4 q - 1 - ∑ i, imaginary (a i) =
      (product4 q - 1 - ∑ i, (q i).im) + ∑ i, ((q i).im - imaginary (a i)) := by
    rw [sum_sub_distrib]
    abel
  have hq (i : Fin 4) : ‖q i - 1‖ ≤ ‖a i‖ := by
    simpa only [q, expChart_zero, quaternion_one, sub_zero] using expChart_chord_global (a i) 0
  have hsq : (∑ i, ‖q i - 1‖ ^ 2) ≤ ∑ i, ‖a i‖ ^ 2 :=
    sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hq i) 2)
  rw [show (fun i => quaternion (expChart (a i))) = q from rfl, he]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (WilsonActionTaylor.product4_im_remainder (fun i => expChart (a i))).trans
    (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have h₂ := (norm_sum_le _ _).trans
    (sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 4))) => imaginary_expChart_error (a i) (ha i)))
  change ‖product4 q - 1 - ∑ i, (q i).im‖ ≤ _ at h₁
  change ‖∑ i, ((q i).im - imaginary (a i))‖ ≤ _ at h₂
  linarith only [h₁, h₂]

private def oriented (a : Fin 4 → Vector) : Fin 4 → Vector := ![a 0, a 1, -a 2, -a 3]

private lemma norm_oriented (a : Fin 4 → Vector) (i : Fin 4) : ‖oriented a i‖ = ‖a i‖ := by
  fin_cases i <;> simp [oriented]

private lemma oriented_smul (t : ℝ) (a : Fin 4 → Vector) (i : Fin 4) :
    oriented (fun j => t • a j) i = t • oriented a i := by
  fin_cases i <;> simp [oriented]

private lemma quaternion_holonomy (a : Fin 4 → Vector) :
    quaternion (holonomy (fun i => expChart (a i))) =
      product4 (fun i => quaternion (expChart (oriented a i))) := by
  simp [holonomy, product4, oriented, quaternion_mul, expChart_neg]

/-- Common scaling of the oriented first response and an explicit debit
for the variation of the scaling weights on the four links. -/
theorem tapered_holonomy_chord_le (a : Fin 4 → Vector) (w : Fin 4 → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖quaternion (holonomy (fun i => expChart (w i • a i))) - 1‖ ≤
      t * ‖quaternion (holonomy (fun i => expChart (a i))) - 1‖ +
        6 * (∑ i, ‖a i‖ ^ 2) + ∑ i, |w i - t| * ‖a i‖ := by
  let F := ∑ i, imaginary (oriented a i)
  let H := quaternion (holonomy (fun i => expChart (a i))) - 1
  let Ht := quaternion (holonomy (fun i => expChart (t • a i))) - 1
  have hh : ‖H - F‖ ≤ 3 * ∑ i, ‖a i‖ ^ 2 := by
    simpa only [H, F, quaternion_holonomy, norm_oriented] using
      product_remainder (oriented a) (fun i => (norm_oriented _ _).trans_le (ha i))
  have hta (i : Fin 4) : ‖t • a i‖ ≤ ‖a i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have ht' : ‖Ht - t • F‖ ≤ 3 * ∑ i, ‖a i‖ ^ 2 := by
    have h := product_remainder (oriented (fun i => t • a i))
      (fun i => (norm_oriented _ _).trans_le ((hta i).trans (ha i)))
    rw [show (∑ i, imaginary (oriented (fun j => t • a j) i)) = t • F from by
      simp only [F, oriented_smul, map_smul, smul_sum]] at h
    apply (show ‖Ht - t • F‖ ≤ 3 * ∑ i, ‖t • a i‖ ^ 2 from by
      simpa only [Ht, quaternion_holonomy, norm_oriented] using h).trans
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hta i) 2))
      (by norm_num)
  have hF : ‖F‖ ≤ ‖H‖ + ‖H - F‖ := by
    have h := norm_add_le H (F - H)
    rw [show H + (F - H) = F by abel, norm_sub_rev F H] at h
    exact h
  have hHt : ‖Ht‖ ≤ t * ‖F‖ + ‖Ht - t • F‖ := by
    have h := norm_add_le (t • F) (Ht - t • F)
    rw [show t • F + (Ht - t • F) = Ht by abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at h
    exact h
  have hS : 0 ≤ ∑ i, ‖a i‖ ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  have hbound : ‖Ht‖ ≤ t * ‖H‖ + 6 * ∑ i, ‖a i‖ ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left (hF.trans (add_le_add_right hh ‖H‖)) ht.1
    have h₂ := mul_le_of_le_one_left (mul_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hS) ht.2
    linarith only [hHt, ht', h₁, h₂]
  have hdiff := SU2WilsonAveragedFiniteEnergy.norm_holonomy_difference_le
    (fun i => expChart (w i • a i)) (fun i => expChart (t • a i))
  have hletters : (∑ i, ‖quaternion (expChart (w i • a i)) - quaternion (expChart (t • a i))‖) ≤
      ∑ i, |w i - t| * ‖a i‖ := by
    apply sum_le_sum
    intro i _
    exact (expChart_chord_global _ _).trans_eq (by rw [← sub_smul, norm_smul, Real.norm_eq_abs])
  let X := quaternion (holonomy (fun i => expChart (w i • a i)))
  let Y := quaternion (holonomy (fun i => expChart (t • a i)))
  have htri := norm_add_le (X - Y) (Y - 1)
  rw [sub_add_sub_cancel] at htri
  have hd := hdiff.trans hletters
  change ‖X - Y‖ ≤ _ at hd
  change ‖X - 1‖ ≤ ‖X - Y‖ + ‖Ht‖ at htri
  change ‖X - 1‖ ≤ t * ‖H‖ + _ + _
  linarith only [htri, hd, hbound]

/-- The site taper gives one coefficient per positive link. -/
def taperedField {n : ℕ} (w : Site 4 n → ℝ) (a : Link 4 n → Vector) : Link 4 n → SU2 :=
  fun l => expChart (w l.1 • a l)

/-- On the actual torus there are two non-base link slots in the plaquette.
Their slope charge is 2 * K * M. -/
theorem tapered_plaquette_chord_le {n : ℕ} (p : Plaquette 4 n)
    (w : Site 4 n → ℝ) (a : Link 4 n → Vector) {M K : ℝ}
    (hw : w p.1 ∈ Set.Icc (0 : ℝ) 1) (hM : M ≤ 1)
    (ha : ∀ i, ‖a (linkAt p i)‖ ≤ M)
    (hK : 0 ≤ K) (hslope : ∀ μ, |w (p.1 + step μ) - w p.1| ≤ K) :
    ‖quaternion (holonomy (fun i => taperedField w a (linkAt p i))) - 1‖ ≤
      w p.1 * ‖quaternion (holonomy (fun i => expChart (a (linkAt p i)))) - 1‖ +
        24 * M ^ 2 + 2 * K * M := by
  have h := tapered_holonomy_chord_le (fun i => a (linkAt p i))
    (fun i => w (linkAt p i).1) hw (fun i => (ha i).trans hM)
  have hsq : (∑ i : Fin 4, ‖a (linkAt p i)‖ ^ 2) ≤ 4 * M ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin 4, M ^ 2 :=
        sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (ha i) 2)
      _ = _ := by simp
  have hstep (μ ν : Fin 4) (hy : ‖a (p.1 + step μ, ν)‖ ≤ M) :
      |w (p.1 + step μ) - w p.1| * ‖a (p.1 + step μ, ν)‖ ≤ K * M :=
    mul_le_mul (hslope μ) hy (norm_nonneg _) hK
  have hs : (∑ i : Fin 4, |w (linkAt p i).1 - w p.1| * ‖a (linkAt p i)‖) ≤ 2 * K * M := by
    simp [Fin.sum_univ_four, linkAt]
    have h₁ := hstep p.2.1.1 p.2.1.2 (ha 1)
    have h₂ := hstep p.2.1.2 p.2.1.1 (ha 2)
    linarith only [h₁, h₂]
  change ‖quaternion (holonomy (fun i => taperedField w a (linkAt p i))) - 1‖ ≤ _ at h
  linarith only [h, hsq, hs]

/-- A collar of width `B` pays a possible log amplitude of order `B * θ`.
Only plaquettes that read a nonzero taper coefficient need regular input. -/
theorem tapered_field_thermal_bound {n : ℕ} (w : Site 4 n → ℝ)
    (a : Link 4 n → Vector) {B C θ : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (hslope : ∀ x μ, |w (x + step μ) - w x| ≤ 1 / B)
    (hsmall : C * B * θ ≤ 1) (hquadratic : 24 * (C * B * θ) ^ 2 ≤ θ)
    (hactive : ∀ p : Plaquette 4 n, (∃ i : Fin 4, w (linkAt p i).1 ≠ 0) →
      (∀ i, ‖a (linkAt p i)‖ ≤ C * B * θ) ∧
        ‖quaternion (holonomy (fun i => expChart (a (linkAt p i)))) - 1‖ ≤ θ)
    (p : Plaquette 4 n) :
    ‖quaternion (holonomy (fun i => taperedField w a (linkAt p i))) - 1‖ ≤
      (2 + 2 * C) * θ := by
  by_cases h : ∃ i : Fin 4, w (linkAt p i).1 ≠ 0
  · obtain ⟨ha, hc⟩ := hactive p h
    have hh := tapered_plaquette_chord_le p w a (hw _) hsmall ha
      (div_nonneg (by norm_num) hB.le) (hslope p.1)
    have hchord := mul_le_mul (hw p.1).2 hc (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))
    have hlinear : 2 * (1 / B) * (C * B * θ) = 2 * C * θ := by field_simp
    rw [hlinear] at hh
    linarith only [hh, hchord, hquadratic]
  · push Not at h
    simp [taperedField, h, expChart_zero, holonomy]
    positivity

end Mettapedia.QuantumTheory.YangMills.WilsonThermalCompletion
