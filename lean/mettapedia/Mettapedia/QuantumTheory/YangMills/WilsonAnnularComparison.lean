/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse
import Mettapedia.ProbabilityTheory.GaussianQuadraticSources

/-!
# Relative comparison of marked partition functions across an annulus

A uniform logarithmic rectangle bound on an annular partition gives
a multiplicative comparison of its marked inner masses after integrating
the exterior. The exterior normalizer is common to the two marks. The
marks can be nonnegative cutoffs of arbitrarily small positive mass.
Pointwise comparisons of trial-relative weights also control the change
of a marked density after division by the two reference partitions.
Keeping the rectangle multiplicative also bounds the change of an
inner failure probability relative to its original mass.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonAnnularComparison

open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

private theorem abs_log_integral_sub_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {F G : X → ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    (hGpos : 0 < ∫ x, G x ∂μ) {ε : ℝ}
    (hle : ∀ x, Real.exp (-ε) * G x ≤ F x)
    (hge : ∀ x, F x ≤ Real.exp ε * G x) :
    0 < (∫ x, F x ∂μ) ∧
      |Real.log (∫ x, F x ∂μ) - Real.log (∫ x, G x ∂μ)| ≤ ε := by
  have hlo := integral_mono (hG.const_mul (Real.exp (-ε))) hF hle
  have hhi := integral_mono hF (hG.const_mul (Real.exp ε)) hge
  rw [integral_const_mul] at hlo hhi
  have hp := mul_pos (Real.exp_pos (-ε)) hGpos
  have hFpos := hp.trans_le hlo
  have hl := Real.log_le_log hp hlo
  have hh := Real.log_le_log hFpos hhi
  rw [Real.log_mul (Real.exp_ne_zero _) hGpos.ne', Real.log_exp] at hl hh
  exact ⟨hFpos, abs_le.mpr ⟨by linarith only [hl], by linarith only [hh]⟩⟩

/-- Compare two marked densities under their literal positive reference
partitions. The mark keeps its full smallness in the difference bound. -/
theorem integral_abs_marked_normalizations_sub_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A₀ A₁ B₀ B₁ χ : X → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hχ : ∀ x, 0 ≤ χ x) (hA₀ : ∀ x, 0 ≤ A₀ x)
    (hB₀ : Integrable B₀ μ) (hB₁ : Integrable B₁ μ) (hZ₀ : 0 < ∫ x, B₀ x ∂μ)
    (hmark₀ : Integrable (fun x => χ x * A₀ x) μ)
    (hmark₁ : Integrable (fun x => χ x * A₁ x) μ)
    (hA : ∀ x, A₁ x ≤ Real.exp a * A₀ x ∧ A₀ x ≤ Real.exp a * A₁ x)
    (hB : ∀ x, B₁ x ≤ Real.exp b * B₀ x ∧ B₀ x ≤ Real.exp b * B₁ x) :
    (∫ x, |χ x * A₁ x / (∫ y, B₁ y ∂μ) - χ x * A₀ x / (∫ y, B₀ y ∂μ)| ∂μ) ≤
      (Real.exp (a + b) - 1) * (∫ x, χ x * A₀ x / (∫ y, B₀ y ∂μ) ∂μ) := by
  let Z₀ := ∫ x, B₀ x ∂μ
  let Z₁ := ∫ x, B₁ x ∂μ
  have h01 : Z₀ ≤ Real.exp b * Z₁ := by
    rw [← integral_const_mul]
    exact integral_mono hB₀ (hB₁.const_mul _) fun x => (hB x).2
  have h10 : Z₁ ≤ Real.exp b * Z₀ := by
    rw [← integral_const_mul]
    exact integral_mono hB₁ (hB₀.const_mul _) fun x => (hB x).1
  have hZ₁ : 0 < Z₁ := pos_of_mul_pos_right (hZ₀.trans_le h01) (Real.exp_nonneg b)
  have hA₁ (x : X) : 0 ≤ A₁ x :=
    nonneg_of_mul_nonneg_right ((hA₀ x).trans (hA x).2) (Real.exp_pos a)
  let f₀ (x : X) := χ x * A₀ x / Z₀
  let f₁ (x : X) := χ x * A₁ x / Z₁
  have htransfer {p q u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q)
      (hpq : p ≤ Real.exp a * q) (hvu : v ≤ Real.exp b * u) :
      p / u ≤ Real.exp (a + b) * (q / v) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hu hv, Real.exp_add]
    calc
      _ ≤ (Real.exp a * q) * v := mul_le_mul_of_nonneg_right hpq hv.le
      _ ≤ (Real.exp a * q) * (Real.exp b * u) :=
        mul_le_mul_of_nonneg_left hvu (mul_nonneg (Real.exp_nonneg a) hq)
      _ = _ := by ring
  have hpoint (x : X) : |f₁ x - f₀ x| ≤ (Real.exp (a + b) - 1) * f₀ x := by
    have h₁ : f₁ x ≤ Real.exp (a + b) * f₀ x := by
      apply htransfer hZ₁ hZ₀ (mul_nonneg (hχ x) (hA₀ x)) _ h01
      calc
        _ ≤ χ x * (Real.exp a * A₀ x) := mul_le_mul_of_nonneg_left (hA x).1 (hχ x)
        _ = _ := by ring
    have h₀ : f₀ x ≤ Real.exp (a + b) * f₁ x := by
      apply htransfer hZ₀ hZ₁ (mul_nonneg (hχ x) (hA₁ x)) _ h10
      calc
        _ ≤ χ x * (Real.exp a * A₁ x) := mul_le_mul_of_nonneg_left (hA x).2 (hχ x)
        _ = _ := by ring
    rcases le_total (f₀ x) (f₁ x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), sub_mul, one_mul]
      linarith only [h₁]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      calc
        _ ≤ (Real.exp (a + b) - 1) * f₁ x := by
          rw [sub_mul, one_mul]
          linarith only [h₀]
        _ ≤ _ := mul_le_mul_of_nonneg_left h
          (sub_nonneg.mpr (Real.one_le_exp (add_nonneg ha hb)))
  rw [← integral_const_mul]
  exact integral_mono (((hmark₁.div_const _).sub (hmark₀.div_const _)).abs)
    ((hmark₀.div_const _).const_mul _) hpoint

section Annulus

variable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The annular kernel and the outer weight are integrated with the same
product measure for every inner mark. -/
def markedMass (K : C(X × Y, ℝ)) (F : C(X, ℝ)) (B : C(Y, ℝ)) : ℝ :=
  ∫ p, F p.1 * K p * B p.2 ∂(μ.prod ν)

private theorem markedMass_log_comparison
    (K : C(X × Y, ℝ)) (hK : ∀ p, 0 < K p) (x₀ : X) (y₀ : Y)
    (F : C(X, ℝ)) (B : C(Y, ℝ)) (hF : ∀ x, 0 ≤ F x) (hB : ∀ y, 0 ≤ B y)
    (hI : 0 < ∫ x, F x * K (x, y₀) ∂μ)
    (hO : 0 < ∫ y, (K (x₀, y) / K (x₀, y₀)) * B y ∂ν) {ε : ℝ}
    (hrect : ∀ x y, |Real.log (K (x, y)) - Real.log (K (x, y₀)) -
        Real.log (K (x₀, y)) + Real.log (K (x₀, y₀))| ≤ ε) :
    0 < markedMass μ ν K F B ∧
      |Real.log (markedMass μ ν K F B) -
        Real.log (∫ x, F x * K (x, y₀) ∂μ) -
        Real.log (∫ y, (K (x₀, y) / K (x₀, y₀)) * B y ∂ν)| ≤ ε := by
  let g (p : X × Y) := (F p.1 * K (p.1, y₀)) *
    ((K (x₀, p.2) / K (x₀, y₀)) * B p.2)
  have hG : (∫ p, g p ∂μ.prod ν) =
      (∫ x, F x * K (x, y₀) ∂μ) *
      (∫ y, (K (x₀, y) / K (x₀, y₀)) * B y ∂ν) :=
    integral_prod_mul (μ := μ) (ν := ν) (fun x => F x * K (x, y₀))
      (fun y => (K (x₀, y) / K (x₀, y₀)) * B y)
  have hweights (p : X × Y) :
      Real.exp (-ε) * g p ≤ F p.1 * K p * B p.2 ∧
        F p.1 * K p * B p.2 ≤ Real.exp ε * g p := by
    obtain ⟨x, y⟩ := p
    have he : Real.log (K (x, y) / (K (x, y₀) * (K (x₀, y) / K (x₀, y₀)))) =
        Real.log (K (x, y)) - Real.log (K (x, y₀)) -
        Real.log (K (x₀, y)) + Real.log (K (x₀, y₀)) := by
      rw [Real.log_div (hK _).ne' (mul_pos (hK _) (div_pos (hK _) (hK _))).ne',
        Real.log_mul (hK _).ne' (div_pos (hK _) (hK _)).ne',
        Real.log_div (hK _).ne' (hK _).ne']
      ring
    have h := abs_le.mp ((he ▸ hrect x y) :
      |Real.log (K (x, y) / (K (x, y₀) * (K (x₀, y) / K (x₀, y₀))))| ≤ ε)
    have hl := Real.exp_le_exp.mpr h.1
    have hr := Real.exp_le_exp.mpr h.2
    have ha := mul_pos (hK (x, y₀)) (div_pos (hK (x₀, y)) (hK (x₀, y₀)))
    rw [Real.exp_log (div_pos (hK (x, y)) ha)] at hl hr
    have hl' := (le_div_iff₀ ha).mp hl
    have hr' := (div_le_iff₀ ha).mp hr
    dsimp only [g]
    constructor
    · calc
        _ = (F x * B y) * (Real.exp (-ε) * (K (x, y₀) * (K (x₀, y) / K (x₀, y₀)))) := by ring
        _ ≤ (F x * B y) * K (x, y) := mul_le_mul_of_nonneg_left hl' (mul_nonneg (hF _) (hB _))
        _ = _ := by ring
    · calc
        _ = (F x * B y) * K (x, y) := by ring
        _ ≤ (F x * B y) * (Real.exp ε * (K (x, y₀) * (K (x₀, y) / K (x₀, y₀)))) :=
          mul_le_mul_of_nonneg_left hr' (mul_nonneg (hF _) (hB _))
        _ = _ := by ring
  have hFc : Continuous (fun p : X × Y => F p.1 * K p * B p.2) := by fun_prop
  have hGc : Continuous g := by dsimp [g]; fun_prop
  have h := abs_log_integral_sub_le (μ.prod ν)
    (integrable_continuous_fun _ hFc) (integrable_continuous_fun _ hGc)
    (hG ▸ mul_pos hI hO) (fun p => (hweights p).1) (fun p => (hweights p).2)
  change 0 < markedMass μ ν K F B ∧
    |Real.log (markedMass μ ν K F B) - Real.log (∫ p, g p ∂μ.prod ν)| ≤ ε at h
  rw [hG, Real.log_mul hI.ne' hO.ne'] at h
  simpa only [sub_add_eq_sub_sub] using h

/-- Relative screening applies to two marked masses with no lower bound
on either mass beyond positivity. The common outer integral cancels in
the ratio, even when either mark is a rare cutoff. -/
theorem abs_log_marked_ratio_sub_le
    (K : C(X × Y, ℝ)) (hK : ∀ p, 0 < K p) (x₀ : X) (y₀ : Y)
    (F G : C(X, ℝ)) (B : C(Y, ℝ))
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) (hB : ∀ y, 0 ≤ B y)
    (hI : 0 < ∫ x, F x * K (x, y₀) ∂μ) (hJ : 0 < ∫ x, G x * K (x, y₀) ∂μ)
    (hO : 0 < ∫ y, (K (x₀, y) / K (x₀, y₀)) * B y ∂ν) {ε : ℝ}
    (hrect : ∀ x y, |Real.log (K (x, y)) - Real.log (K (x, y₀)) -
        Real.log (K (x₀, y)) + Real.log (K (x₀, y₀))| ≤ ε) :
    |Real.log (markedMass μ ν K F B / markedMass μ ν K G B) -
      Real.log ((∫ x, F x * K (x, y₀) ∂μ) / (∫ x, G x * K (x, y₀) ∂μ))| ≤ 2 * ε := by
  obtain ⟨hFpos, hFlog⟩ := markedMass_log_comparison μ ν K hK x₀ y₀ F B hF hB hI hO hrect
  obtain ⟨hGpos, hGlog⟩ := markedMass_log_comparison μ ν K hK x₀ y₀ G B hG hB hJ hO hrect
  rw [Real.log_div hFpos.ne' hGpos.ne', Real.log_div hI.ne' hJ.ne']
  obtain ⟨hFl, hFu⟩ := abs_le.mp hFlog
  obtain ⟨hGl, hGu⟩ := abs_le.mp hGlog
  exact abs_le.mpr ⟨by linarith only [hFl, hGu], by linarith only [hFu, hGl]⟩

open WilsonBlockElimination
  (marginal lift integral_marginal normalizedLaw integral_normalizedLaw expectation)

/-- Integrating a kernel rectangle keeps its multiplicative bound on
the four marked masses, including marks which vanish. -/
theorem markedMass_mul_cross_le (K : C(X × Y, ℝ)) (F G : C(X, ℝ)) (B C : C(Y, ℝ))
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (hB : ∀ y, 0 ≤ B y) (hC : ∀ y, 0 ≤ C y) {ε : ℝ}
    (hrect : ∀ x x' y y',
      K (x, y) * K (x', y') ≤ Real.exp ε * (K (x, y') * K (x', y))) :
    markedMass μ ν K F B * markedMass μ ν K G C ≤
      Real.exp ε * (markedMass μ ν K F C * markedMass μ ν K G B) := by
  let k (J : C(Y, ℝ)) (x : X) (y : Y) := K (x, y) * J y
  let v (J : C(Y, ℝ)) := marginal ν (K * ⟨J ∘ Prod.snd, J.continuous.comp continuous_snd⟩)
  have hv (J : C(Y, ℝ)) (x : X) : v J x = ∫ y, k J x y ∂ν := rfl
  have hi (J : C(Y, ℝ)) (x : X) : Integrable (k J x) ν :=
    integrable_continuous_fun _ (by dsimp only [k]; fun_prop)
  have hm (I : C(X, ℝ)) (J : C(Y, ℝ)) :
      (∫ x, I x * v J x ∂μ) = markedMass μ ν K I J := by
    let M : C(X × Y, ℝ) := lift I * K * ⟨J ∘ Prod.snd, J.continuous.comp continuous_snd⟩
    change _ = ∫ p, M p ∂(μ.prod ν)
    rw [← integral_marginal μ ν]
    congr 1
    funext x
    rw [hv, ← integral_const_mul]
    congr 1
    funext y
    change I x * (K (x, y) * J y) = (I x * K (x, y)) * J y
    exact (mul_assoc _ _ _).symm
  have hk (x x' : X) : v B x * v C x' ≤ Real.exp ε * (v C x * v B x') := by
    have hstep (y' : Y) :
        v B x * k C x' y' ≤ (Real.exp ε * v B x') * k C x y' := by
      calc
        _ = ∫ y, k B x y * k C x' y' ∂ν := by rw [integral_mul_const, ← hv]
        _ ≤ ∫ y, (Real.exp ε * k C x y') * k B x' y ∂ν := by
          apply integral_mono ((hi B x).mul_const _) ((hi B x').const_mul _)
          intro y
          calc
            k B x y * k C x' y' = (B y * C y') * (K (x, y) * K (x', y')) := by
              dsimp only [k]
              ring
            _ ≤ (B y * C y') * (Real.exp ε * (K (x, y') * K (x', y))) :=
              mul_le_mul_of_nonneg_left (hrect x x' y y') (mul_nonneg (hB _) (hC _))
            _ = _ := by
              dsimp only [k]
              ring
        _ = _ := by
          rw [integral_const_mul, ← hv]
          ring
    calc
      _ = ∫ y', v B x * k C x' y' ∂ν := by rw [integral_const_mul, ← hv]
      _ ≤ ∫ y', (Real.exp ε * v B x') * k C x y' ∂ν :=
        integral_mono ((hi C x').const_mul _) ((hi C x).const_mul _) hstep
      _ = _ := by
        rw [integral_const_mul, ← hv]
        ring
  have ht (x : X) :
      (F x * v B x) * markedMass μ ν K G C ≤
        (Real.exp ε * (F x * v C x)) * markedMass μ ν K G B := by
    rw [← hm G C, ← hm G B, ← integral_const_mul, ← integral_const_mul]
    apply integral_mono (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop))
    intro x'
    calc
      _ = (F x * G x') * (v B x * v C x') := by ring
      _ ≤ (F x * G x') * (Real.exp ε * (v C x * v B x')) :=
        mul_le_mul_of_nonneg_left (hk x x') (mul_nonneg (hF _) (hG _))
      _ = _ := by ring
  calc
    _ = ∫ x, (F x * v B x) * markedMass μ ν K G C ∂μ := by rw [integral_mul_const, hm]
    _ ≤ ∫ x, (Real.exp ε * (F x * v C x)) * markedMass μ ν K G B ∂μ :=
      integral_mono (integrable_continuous_fun _ (by fun_prop))
        (integrable_continuous_fun _ (by fun_prop)) ht
    _ = _ := by rw [integral_mul_const, integral_const_mul, hm, mul_assoc]

/-- Exterior screening preserves the small factor of an inner failure
probability when bounding its change under a different outer weight. -/
theorem abs_markedMass_ratio_sub_le (K : C(X × Y, ℝ)) (F bad : C(X, ℝ))
    (B₀ B₁ : C(Y, ℝ)) (hF : ∀ x, 0 ≤ F x)
    (hbad : ∀ x, 0 ≤ bad x) (hB₀ : ∀ y, 0 ≤ B₀ y) (hB₁ : ∀ y, 0 ≤ B₁ y)
    (hZ₀ : 0 < markedMass μ ν K F B₀) (hZ₁ : 0 < markedMass μ ν K F B₁)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hrect : ∀ x x' y y',
      K (x, y) * K (x', y') ≤ Real.exp ε * (K (x, y') * K (x', y))) :
    let q₀ := markedMass μ ν K (F * bad) B₀ / markedMass μ ν K F B₀
    let q₁ := markedMass μ ν K (F * bad) B₁ / markedMass μ ν K F B₁
    |q₁ - q₀| ≤ (Real.exp ε - 1) * q₀ := by
  intro q₀ q₁
  have hFb (x : X) : 0 ≤ (F * bad) x := mul_nonneg (hF x) (hbad x)
  have h₀ : q₀ ≤ Real.exp ε * q₁ := by
    dsimp only [q₀, q₁]
    rw [← mul_div_assoc, div_le_div_iff₀ hZ₀ hZ₁, mul_assoc]
    exact markedMass_mul_cross_le μ ν K (F * bad) F B₀ B₁ hFb hF hB₀ hB₁ hrect
  have h₁ : q₁ ≤ Real.exp ε * q₀ := by
    dsimp only [q₀, q₁]
    rw [← mul_div_assoc, div_le_div_iff₀ hZ₁ hZ₀, mul_assoc]
    exact markedMass_mul_cross_le μ ν K (F * bad) F B₁ B₀ hFb hF hB₁ hB₀ hrect
  rcases le_total q₀ q₁ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h₁]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    calc
      q₀ - q₁ ≤ (Real.exp ε - 1) * q₁ := by linarith only [h₀]
      _ ≤ (Real.exp ε - 1) * q₀ :=
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Real.one_le_exp hε))

/-- The change of one cap's log probability retains the product of its
failure probability and the annular screening factor. -/
theorem abs_log_capSurvival_sub_le (K : C(X × Y, ℝ)) (F bad : C(X, ℝ))
    (B₀ B₁ : C(Y, ℝ)) (hF : ∀ x, 0 ≤ F x)
    (hbad : ∀ x, 0 ≤ bad x) (hB₀ : ∀ y, 0 ≤ B₀ y) (hB₁ : ∀ y, 0 ≤ B₁ y)
    (hZ₀ : 0 < markedMass μ ν K F B₀) (hZ₁ : 0 < markedMass μ ν K F B₁)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r)
    (hrect : ∀ x x' y y',
      K (x, y) * K (x', y') ≤ Real.exp ε * (K (x, y') * K (x', y))) :
    let q₀ := markedMass μ ν K (F * bad) B₀ / markedMass μ ν K F B₀
    let q₁ := markedMass μ ν K (F * bad) B₁ / markedMass μ ν K F B₁
    r ≤ 1 - q₀ → r ≤ 1 - q₁ →
      |Real.log (1 - q₁) - Real.log (1 - q₀)| ≤ (Real.exp ε - 1) * q₀ / r := by
  intro q₀ q₁ h₀ h₁
  have h := WilsonBoundaryResponse.abs_log_sub_le hr h₁ h₀
  rw [show (1 - q₁) - (1 - q₀) = -(q₁ - q₀) by ring, abs_neg] at h
  exact h.trans (div_le_div_of_nonneg_right
    (abs_markedMass_ratio_sub_le μ ν K F bad B₀ B₁ hF hbad hB₀ hB₁ hZ₀ hZ₁ hε hrect) hr.le)

/-- Dividing by the exact uncut trial gives an expectation of the
conditional quotient under the exterior trial law. Any exterior cap
stays in the expectation, and the same reference partition is used
on each fiber. -/
theorem matched_ratio_eq_trialExterior (A : C(X × Y, ℝ)) (trial cap : C(X, ℝ))
    (htrial : ∀ x, 0 < trial x) {r : ℝ} (hr : 0 < r) :
    (∫ p, A p * cap p.1 ∂μ.prod ν) / ((∫ x, trial x ∂μ) * r) =
      ∫ x, cap x * (marginal ν A x / (trial x * r)) ∂normalizedLaw μ trial := by
  let F : C(X, ℝ) :=
    ⟨fun x => cap x * (marginal ν A x / (trial x * r)),
      cap.continuous.mul ((marginal ν A).continuous.div
        (trial.continuous.mul continuous_const) (fun x => (mul_pos (htrial x) hr).ne'))⟩
  change _ = ∫ x, F x ∂normalizedLaw μ trial
  rw [integral_normalizedLaw μ trial htrial F, expectation]
  have h : (fun x => trial x * F x) = fun x => marginal ν (A * lift cap) x / r := by
    funext x
    have hc : marginal ν (A * lift cap) x = marginal ν A x * cap x := by
      change (∫ y, A (x, y) * cap x ∂ν) = (∫ y, A (x, y) ∂ν) * cap x
      exact integral_mul_const _ _
    rw [hc]
    change trial x * (cap x * (marginal ν A x / (trial x * r))) = _
    field_simp [(htrial x).ne', hr.ne']
  rw [h, integral_div, integral_marginal μ ν]
  change _ = ((∫ p, A p * cap p.1 ∂μ.prod ν) / r) / ∫ x, trial x ∂μ
  rw [div_div, mul_comm r]

end Annulus

/-- Restoring the common cap in two marked positive partitions costs
only its relative missing mass under each marked law. -/
theorem abs_log_ratio_restore_cap {A B Ac Bc ε : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (hAc : (1 - ε) * A ≤ Ac) (hAc' : Ac ≤ A)
    (hBc : (1 - ε) * B ≤ Bc) (hBc' : Bc ≤ B) :
    |Real.log (A / B) - Real.log (Ac / Bc)| ≤ 2 * ε := by
  have h₀ : 0 < 1 - ε := by linarith
  have hAp := (mul_pos h₀ hA).trans_le hAc
  have hBp := (mul_pos h₀ hB).trans_le hBc
  have hlog (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
      (hxy : (1 - ε) * x ≤ y) (hyx : y ≤ x) :
      0 ≤ Real.log x - Real.log y ∧ Real.log x - Real.log y ≤ 2 * ε := by
    have hu : x / y ≤ 1 / (1 - ε) := by
      apply (div_le_div_iff₀ hy h₀).mpr
      linarith only [hxy]
    have hv := Real.log_le_log (div_pos hx hy) hu
    have hw := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 1) h₀)
    have hfinal : 1 / (1 - ε) - 1 ≤ 2 * ε := by
      rw [sub_le_iff_le_add]
      apply (div_le_iff₀ h₀).mpr
      nlinarith only [mul_nonneg hε (show 0 ≤ 1 - 2 * ε by linarith)]
    exact ⟨sub_nonneg.mpr (Real.log_le_log hy hyx),
      by rw [← Real.log_div hx.ne' hy.ne']; exact hv.trans (hw.trans hfinal)⟩
  obtain ⟨hAl, hAu⟩ := hlog A Ac hA hAp hAc hAc'
  obtain ⟨hBl, hBu⟩ := hlog B Bc hB hBp hBc hBc'
  rw [Real.log_div hA.ne' hB.ne', Real.log_div hAp.ne' hBp.ne']
  exact abs_le.mpr ⟨by linarith only [hAl, hBu], by linarith only [hAu, hBl]⟩

section GaussianCutoffs

open Matrix Finset
open scoped Matrix ComplexOrder
open Mettapedia.ProbabilityTheory.GaussianMatrixIntegral
  Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
  Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
  Mettapedia.ProbabilityTheory.GaussianQuadraticSources

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
  (hH : H.PosDef) (hHr : ∀ i j, (H i j).im = 0) (hCr : ∀ i j, (C i j).im = 0)
  (hC : ∀ z, (∑ i, ‖(C *ᵥ z) i‖ ^ 2) ≤ quadratic H z)

include hH hHr hCr hC

/-- Subtracting the prescribed mean charge leaves a source bound sized
by its number of rows. The rows can overlap or be linearly dependent. -/
theorem compensated_real_source_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (m : ι → ℝ) :
    (∫ z : ι → ℝ, Real.exp (t * sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw H) *
        Real.exp (-(t / (1 - t) * sourceEnergy C (realEmbed m) 0)) ≤
      Real.exp (-(Fintype.card κ : ℝ) / 2 * Real.log (1 - t)) := by
  let M := sourceEnergy C (realEmbed m) 0
  let B := -(Fintype.card κ : ℝ) / 2 * Real.log (1 - t)
  let moment (z : ι → ℝ) := Real.exp (t * sourceEnergy C (realEmbed m) (realEmbed z))
  have hT := tiltedPrecision_posDef H C hH hC ht ht1
  have hp : 0 < ∫ z, moment z ∂realLaw H :=
    sourceEnergy_real_moment_pos H C hH hHr hCr t m hT
  have hshift : minimumShift H C t (realEmbed m) ≤ t / (1 - t) * M := by
    simpa only [M, sourceEnergy, zero_add, mul_div_assoc] using
      (minimumShift_bounds H C hH hC ht ht1 (realEmbed m)).2
  have hent := (sourceEnergy_real_entropy H C hH hHr hCr hC ht ht1 m).2
  change Real.log (∫ z, moment z ∂realLaw H) - minimumShift H C t (realEmbed m) ≤ B at hent
  have hmoment : (∫ z, moment z ∂realLaw H) ≤ Real.exp (t / (1 - t) * M + B) := by
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr (by linarith only [hshift, hent])
  calc
    _ ≤ Real.exp (t / (1 - t) * M + B) * Real.exp (-(t / (1 - t) * M)) :=
      mul_le_mul_of_nonneg_right hmoment (Real.exp_pos _).le
    _ = Real.exp B := by rw [← Real.exp_add]; congr 1; ring

/-- The prescribed mean charge is bounded by the actual normalized source
moment of the same Gaussian fiber. -/
theorem real_center_charge_le_source {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (m : ι → ℝ) :
    Real.exp (t * sourceEnergy C (realEmbed m) 0) ≤
      ∫ z, Real.exp (t * sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw H := by
  have hT := tiltedPrecision_posDef H C hH hC ht ht1
  have hp := sourceEnergy_real_moment_pos H C hH hHr hCr t m hT
  have hshift : t * sourceEnergy C (realEmbed m) 0 ≤ minimumShift H C t (realEmbed m) := by
    simpa only [sourceEnergy, zero_add, mul_div_assoc] using
      (minimumShift_bounds H C hH hC ht ht1 (realEmbed m)).1
  have hent := (sourceEnergy_real_entropy H C hH hHr hCr hC ht ht1 m).1
  rw [← Real.exp_log hp]
  exact Real.exp_le_exp.mpr (by linarith only [hshift, hent])

end GaussianCutoffs

end Mettapedia.QuantumTheory.YangMills.WilsonAnnularComparison
