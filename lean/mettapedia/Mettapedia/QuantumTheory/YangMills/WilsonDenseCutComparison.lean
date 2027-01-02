/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Combinatorics.PolymerGas.Lattice
import Mettapedia.QuantumTheory.YangMills.WilsonCumulantVariance
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Response bounds for smooth comparison across Wilson cuts

A two-support covariance bound in L⁴ controls the third cumulant in
L⁸ at the three-support tree rate. Additive cutoff interpolation keeps
the eighth power of its score integrable in the interpolation parameter
after taking the eighth root.

For a fixed measurable cap the derivative of the uncut log partition
minus the capped log partition is a covariance with cap failure. The
denominator is the cap probability under the tilted law. The reference
measure may already impose other caps. The signed second difference
keeps the third failure moment, the mixed contact and the product of
the two score-mean changes.

A sequence of cap insertions on four integration domains changes their
mixed log partition by the sum of the mixed log cap probabilities. A
uniform lower bound for these probabilities lets either domain direction
pay each summand. A common cap comparison also transfers an uncut marked
mass to a separate literal reference partition.

On binary boundary fields the full parity coefficient gives a lower
bound on the mass of terms declaring all the coordinates. This tests
whether a scalar partition comparison can be upgraded to a supported
expansion.
For two exterior edits the mixed difference keeps only the terms that
read both edits. The estimate applies in the integrated variation norm.
-/

noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open scoped ENNReal NNReal

namespace Mettapedia.QuantumTheory.YangMills.WilsonDenseCutComparison

open Mettapedia.Combinatorics.PolymerGas (polymerDist)
open WilsonLocalResponse (DependsOn)
open WilsonBlockElimination
open WilsonCumulantVariance (thirdCumulant_eq_centeredProducts)

theorem softened_score_eighth_le_mark {g t m : ℝ} (hg : g ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Ico 0 1) (hm : 0 ≤ m) (hmark : g < 1 → 1 ≤ m) :
    let w := 1 - t + t * g
    w * |(g - 1) / w| ^ 8 ≤ m / (1 - t) ^ 7 := by
  intro w
  have hbase : 0 < 1 - t := sub_pos.mpr ht.2
  have hwbase : 1 - t ≤ w := by
    exact le_add_of_nonneg_right (mul_nonneg ht.1 hg.1)
  have hw : 0 < w := hbase.trans_le hwbase
  by_cases he : g = 1
  · simp [he, div_nonneg hm (pow_nonneg hbase.le _)]
  have hM : 1 ≤ m := hmark (lt_of_le_of_ne hg.2 he)
  have hg8 : |g - 1| ^ 8 ≤ m := by
    rw [abs_of_nonpos (sub_nonpos.mpr hg.2), neg_sub]
    exact (pow_le_one₀ (sub_nonneg.mpr hg.2) (by linarith [hg.1])).trans hM
  calc
    w * |(g - 1) / w| ^ 8 = |g - 1| ^ 8 / w ^ 7 := by
      rw [abs_div, abs_of_pos hw, div_pow]
      field_simp [hw.ne']
    _ ≤ m / w ^ 7 := div_le_div_of_nonneg_right hg8 (pow_nonneg hw.le _)
    _ ≤ m / (1 - t) ^ 7 :=
      div_le_div_of_nonneg_left hm (pow_pos hbase _) (pow_le_pow_left₀ hbase.le hwbase _)

section CapComparison

open Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Appending one measurable cap keeps its conditional probability in the
denominator of the exact change in a marked expectation. -/
theorem integral_cond_sub_eq_cap_covariance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {G : Set X} (hG : MeasurableSet G)
    (hpos : 0 < μ.real G) {F : X → ℝ} (hF : MemLp F 2 μ) :
    (∫ x, F x ∂_root_.ProbabilityTheory.cond μ G) - (∫ x, F x ∂μ) =
      -_root_.ProbabilityTheory.covariance F (Gᶜ.indicator fun _ => (1 : ℝ)) μ / μ.real G := by
  classical
  let bad : X → ℝ := Gᶜ.indicator fun _ => 1
  have hb : MemLp bad 2 μ := (memLp_const (1 : ℝ)).indicator hG.compl.nullMeasurableSet
  have hmean : (∫ x, bad x ∂μ) = μ.real Gᶜ := by
    rw [show bad = Gᶜ.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator hG.compl]
    simp
  have hmarked : F * bad = Gᶜ.indicator F := by
    funext x
    by_cases hx : x ∈ Gᶜ <;> simp [bad, hx]
  have hpart := integral_cond_partition hG (hF.integrable (by norm_num))
  have hm : μ.real G + μ.real Gᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) hG
  change _ = -_root_.ProbabilityTheory.covariance F bad μ / μ.real G
  rw [_root_.ProbabilityTheory.covariance_eq_sub hF hb, hmarked,
    integral_indicator hG.compl, ← integral_cond_mul hG.compl, hmean, eq_div_iff hpos.ne']
  nlinarith only [congrArg (fun z => z * (∫ x, F x ∂μ)) hm, hpart]

/-- The two-score covariance change from inserting a cap includes the
connected failure moment and the product of the two mean changes. -/
theorem covariance_cond_sub_eq_cap_failure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {G : Set X} (hG : MeasurableSet G)
    (hpos : 0 < μ.real G) {F H : X → ℝ} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
    let bad := Gᶜ.indicator fun _ => (1 : ℝ)
    _root_.ProbabilityTheory.covariance F H (_root_.ProbabilityTheory.cond μ G) -
        _root_.ProbabilityTheory.covariance F H μ =
      -((∫ x in Gᶜ, (F x - (∫ y, F y ∂μ)) * (H x - (∫ y, H y ∂μ)) ∂μ) -
        μ.real Gᶜ * _root_.ProbabilityTheory.covariance F H μ) / μ.real G -
      _root_.ProbabilityTheory.covariance F bad μ *
        _root_.ProbabilityTheory.covariance H bad μ / (μ.real G) ^ 2 := by
  classical
  intro bad
  let ν := _root_.ProbabilityTheory.cond μ G
  let f := fun x => F x - ∫ y, F y ∂μ
  let h := fun x => H x - ∫ y, H y ∂μ
  have hGne : μ G ≠ 0 := by
    intro hzero
    simp [Measure.real, hzero] at hpos
  let : IsProbabilityMeasure ν := _root_.ProbabilityTheory.cond_isProbabilityMeasure hGne
  have hf : MemLp f 2 μ := hF.sub (memLp_const _)
  have hh : MemLp h 2 μ := hH.sub (memLp_const _)
  have center_integral (P : Measure X) [IsProbabilityMeasure P] (V : X → ℝ)
      (hV : Integrable V P) (c : ℝ) :
      (∫ x, V x - c ∂P) = (∫ x, V x ∂P) - c := by
    rw [integral_sub hV (integrable_const c), integral_const]
    simp
  have hfμ : (∫ x, f x ∂μ) = 0 := by
    rw [show f = _ from rfl, center_integral μ F (hF.integrable (by norm_num)), sub_self]
  have hhμ : (∫ x, h x ∂μ) = 0 := by
    rw [show h = _ from rfl, center_integral μ H (hH.integrable (by norm_num)), sub_self]
  have hfν : (∫ x, f x ∂ν) = -_root_.ProbabilityTheory.covariance F bad μ / μ.real G := by
    change (∫ x, F x - (∫ y, F y ∂μ) ∂ν) = _
    rw [center_integral ν F ((memLp_cond hF).integrable (by norm_num))]
    exact integral_cond_sub_eq_cap_covariance μ hG hpos hF
  have hhν : (∫ x, h x ∂ν) = -_root_.ProbabilityTheory.covariance H bad μ / μ.real G := by
    change (∫ x, H x - (∫ y, H y ∂μ) ∂ν) = _
    rw [center_integral ν H ((memLp_cond hH).integrable (by norm_num))]
    exact integral_cond_sub_eq_cap_covariance μ hG hpos hH
  have center_cov (P : Measure X) [IsProbabilityMeasure P]
      (hFP : Integrable F P) (hHP : Integrable H P) :
      _root_.ProbabilityTheory.covariance f h P = _root_.ProbabilityTheory.covariance F H P := by
    change _root_.ProbabilityTheory.covariance (fun x => F x - ∫ y, F y ∂μ) h P = _
    rw [_root_.ProbabilityTheory.covariance_sub_const_left hFP]
    change _root_.ProbabilityTheory.covariance F (fun x => H x - ∫ y, H y ∂μ) P = _
    exact _root_.ProbabilityTheory.covariance_sub_const_right hHP _
  have hfull : (∫ x, (f * h) x ∂μ) = _root_.ProbabilityTheory.covariance F H μ := by
    rw [← center_cov μ (hF.integrable (by norm_num)) (hH.integrable (by norm_num)),
      _root_.ProbabilityTheory.covariance_eq_sub hf hh, hfμ, hhμ, mul_zero, sub_zero]
  have hmoment : (∫ x, (f * h) x ∂ν) =
      (_root_.ProbabilityTheory.covariance F H μ - (∫ x in Gᶜ, (f * h) x ∂μ)) / μ.real G := by
    apply (eq_div_iff hpos.ne').mpr
    have hpart := integral_cond_partition hG (hf.integrable_mul hh)
    rw [hfull, integral_cond_mul hG.compl] at hpart
    dsimp only [ν]
    linarith only [hpart]
  have hp : μ.real G + μ.real Gᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) hG
  change _root_.ProbabilityTheory.covariance F H ν - _ =
    -((∫ x in Gᶜ, (f * h) x ∂μ) - μ.real Gᶜ * _) / μ.real G - _
  rw [← center_cov ν ((memLp_cond hF).integrable (by norm_num))
    ((memLp_cond hH).integrable (by norm_num)),
    _root_.ProbabilityTheory.covariance_eq_sub (memLp_cond hf) (memLp_cond hh),
    ← show ν = _root_.ProbabilityTheory.cond μ G from rfl, hmoment, hfν, hhν,
    show μ.real Gᶜ = 1 - μ.real G by linarith only [hp]]
  field_simp [hpos.ne']
  ring

/-- The change of a signed Hessian under a fixed cap. The contact is
the mean of the action's mixed derivative in each of the two laws. -/
theorem signedHessian_cond_sub_eq_cap_failure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {G : Set X} (hG : MeasurableSet G)
    (hpos : 0 < μ.real G) {F H J : X → ℝ}
    (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) (hJ : MemLp J 2 μ) :
    let ν := _root_.ProbabilityTheory.cond μ G
    let bad := Gᶜ.indicator fun _ => (1 : ℝ)
    ((∫ x, J x ∂ν) - _root_.ProbabilityTheory.covariance F H ν) -
        ((∫ x, J x ∂μ) - _root_.ProbabilityTheory.covariance F H μ) =
      ((∫ x in Gᶜ, (F x - (∫ y, F y ∂μ)) * (H x - (∫ y, H y ∂μ)) ∂μ) -
        μ.real Gᶜ * _root_.ProbabilityTheory.covariance F H μ -
        _root_.ProbabilityTheory.covariance J bad μ) / μ.real G +
      _root_.ProbabilityTheory.covariance F bad μ *
        _root_.ProbabilityTheory.covariance H bad μ / (μ.real G) ^ 2 := by
  intro ν bad
  have hj := integral_cond_sub_eq_cap_covariance μ hG hpos hJ
  have hv := covariance_cond_sub_eq_cap_failure μ hG hpos hF hH
  dsimp only at hv
  change ((∫ x, J x ∂ν) - (∫ x, J x ∂μ)) = _ at hj
  rw [show ((∫ x, J x ∂ν) - _root_.ProbabilityTheory.covariance F H ν) -
        ((∫ x, J x ∂μ) - _root_.ProbabilityTheory.covariance F H μ) =
      ((∫ x, J x ∂ν) - (∫ x, J x ∂μ)) -
        (_root_.ProbabilityTheory.covariance F H ν -
          _root_.ProbabilityTheory.covariance F H μ) by ring, hj, hv]
  ring

/-- The uncut and capped partition functions use the same positive weight.
The cap normalization is evaluated in the tilted law at the probe value. -/
theorem hasDerivAt_logPartition_sub_cap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {G : Set X} (hG : MeasurableSet G) {W A : ℝ → C(X, ℝ)}
    (hW : Continuous (fun z : ℝ × X => W z.1 z.2))
    (hA : Continuous (fun z : ℝ × X => A z.1 z.2))
    (hd : ∀ r x, HasDerivAt (fun s => W s x) (-(1 : ℝ) * (W r x * A r x)) r)
    (t : ℝ) (hpos : ∀ x, 0 < W t x) (hcap : 0 < (normalizedLaw μ (W t)).real G) :
    HasDerivAt (fun s => WilsonBoundaryResponse.logPartition μ (W s) -
      WilsonBoundaryResponse.logPartition (_root_.ProbabilityTheory.cond μ G) (W s))
      (-_root_.ProbabilityTheory.covariance (A t) (Gᶜ.indicator fun _ => (1 : ℝ))
        (normalizedLaw μ (W t)) / (normalizedLaw μ (W t)).real G) t := by
  classical
  have hμG : μ G ≠ 0 := by
    intro hzero
    have hz : normalizedLaw μ (W t) G = 0 := withDensity_absolutelyContinuous μ _ hzero
    simp [Measure.real, hz] at hcap
  let : IsProbabilityMeasure (_root_.ProbabilityTheory.cond μ G) :=
    _root_.ProbabilityTheory.cond_isProbabilityMeasure hμG
  let : IsProbabilityMeasure (normalizedLaw μ (W t)) := isProbabilityMeasure_normalizedLaw μ _ hpos
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hfull := WilsonBoundaryResponse.hasDerivAt_logPartition μ 1 W A hW hA hd t hpos
  have hcut := WilsonBoundaryResponse.hasDerivAt_logPartition
    (_root_.ProbabilityTheory.cond μ G) 1 W A hW hA hd t hpos
  have hmean := integral_cond_sub_eq_cap_covariance (normalizedLaw μ (W t)) hG hcap
    ((A t).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [cond_normalizedLaw μ _ hpos hG, integral_normalizedLaw _ _ hpos,
    integral_normalizedLaw _ _ hpos] at hmean
  rw [← hmean]
  have hsign : -(1 : ℝ) * expectation μ (W t) (A t) -
      -(1 : ℝ) * expectation (_root_.ProbabilityTheory.cond μ G) (W t) (A t) =
    expectation (_root_.ProbabilityTheory.cond μ G) (W t) (A t) -
      expectation μ (W t) (A t) := by ring
  rw [← hsign]
  exact hfull.sub hcut

/-- Each cap is charged in the smaller of the two available directions
of the domain change. An already pinned root can use cap probability one. -/
theorem abs_logPartition_mixed_sub_le_of_caps (Z p : ℕ → Bool → Bool → ℝ)
    (n : ℕ) {r : ℝ} (hr : 0 < r) (A B : ℕ → ℝ)
    (hZ : ∀ k < n, ∀ x y, 0 < Z k x y)
    (hstep : ∀ k < n, ∀ x y, Z (k + 1) x y = Z k x y * p k x y)
    (hp : ∀ k < n, ∀ x y, r ≤ p k x y)
    (hA : ∀ k < n, ∀ y, |p k false y - p k true y| ≤ A k)
    (hB : ∀ k < n, ∀ x, |p k x false - p k x true| ≤ B k) :
    let D (k : ℕ) := Real.log (Z k false false) - Real.log (Z k true false) -
      Real.log (Z k false true) + Real.log (Z k true true)
    |D n - D 0| ≤ (2 / r) * ∑ k ∈ range n, min (A k) (B k) := by
  intro D
  rw [← sum_range_sub D n, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  let l (x y : Bool) := Real.log (p k x y)
  have hlog (x y : Bool) : Real.log (Z (k + 1) x y) = Real.log (Z k x y) + l x y := by
    rw [hstep k hk', Real.log_mul (hZ k hk' x y).ne' (hr.trans_le (hp k hk' x y)).ne']
  have he : D (k + 1) - D k = l false false - l true false - l false true + l true true := by
    dsimp only [D]
    simp only [hlog]
    ring
  have ha (y : Bool) : |l false y - l true y| ≤ A k / r :=
    (WilsonBoundaryResponse.abs_log_sub_le hr (hp k hk' false y) (hp k hk' true y)).trans
      (div_le_div_of_nonneg_right (hA k hk' y) hr.le)
  have hb (x : Bool) : |l x false - l x true| ≤ B k / r :=
    (WilsonBoundaryResponse.abs_log_sub_le hr (hp k hk' x false) (hp k hk' x true)).trans
      (div_le_div_of_nonneg_right (hB k hk' x) hr.le)
  rw [he]
  rcases le_total (A k) (B k) with hab | hba
  · rw [min_eq_left hab, show l false false - l true false - l false true + l true true =
      (l false false - l true false) - (l false true - l true true) by ring]
    exact (abs_sub _ _).trans ((add_le_add (ha false) (ha true)).trans_eq (by ring))
  · rw [min_eq_right hba, show l false false - l true false - l false true + l true true =
      (l false false - l false true) - (l true false - l true true) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hb false) (hb true)).trans_eq (by ring))

end CapComparison

private theorem capPartition_lower (Z p : ℕ → ℝ) (n : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hZ : 0 < Z 0) (hstep : ∀ k < n, Z (k + 1) = Z k * p k)
    (hp : ∀ k < n, r ≤ p k) : ∀ k ≤ n, r ^ k * Z 0 ≤ Z k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := by omega
    have hprev := ih hkn.le
    have hn : 0 ≤ Z k := (mul_nonneg (pow_nonneg hr _) hZ.le).trans hprev
    rw [hstep k hkn, pow_succ, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hprev hr).trans
      (mul_le_mul_of_nonneg_left (hp k hkn) hn)

/-- Normalize a jointly failed cap pattern by the fully capped
partition. Each inserted cap keeps its actual conditional mass. -/
theorem bad_mass_div_le_of_cap_ratios (Z p : ℕ → ℝ) (n : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (hr : b < 1) (hZ : 0 < Z 0)
    (hstep : ∀ k < n, Z (k + 1) = Z k * p k)
    (hp : ∀ k < n, 1 - b ≤ p k) (bad : ℝ) (hbad : bad ≤ b ^ n * Z 0) :
    bad / Z n ≤ (b / (1 - b)) ^ n := by
  have hr' : 0 < 1 - b := sub_pos.mpr hr
  have hlower := capPartition_lower Z p n hr'.le hZ hstep hp n le_rfl
  have hn : 0 < Z n := (mul_pos (pow_pos hr' _) hZ).trans_le hlower
  apply (div_le_iff₀ hn).mpr
  calc
    bad ≤ b ^ n * Z 0 := hbad
    _ = (b / (1 - b)) ^ n * ((1 - b) ^ n * Z 0) := by
      rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr'.ne')]
    _ ≤ (b / (1 - b)) ^ n * Z n :=
      mul_le_mul_of_nonneg_left hlower (pow_nonneg (div_nonneg hb hr'.le) _)

/-- A bound for the marked mass in the uncut law transfers to the
literal reference. Only the denominator comparison uses the caps.
The number of caps and the exponent of the marked-mass bound are independent. -/
theorem marked_mass_div_reference_le_of_caps (Z p : ℕ → ℝ) (n : ℕ)
    {b debt price ref mark : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) (hZ : 0 < Z 0)
    (hstep : ∀ k < n, Z (k + 1) = Z k * p k) (hp : ∀ k < n, 1 - b ≤ p k)
    (href : 0 < ref) (hcomp : Z n ≤ Real.exp debt * ref)
    (hmark : mark ≤ Real.exp (-price) * Z 0) :
    mark / ref ≤ Real.exp (debt + 2 * b * n - price) := by
  have hr : 0 < 1 - b := by linarith only [hb']
  have hdebit : 1 / (1 - b) - 1 ≤ 2 * b := by
    rw [sub_le_iff_le_add]
    apply (div_le_iff₀ hr).mpr
    nlinarith only [mul_nonneg hb (show 0 ≤ 1 - 2 * b by linarith only [hb'])]
  have hlog := (Real.log_le_sub_one_of_pos (one_div_pos.mpr hr)).trans hdebit
  rw [Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub] at hlog
  have he : Real.exp (-(2 * b)) ≤ 1 - b :=
    (Real.exp_le_exp.mpr (by linarith only [hlog])).trans_eq (Real.exp_log hr)
  have hkeep : Real.exp (-(2 * b * n)) * Z 0 ≤ Z n := by
    calc
      _ = Real.exp (-(2 * b)) ^ n * Z 0 := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring
      _ ≤ (1 - b) ^ n * Z 0 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) he _) hZ.le
      _ ≤ Z n := capPartition_lower Z p n hr.le hZ hstep hp n le_rfl
  have hscale : Z 0 ≤ Real.exp (debt + 2 * b * n) * ref := by
    have h := mul_le_mul_of_nonneg_left (hkeep.trans hcomp) (Real.exp_nonneg (2 * b * n))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add, add_comm (2 * b * n) debt] at h
    exact h
  apply (div_le_iff₀ href).mpr
  refine hmark.trans ((mul_le_mul_of_nonneg_left hscale (Real.exp_nonneg _)).trans_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

section Geometry

variable {ι : Type*} [PseudoMetricSpace ι] [DecidableEq ι]

private theorem le_polymerDist_iff {X Y : Finset ι} (hX : X.Nonempty) (hY : Y.Nonempty)
    {r : ℝ} : r ≤ polymerDist X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y := by
  simp only [polymerDist, hY, dite_true, Finset.le_inf'_iff]
  have hX' : (X : Set ι).Nonempty := hX
  simp only [Metric.le_infDist hX', Finset.mem_coe]
  constructor
  · intro h x hx y hy
    simpa only [dist_comm] using h y hy hx
  · intro h y hy x hx
    simpa only [dist_comm] using h x hx y hy

private theorem polymerDist_comm {X Y : Finset ι} (hX : X.Nonempty) (hY : Y.Nonempty) :
    polymerDist X Y = polymerDist Y X := by
  apply le_antisymm
  · rw [le_polymerDist_iff hY hX]
    intro y hy x hx
    rw [dist_comm]
    exact (le_polymerDist_iff hX hY).mp le_rfl x hx y hy
  · rw [le_polymerDist_iff hX hY]
    intro x hx y hy
    rw [dist_comm]
    exact (le_polymerDist_iff hY hX).mp le_rfl y hy x hx

private theorem polymerDist_union {X Y Z : Finset ι}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty) :
    polymerDist X (Y ∪ Z) = min (polymerDist X Y) (polymerDist X Z) := by
  have hYZ : (Y ∪ Z).Nonempty := hY.mono subset_union_left
  apply le_antisymm
  · apply le_min
    · rw [le_polymerDist_iff hX hY]
      intro x hx y hy
      exact (le_polymerDist_iff hX hYZ).mp le_rfl x hx y (mem_union_left _ hy)
    · rw [le_polymerDist_iff hX hZ]
      intro x hx z hz
      exact (le_polymerDist_iff hX hYZ).mp le_rfl x hx z (mem_union_right _ hz)
  · rw [le_polymerDist_iff hX hYZ]
    intro x hx y hy
    rcases mem_union.mp hy with hy | hy
    · exact (min_le_left _ _).trans ((le_polymerDist_iff hX hY).mp le_rfl x hx y hy)
    · exact (min_le_right _ _).trans ((le_polymerDist_iff hX hZ).mp le_rfl x hx y hy)

/-- The minimum tree length on three labelled supports, with edge
weights given by their minimum set distances. -/
def threeSupportTreeLength (X Y Z : Finset ι) : ℝ :=
  min (polymerDist X Y + polymerDist Y Z)
    (min (polymerDist Y Z + polymerDist Z X) (polymerDist Z X + polymerDist X Y))

private theorem le_split_or (x y z : ℝ) :
    let τ := min (x + y) (min (y + z) (z + x))
    τ / 2 ≤ min x z ∨ τ / 2 ≤ min y x ∨ τ / 2 ≤ min z y := by
  intro τ
  have h₁ : τ ≤ x + y := min_le_left _ _
  have h₂ : τ ≤ y + z := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : τ ≤ z + x := (min_le_right _ _).trans (min_le_right _ _)
  rcases le_total x y with hxy | hyx
  · rcases le_total x z with hxz | hzx
    · exact Or.inr (Or.inr (le_min (by linarith) (by linarith)))
    · exact Or.inr (Or.inl (le_min (by linarith) (by linarith)))
  · rcases le_total y z with hyz | hzy
    · exact Or.inl (le_min (by linarith) (by linarith))
    · exact Or.inr (Or.inl (le_min (by linarith) (by linarith)))

theorem threeSupportTreeLength_half_le_split {X Y Z : Finset ι}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty) :
    let τ := threeSupportTreeLength X Y Z
    τ / 2 ≤ polymerDist X (Y ∪ Z) ∨
      τ / 2 ≤ polymerDist Y (Z ∪ X) ∨
      τ / 2 ≤ polymerDist Z (X ∪ Y) := by
  intro τ
  rw [polymerDist_union hX hY hZ, polymerDist_union hY hZ hX, polymerDist_union hZ hX hY,
    polymerDist_comm hX hZ, polymerDist_comm hY hX, polymerDist_comm hZ hY]
  exact le_split_or _ _ _

omit [DecidableEq ι] in
/-- The two free anchors of a three-point tree are summable through a
fixed anchor whenever the single-edge exponential rows are bounded. -/
theorem threeAnchorTree_exp_row_le [Fintype ι] (a B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ i : ι, ∑ j : ι, Real.exp (-a * dist i j) ≤ B) (i : ι) :
    (∑ j : ι, ∑ k : ι, Real.exp (-a * threeSupportTreeLength {i} {j} {k})) ≤ 3 * B ^ 2 := by
  classical
  let w (x y : ι) := Real.exp (-a * dist x y)
  have hw (x y : ι) : 0 ≤ w x y := (Real.exp_pos _).le
  have hsymm (x y : ι) : w x y = w y x := by simp only [w, dist_comm x y]
  have hsingle (x y : ι) : polymerDist {x} {y} = dist x y := by
    simp [polymerDist, dist_comm]
  have hmin (x y z : ℝ) :
      Real.exp (-a * min x (min y z)) ≤
        Real.exp (-a * x) + Real.exp (-a * y) + Real.exp (-a * z) := by
    simp only [min_def]
    split_ifs <;> linarith only [Real.exp_nonneg (-a * x), Real.exp_nonneg (-a * y),
      Real.exp_nonneg (-a * z)]
  have hpoint (j k : ι) :
      Real.exp (-a * threeSupportTreeLength {i} {j} {k}) ≤
        w i j * w j k + w j k * w k i + w k i * w i j := by
    unfold threeSupportTreeLength
    simp only [hsingle]
    exact (hmin _ _ _).trans_eq (by simp only [w, mul_add, Real.exp_add])
  have htwo (v : ι → ι) : (∑ j : ι, ∑ k : ι, w i j * w (v j) k) ≤ B ^ 2 := by
    calc
      _ ≤ ∑ j : ι, w i j * B := by
        apply sum_le_sum
        intro j _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hrow (v j)) (hw i j)
      _ = (∑ j : ι, w i j) * B := by rw [sum_mul]
      _ ≤ B ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hrow i) hB
  have hpath₂ : (∑ j : ι, ∑ k : ι, w j k * w k i) ≤ B ^ 2 := by
    rw [sum_comm]
    simpa only [id_eq, fun j k => hsymm j k, mul_comm] using htwo id
  have hstar : (∑ j : ι, ∑ k : ι, w k i * w i j) ≤ B ^ 2 := by
    convert htwo (fun _ => i) using 1
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [hsymm k i, mul_comm]
  calc
    _ ≤ ∑ j : ι, ∑ k : ι, (w i j * w j k + w j k * w k i + w k i * w i j) :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => hpoint j k
    _ ≤ 3 * B ^ 2 := by
      simp only [sum_add_distrib]
      have hpath₁ : (∑ j : ι, ∑ k : ι, w i j * w j k) ≤ B ^ 2 := htwo id
      linarith only [hpath₁, hpath₂, hstar]

end Geometry

section Moments

variable {ι E : Type*} [TopologicalSpace E] [CompactSpace E]
  [MeasurableSpace (ι → E)] [BorelSpace (ι → E)]
  (μ : Measure (ι → E)) [IsProbabilityMeasure μ]

private theorem memLp_mark (F : C((ι → E), ℝ)) (p : ℝ≥0∞) : MemLp F p μ :=
  F.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem lpNorm_le_eight (F : C((ι → E), ℝ)) {p : ℝ≥0∞} (hp : p ≤ 8) :
    lpNorm F p μ ≤ lpNorm F 8 μ := by
  have hF := (memLp_mark μ F 8)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)

private theorem lpNorm_centered_le (F : C((ι → E), ℝ)) :
    lpNorm (centered μ 1 F) 8 μ ≤ 2 * lpNorm F 8 μ := by
  let c := expectation μ 1 F
  have hmean : |c| ≤ lpNorm F 8 μ := by
    have hprob : c = ∫ x, F x ∂μ := by simp [c, expectation, integral_const]
    rw [hprob, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm F).trans
      ((lpNorm_one_eq_integral_norm (memLp_mark μ F 8).aestronglyMeasurable).ge.trans
        (lpNorm_le_eight μ F (by norm_num)))
  calc
    lpNorm (centered μ 1 F) 8 μ ≤ lpNorm F 8 μ + |c| := by
      have he : ⇑(centered μ 1 F) = (F : (ι → E) → ℝ) - fun _ => c := by
        funext x
        simp [centered, c]
      rw [he]
      simpa [lpNorm_const (by norm_num : (8 : ℝ≥0∞) ≠ 0) (IsProbabilityMeasure.ne_zero μ),
        Measure.real, Real.norm_eq_abs]
        using (lpNorm_sub_le (g := fun _ => c) (memLp_mark μ F 8) (by norm_num))
    _ ≤ 2 * lpNorm F 8 μ := by linarith

private theorem lpNorm_mul_centered_le (F G : C((ι → E), ℝ)) :
    lpNorm (centered μ 1 F * centered μ 1 G : C((ι → E), ℝ)) 4 μ ≤
      4 * lpNorm F 8 μ * lpNorm G 8 μ := by
  let f := centered μ 1 F
  let g := centered μ 1 G
  have hf := memLp_mark μ f 8
  have hg := memLp_mark μ g 8
  let : ENNReal.HolderTriple (8 : ℝ≥0∞) 8 4 := ⟨by
    have h : (8 : ℝ≥0)⁻¹ + (8 : ℝ≥0)⁻¹ = (4 : ℝ≥0)⁻¹ := by
      apply Subtype.ext
      norm_num
    have h₈ : (8 : ℝ≥0) ≠ 0 := by norm_num
    have h₄ : (4 : ℝ≥0) ≠ 0 := by norm_num
    change ((8 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((8 : ℝ≥0) : ℝ≥0∞)⁻¹ =
      ((4 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv h₈, ← ENNReal.coe_inv h₄, ← ENNReal.coe_add, h]⟩
  have hmul : eLpNorm (f * g : C((ι → E), ℝ)) 4 μ ≤ eLpNorm f 8 μ * eLpNorm g 8 μ := by
    simpa only [ContinuousMap.coe_mul, smul_eq_mul] using
      (eLpNorm_smul_le_mul_eLpNorm (p := 8) (q := 8) (r := 4) hf.aestronglyMeasurable hg.aestronglyMeasurable)
  calc
    lpNorm (f * g : C((ι → E), ℝ)) 4 μ ≤ lpNorm f 8 μ * lpNorm g 8 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm,
        ← toReal_eLpNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hmul
    _ ≤ (2 * lpNorm F 8 μ) * (2 * lpNorm G 8 μ) :=
      mul_le_mul (lpNorm_centered_le μ F) (lpNorm_centered_le μ G)
        lpNorm_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg)
    _ = _ := by ring

private theorem thirdCumulant_eq_cov_centered_mul (F G H : C((ι → E), ℝ)) :
    thirdCumulant μ 1 F G H = covariance μ 1 F (centered μ 1 G * centered μ 1 H) := by
  let P := expectationLinear μ (1 : C((ι → E), ℝ))
  let K := centered μ 1 G * centered μ 1 H
  rw [thirdCumulant_eq_centeredProducts μ 1 F G H (by simp), covariance, mul_assoc]
  change P ((F - (P F) • 1) * K) = P (F * K) - P F * P K
  simp [sub_mul, smul_eq_mul]

variable [PseudoMetricSpace ι] [DecidableEq ι]

/-- Center two marks in the same law, then split across a longest edge
of the minimum three-support tree. The supports may overlap. -/
theorem thirdCumulant_le_of_support_covariance (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hc : ∀ (X Y : Finset ι) (F G : C((ι → E), ℝ)),
      X.Nonempty → Y.Nonempty → DependsOn X F → DependsOn Y G →
      |covariance μ 1 F G| ≤
        C * (X.card : ℝ)^3 * (Y.card : ℝ)^3 *
          Real.exp (-a * polymerDist X Y) * lpNorm F 4 μ * lpNorm G 4 μ)
    {X Y Z : Finset ι} (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    {F G H : C((ι → E), ℝ)} (hF : DependsOn X F) (hG : DependsOn Y G) (hH : DependsOn Z H) :
    |thirdCumulant μ 1 F G H| ≤
      32 * C * (X.card : ℝ)^3 * (Y.card : ℝ)^3 * (Z.card : ℝ)^3 *
        Real.exp (-a * (threeSupportTreeLength X Y Z / 2)) *
          lpNorm F 8 μ * lpNorm G 8 μ * lpNorm H 8 μ := by
  let τ := threeSupportTreeLength X Y Z
  have bound (A B D : Finset ι) (F₁ F₂ F₃ : C((ι → E), ℝ))
      (hA : A.Nonempty) (hB : B.Nonempty) (hD : D.Nonempty)
      (h₁ : DependsOn A F₁) (h₂ : DependsOn B F₂) (h₃ : DependsOn D F₃)
      (hsep : τ / 2 ≤ polymerDist A (B ∪ D)) :
      |thirdCumulant μ 1 F₁ F₂ F₃| ≤
        32 * C * (A.card : ℝ)^3 * (B.card : ℝ)^3 * (D.card : ℝ)^3 *
          Real.exp (-a * (τ / 2)) * lpNorm F₁ 8 μ * lpNorm F₂ 8 μ * lpNorm F₃ 8 μ := by
    let K := centered μ 1 F₂ * centered μ 1 F₃
    have hK : DependsOn (B ∪ D) K := by
      intro x y hagree
      have hb := h₂ x y fun i hi => hagree i (mem_union_left _ hi)
      have hd := h₃ x y fun i hi => hagree i (mem_union_right _ hi)
      simp only [K, ContinuousMap.mul_apply, centered, ContinuousMap.sub_apply,
        ContinuousMap.smul_apply, ContinuousMap.one_apply, hb, hd]
    have hb : 1 ≤ (B.card : ℝ) := by exact_mod_cast hB.card_pos
    have hd : 1 ≤ (D.card : ℝ) := by exact_mod_cast hD.card_pos
    have hsize : ((B ∪ D).card : ℝ)^3 ≤ (2 * (B.card : ℝ) * (D.card : ℝ))^3 := by
      apply pow_le_pow_left₀ (by positivity)
      have h := Finset.card_union_le (s := B) (t := D)
      have hu : ((B ∪ D).card : ℝ) ≤ (B.card : ℝ) + (D.card : ℝ) := by exact_mod_cast h
      exact hu.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)])
    have hrate := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsep (neg_nonpos.mpr ha))
    rw [thirdCumulant_eq_cov_centered_mul]
    calc
      |covariance μ 1 F₁ K| ≤ C * (A.card : ℝ)^3 * ((B ∪ D).card : ℝ)^3 *
          Real.exp (-a * polymerDist A (B ∪ D)) * lpNorm F₁ 4 μ * lpNorm K 4 μ :=
        hc A _ F₁ K hA (hB.mono subset_union_left) h₁ hK
      _ ≤ C * (A.card : ℝ)^3 * (2 * (B.card : ℝ) * (D.card : ℝ))^3 *
          Real.exp (-a * (τ / 2)) * lpNorm F₁ 8 μ * (4 * lpNorm F₂ 8 μ * lpNorm F₃ 8 μ) := by
        have hprefix : C * (A.card : ℝ)^3 * ((B ∪ D).card : ℝ)^3 *
            Real.exp (-a * polymerDist A (B ∪ D)) ≤
            C * (A.card : ℝ)^3 * (2 * (B.card : ℝ) * (D.card : ℝ))^3 *
              Real.exp (-a * (τ / 2)) := by
          gcongr
        have hfirst := lpNorm_le_eight μ F₁ (by norm_num : (4 : ℝ≥0∞) ≤ 8)
        exact mul_le_mul (mul_le_mul hprefix hfirst lpNorm_nonneg (by positivity))
          (lpNorm_mul_centered_le μ F₂ F₃) lpNorm_nonneg
          (mul_nonneg (by positivity) lpNorm_nonneg)
      _ = _ := by ring
  rcases threeSupportTreeLength_half_le_split hX hY hZ with h | h | h
  · exact bound X Y Z F G H hX hY hZ hF hG hH h
  · rw [thirdCumulant_rotate μ 1 F G H]
    convert bound Y Z X G H F hY hZ hX hG hH hF h using 1
    ring
  · rw [thirdCumulant_rotate μ 1 F G H, thirdCumulant_rotate μ 1 G H F]
    convert bound Z X Y H F G hZ hX hY hH hF hG h using 1
    ring

end Moments

/-- A mixed boundary difference of a supported sum only uses terms
whose reads meet both edited sets. The summand norm can be an L¹ norm. -/
theorem norm_mixed_support_sum_le {X E J V : Type*} [DecidableEq X]
    [SeminormedAddCommGroup V] (s : Finset J) (S : J → Finset X) (P Q : Finset X)
    (F : J → (X → E) → V) (u : Bool → Bool → X → E) (W : J → ℝ)
    (hP : ∀ b x, x ∉ P → u true b x = u false b x)
    (hQ : ∀ a x, x ∉ Q → u a true x = u a false x)
    (hF : ∀ j ∈ s, ∀ v w, (∀ x ∈ S j, v x = w x) → F j v = F j w)
    (hW : ∀ j ∈ s, ∀ a b, ‖F j (u a b)‖ ≤ W j) :
    ‖((∑ j ∈ s, F j (u true true)) - ∑ j ∈ s, F j (u false true)) -
       ((∑ j ∈ s, F j (u true false)) - ∑ j ∈ s, F j (u false false))‖ ≤
      ∑ j ∈ s, if Disjoint (S j) P ∨ Disjoint (S j) Q then 0 else 4 * W j := by
  classical
  let Δ (G : Bool → Bool → V) : V := G true true - G false true - (G true false - G false false)
  change ‖Δ (fun a b => ∑ j ∈ s, F j (u a b))‖ ≤ _
  have hsum : Δ (fun a b => ∑ j ∈ s, F j (u a b)) = ∑ j ∈ s, Δ (fun a b => F j (u a b)) := by
    simp only [Δ, ← sum_sub_distrib]
  rw [hsum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  by_cases hdis : Disjoint (S j) P ∨ Disjoint (S j) Q
  · have hzero : Δ (fun a b => F j (u a b)) = 0 := by
      rcases hdis with hdis | hdis
      · have he (b : Bool) : F j (u true b) = F j (u false b) :=
          hF j hj _ _ (fun x hx => hP b x (fun hp => (disjoint_left.mp hdis) hx hp))
        simp only [Δ, he, sub_self]
      · have he (a : Bool) : F j (u a true) = F j (u a false) :=
          hF j hj _ _ (fun x hx => hQ a x (fun hq => (disjoint_left.mp hdis) hx hq))
        simp only [Δ, he, sub_self]
    simp [hdis, hzero]
  · simp only [hdis, ite_false]
    dsimp only [Δ]
    have h₁ := norm_sub_le (F j (u true true)) (F j (u false true))
    have h₂ := norm_sub_le (F j (u true false)) (F j (u false false))
    have h₃ := norm_sub_le (F j (u true true) - F j (u false true))
      (F j (u true false) - F j (u false false))
    linarith only [h₁, h₂, h₃, hW j hj true true, hW j hj false true,
      hW j hj true false, hW j hj false false]

section BinaryBoundary

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sign associated with a binary coordinate. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

private def flipBit (i : X) : Equiv.Perm (X → Bool) :=
  Function.Involutive.toPerm (f := fun u => Function.update u i (!u i)) <| by
    intro u
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]

/-- The normalized coefficient against the product of all binary signs. -/
def parityCoefficient (F : (X → Bool) → ℝ) : ℝ :=
  (Fintype.card (X → Bool) : ℝ)⁻¹ *
    ∑ u : X → Bool, (∏ i, bitSign (u i)) * F u

private theorem parityCoefficient_eq_zero_of_dependsOn {S : Finset X}
    {F : (X → Bool) → ℝ} (hF : DependsOn S F) (i : X) (hi : i ∉ S) :
    parityCoefficient F = 0 := by
  let φ (u : X → Bool) := (∏ j, bitSign (u j)) * F u
  have hφ (u : X → Bool) : φ (flipBit i u) = -φ u := by
    have hsame : F (flipBit i u) = F u :=
      hF _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    have hsign : bitSign (flipBit i u i) = -bitSign (u i) := by
      cases hu : u i <;> simp [flipBit, Function.Involutive.toPerm, bitSign, hu]
    have hr : (∏ j ∈ univ.erase i, bitSign (flipBit i u j)) =
        ∏ j ∈ univ.erase i, bitSign (u j) :=
      prod_congr rfl fun j hj => congrArg bitSign
        (Function.update_of_ne (mem_erase.mp hj).1 _ _)
    dsimp only [φ]
    rw [hsame, ← mul_prod_erase univ _ (mem_univ i), hsign, hr, neg_mul, neg_mul,
      mul_prod_erase univ (fun j => bitSign (u j)) (mem_univ i)]
  have hsum : (∑ u, φ u) = -(∑ u, φ u) := by
    calc
      _ = ∑ u, φ (flipBit i u) := (Equiv.sum_comp (flipBit i) φ).symm
      _ = _ := by simp only [hφ, sum_neg_distrib]
  change _ * (∑ u, φ u) = 0
  rw [show (∑ u, φ u) = 0 by linarith, mul_zero]

private theorem abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> simp [bitSign]

private theorem abs_parityCoefficient_le (F : (X → Bool) → ℝ)
    (W : ℝ) (hW : ∀ u, |F u| ≤ W) : |parityCoefficient F| ≤ W := by
  have hcard : 0 < (Fintype.card (X → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [parityCoefficient, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard.le)]
  calc
    _ ≤ (Fintype.card (X → Bool) : ℝ)⁻¹ *
        ∑ u : X → Bool, |(∏ i, bitSign (u i)) * F u| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (Fintype.card (X → Bool) : ℝ)⁻¹ * ∑ _u : X → Bool, W := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by positivity)
      simpa [abs_mul, Finset.abs_prod, abs_bitSign] using hW u
    _ = _ := by simp

/-- Any full parity coefficient must be paid by functions with the full
boundary among their declared reads. The envelopes are pointwise absolute
bounds on the summands, and labels may repeat the same support. -/
theorem abs_parityCoefficient_sum_le_full_support
    {J : Type*} (s : Finset J) (S : J → Finset X) (F : J → (X → Bool) → ℝ)
    (W : J → ℝ) (hF : ∀ j ∈ s, DependsOn (S j) (F j))
    (hW : ∀ j ∈ s, ∀ u, |F j u| ≤ W j) :
    |parityCoefficient (fun u => ∑ j ∈ s, F j u)| ≤
      ∑ j ∈ s, if S j = univ then W j else 0 := by
  classical
  have hsum : parityCoefficient (fun u => ∑ j ∈ s, F j u) =
      ∑ j ∈ s, parityCoefficient (F j) := by
    simp only [parityCoefficient, mul_sum]
    exact sum_comm
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  split_ifs with h
  · exact abs_parityCoefficient_le _ _ (hW j hj)
  · rw [eq_univ_iff_forall] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [parityCoefficient_eq_zero_of_dependsOn (hF j hj) i hi, abs_zero]

/-- A full parity interaction of amplitude `t` has coefficient `t`. -/
private theorem parityCoefficient_signedProduct (t : ℝ) :
    parityCoefficient (fun u : X → Bool => t * ∏ i, bitSign (u i)) = t := by
  have hs (u : X → Bool) : (∏ i, bitSign (u i)) * (t * ∏ i, bitSign (u i)) = t := by
    have ha : |∏ i, bitSign (u i)| = 1 := by simp [Finset.abs_prod, abs_bitSign]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with h | h <;> rw [h] <;> ring
  simp [parityCoefficient, hs]

/-- The full parity coefficient is unchanged by an additive vacuum
term on a nonempty boundary. -/
theorem parityCoefficient_affine_signedProduct [Nonempty X] (c t : ℝ) :
    parityCoefficient (fun u : X → Bool => c + t * ∏ i, bitSign (u i)) = t := by
  obtain ⟨i⟩ := ‹Nonempty X›
  have hc : parityCoefficient (fun _ : X → Bool => c) = 0 :=
    parityCoefficient_eq_zero_of_dependsOn (S := ∅) (fun _ _ _ => rfl) i (by simp)
  calc
    _ = parityCoefficient (fun _ : X → Bool => c) +
        parityCoefficient (fun u : X → Bool => t * ∏ i, bitSign (u i)) := by
      simp only [parityCoefficient, mul_add, sum_add_distrib]
    _ = _ := by rw [hc, parityCoefficient_signedProduct, zero_add]

/-- A full parity coefficient gives a lower bound on the exponentially
weighted incidence row through any boundary coordinate. -/
theorem exp_card_mul_abs_parityCoefficient_le_incidence
    {J : Type*} (s : Finset J) (S : J → Finset X) (F : J → (X → Bool) → ℝ)
    (W : J → ℝ) (hF : ∀ j ∈ s, DependsOn (S j) (F j))
    (hW : ∀ j ∈ s, ∀ u, |F j u| ≤ W j) (a : ℝ) (i : X) :
    Real.exp (a * Fintype.card X) * |parityCoefficient (fun u => ∑ j ∈ s, F j u)| ≤
      ∑ j ∈ s, if i ∈ S j then Real.exp (a * (S j).card) * W j else 0 := by
  refine (mul_le_mul_of_nonneg_left (abs_parityCoefficient_sum_le_full_support s S F W hF hW)
    (Real.exp_nonneg _)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  by_cases hS : S j = univ
  · simp [hS]
  · simp only [hS, ite_false, mul_zero]
    split_ifs
    · exact mul_nonneg (Real.exp_nonneg _) ((abs_nonneg _).trans (hW j hj fun _ => false))
    · exact le_rfl

end BinaryBoundary

end Mettapedia.QuantumTheory.YangMills.WilsonDenseCutComparison
