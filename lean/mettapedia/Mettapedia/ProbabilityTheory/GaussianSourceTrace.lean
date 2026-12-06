import Mettapedia.ProbabilityTheory.GaussianRealRows
import Mettapedia.ProbabilityTheory.GaussianNonlinearSources
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Trace pricing for quadratic Gaussian sources

The source covariance `C H⁻¹ C*` records how much of the complete Gaussian
precision a source actually reads. Its trace, rather than the number of
listed source rows, prices the normalized exponential moment. The moving
source minimum is retained, including for nonzero prescribed means.
For a bounded nonlinear weight, the perturbed potential's own infimum shift
and both displacement prices remain explicit. This does not identify a
Gaussian completion with a generated Haar measure.

The trace-pricing argument is adapted from the localized tilt estimates in
the October 2026 Wilson construction, in particular
`YM/AnalyticNext/CONNECTED_ACTIVITY_BOUNDS/QuadraticTilts.lean` at
<https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8>.
Here the source need not be diagonal: the existing exact Gaussian source
formula reduces the price to its full source covariance. No lower spectral
bound uniform in the integration dimension is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

open Finset Matrix MeasureTheory
open scoped Classical ComplexOrder Matrix

namespace Mettapedia.ProbabilityTheory.GaussianSourceTrace

open GaussianMatrixIntegral GaussianQuadraticElimination GaussianQuadraticMoments
  GaussianQuadraticSources

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Effective number of Gaussian source coordinates, with their actual weights. -/
def leverage (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) : ℝ :=
  (sourceCovariance H C).trace.re

/-- A squared linear mark in thermal units, centered in its own real law. -/
def centeredThermalSquare (H : Matrix ι ι ℂ) (β : ℝ) (v : ι → ℝ)
    (x : ι → ℝ) : ℝ :=
  (β / 2) * ((v ⬝ᵥ x) ^ 2 - ∫ y, (v ⬝ᵥ y) ^ 2 ∂realLaw (β • H))

omit [Fintype κ] [DecidableEq κ] in
/-- The mixed covariance is the square of the corresponding inverse read. -/
theorem covariance_thermalSquare_row_eq (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀ i j, (H i j).im = 0)
    (hCr : ∀ p i, (C p i).im = 0) {β : ℝ} (hβ : 0 < β)
    (v : ι → ℝ) (p : κ) :
    _root_.ProbabilityTheory.covariance
      (centeredThermalSquare H β (fun i => (C p i).re))
      (centeredThermalSquare H β v) (realLaw (β • H)) =
        (1 / 2 : ℝ) * ((C *ᵥ (H⁻¹ *ᵥ realEmbed v)) p).re ^ 2 := by
  let z := H⁻¹ *ᵥ realEmbed v
  have hentry : star (realEmbed (fun i => (C p i).re)) ⬝ᵥ z = (C *ᵥ z) p := by
    unfold dotProduct mulVec
    apply Finset.sum_congr rfl
    intro i _
    change star ((C p i).re : ℂ) * z i = C p i * z i
    have he : ((C p i).re : ℂ) = C p i := by
      apply Complex.ext <;> simp [hCr]
    rw [Complex.star_def, Complex.conj_ofReal, he]
  have hcov := covariance_centered_realSource_energy H hH hR hβ (fun i => (C p i).re) v
  change _root_.ProbabilityTheory.covariance
    (centeredThermalSquare H β (fun i => (C p i).re)) (centeredThermalSquare H β v)
    (realLaw (β • H)) = (1 / 2 : ℝ) * (star (realEmbed (fun i => (C p i).re)) ⬝ᵥ z).re ^ 2
    at hcov
  simpa only [hentry] using hcov

omit [DecidableEq κ] in
/-- A spatially weighted covariance row is controlled by the weighted inverse read. -/
theorem weighted_mixed_covariance_row_le (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀ i j, (H i j).im = 0)
    (hCr : ∀ p i, (C p i).im = 0) {β : ℝ} (hβ : 0 < β) (v : ι → ℝ)
    (w : κ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ p, w p * |_root_.ProbabilityTheory.covariance
      (centeredThermalSquare H β (fun i => (C p i).re))
      (centeredThermalSquare H β v) (realLaw (β • H))|) ≤
      (1 / 2) * ∑ p, w p * ‖(C *ᵥ (H⁻¹ *ᵥ realEmbed v)) p‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [covariance_thermalSquare_row_eq H C hH hR hCr hβ v p, abs_of_nonneg (by positivity),
    mul_left_comm (1 / 2)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hw p)
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm ((C *ᵥ (H⁻¹ *ᵥ realEmbed v)) p)) 2

omit [DecidableEq κ] in
/-- A difference of covariance rows is controlled by the product of the difference
and sum of the two inverse reads. The square-root factors retain the temporal
increment when the two marks are successive Gaussian updates. -/
theorem mixed_covariance_increment_le (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀ i j, (H i j).im = 0)
    (hCr : ∀ p i, (C p i).im = 0) {β : ℝ} (hβ : 0 < β) (v w : ι → ℝ) :
    let a := C *ᵥ (H⁻¹ *ᵥ realEmbed v)
    let b := C *ᵥ (H⁻¹ *ᵥ realEmbed w)
    (∑ p, |_root_.ProbabilityTheory.covariance
      (centeredThermalSquare H β (fun i => (C p i).re))
      (centeredThermalSquare H β v) (realLaw (β • H)) -
      _root_.ProbabilityTheory.covariance
      (centeredThermalSquare H β (fun i => (C p i).re))
      (centeredThermalSquare H β w) (realLaw (β • H))|) ≤
      (1 / 2) * Real.sqrt (∑ p, ‖a p - b p‖ ^ 2) * Real.sqrt (∑ p, ‖a p + b p‖ ^ 2) := by
  dsimp only
  let a := C *ᵥ (H⁻¹ *ᵥ realEmbed v)
  let b := C *ᵥ (H⁻¹ *ᵥ realEmbed w)
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ p, ‖a p - b p‖ * ‖a p + b p‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      rw [covariance_thermalSquare_row_eq H C hH hR hCr hβ,
        covariance_thermalSquare_row_eq H C hH hR hCr hβ]
      change |(1 / 2 : ℝ) * (a p).re ^ 2 - (1 / 2 : ℝ) * (b p).re ^ 2| ≤ _
      have hfactor : (1 / 2 : ℝ) * (a p).re ^ 2 - (1 / 2 : ℝ) * (b p).re ^ 2 =
          (1 / 2) * ((a p - b p).re * (a p + b p).re) := by
        simp only [Complex.sub_re, Complex.add_re]
        ring
      rw [hfactor, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
          (abs_nonneg _) (norm_nonneg _)) (by norm_num)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt univ (fun p => ‖a p - b p‖) (fun p => ‖a p + b p‖))
        (by norm_num)

omit [DecidableEq ι] in
/-- Exact time-weighted increment energy for finitely many reversible modes.
The bound by the initial energy survives eigenvalues arbitrarily close to one. -/
theorem spectral_increment_energy_hasSum (a u : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i < 1) :
    HasSum (fun k : ℕ => (k + 1 : ℝ) * ∑ i, ((1 - a i) * a i ^ k * u i) ^ 2)
      (∑ i, (u i / (1 + a i)) ^ 2) := by
  have hmode (i : ι) : HasSum
      (fun k : ℕ => (k + 1 : ℝ) * ((1 - a i) * a i ^ k * u i) ^ 2)
      ((u i / (1 + a i)) ^ 2) := by
    have hplus : 0 < 1 + a i := add_pos_of_pos_of_nonneg zero_lt_one (ha i)
    have hnorm : ‖a i ^ 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith only [mul_pos (sub_pos.mpr (ha1 i)) hplus]
    have hterm : (fun k : ℕ => (k + 1 : ℝ) * ((1 - a i) * a i ^ k * u i) ^ 2) =
        (fun k : ℕ => (1 - a i) ^ 2 * u i ^ 2 * ((k : ℝ) * (a i ^ 2) ^ k + (a i ^ 2) ^ k)) := by
      funext k
      rw [pow_right_comm (a i) 2 k]
      ring
    have hvalue : (u i / (1 + a i)) ^ 2 =
        (1 - a i) ^ 2 * u i ^ 2 * (a i ^ 2 / (1 - a i ^ 2) ^ 2 + (1 - a i ^ 2)⁻¹) := by
      have hminus : 1 - a i ≠ 0 := sub_ne_zero.mpr (ha1 i).ne'
      rw [show 1 - a i ^ 2 = (1 - a i) * (1 + a i) by ring]
      field_simp [hminus, hplus.ne']
      ring
    rw [hterm, hvalue]
    exact ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_norm_lt_one hnorm)).mul_left ((1 - a i) ^ 2 * u i ^ 2)
  simpa only [Finset.mul_sum] using
    (hasSum_sum (s := (univ : Finset ι)) fun i _ => hmode i)

omit [DecidableEq κ] in
/-- A mixed covariance row of squared marks is controlled by relative
quadratic-form bounds on the source family and the single test. -/
theorem mixed_covariance_row_le (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀ i j, (H i j).im = 0)
    (hCr : ∀ p i, (C p i).im = 0) {β ρ L : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (v : ι → ℝ)
    (hC : ∀ x, (∑ p, ‖(C *ᵥ x) p‖ ^ 2) ≤ ρ * quadratic H x)
    (hv : ∀ x, ‖star (realEmbed v) ⬝ᵥ x‖ ^ 2 ≤ L * quadratic H x) :
    (∑ p, |_root_.ProbabilityTheory.covariance
      (centeredThermalSquare H β (fun i => (C p i).re))
      (centeredThermalSquare H β v) (realLaw (β • H))|) ≤ ρ * L / 2 := by
  let z := H⁻¹ *ᵥ realEmbed v
  have hz : H *ᵥ z = realEmbed v := inverse_mulVec H hH _
  have hpair : (star (realEmbed v) ⬝ᵥ z).re = quadratic H z := by
    change (star (realEmbed v) ⬝ᵥ z).re = (star z ⬝ᵥ (H *ᵥ z)).re
    rw [hz, real_dot_symm]
  have hL : quadratic H z ≤ L := by
    have hq : 0 ≤ quadratic H z :=
      (Complex.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg z)).1
    have ht := hv z
    have hsq : (quadratic H z)^2 ≤ L * quadratic H z := by
      calc
        _ = |(star (realEmbed v) ⬝ᵥ z).re| ^ 2 := by rw [hpair, sq_abs]
        _ ≤ _ := (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans ht
    rcases hq.eq_or_lt with he | hp
    · rw [← he]
      exact hL0
    · by_contra! h
      nlinarith only [hsq, mul_pos (sub_pos.mpr h) hp]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ p, ‖(C *ᵥ z) p‖ ^ 2 := by
      simpa only [one_mul, z] using
        weighted_mixed_covariance_row_le H C hH hR hCr hβ v (fun _ => 1) (fun _ => zero_le_one)
    _ ≤ ρ * L / 2 := by
      have h := (hC z).trans (mul_le_mul_of_nonneg_left hL hρ)
      linarith

private lemma scalar_log_lower {a x : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hx : x ≤ 1) : -(1 - x) / a ≤ Real.log x := by
  have hxp : 0 < x := ha.trans_le hax
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hxp)
  rw [Real.log_inv] at h
  have hd : (1 - x) / x ≤ (1 - x) / a :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hx) ha hax
  have he : x⁻¹ - 1 = (1 - x) / x := by field_simp
  rw [he] at h
  simpa only [neg_neg, neg_div] using neg_le_neg (h.trans hd)

/-- The exact covariance trace controls the source log determinant. -/
theorem source_logdet_lower (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef)
    (hC : ∀ v, (∑ i, ‖(C *ᵥ v) i‖ ^ 2) ≤ quadratic H v)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    -(t / (1 - t)) * leverage H C ≤ Real.log (sourcePrecision H C t).det.re := by
  let P := sourcePrecision H C t
  have hp : P.PosDef := sourcePrecision_posDef H C hH hC ht ht1
  have hb (i : κ) := FiniteRangeLogDet.eigenvalues_bounds P hp.isHermitian
    (γ := 1 - t) (M := 1)
    (fun v => (sourcePrecision_bounds H C hH hC ht v).1)
    (fun v => by simpa only [one_mul] using (sourcePrecision_bounds H C hH hC ht v).2) i
  have hs : (∑ i : κ, (1 - hp.isHermitian.eigenvalues i)) = t * leverage H C := by
    have he : P.trace.re = ∑ i, hp.isHermitian.eigenvalues i := by
      have h := congrArg Complex.re hp.isHermitian.trace_eq_sum_eigenvalues
      rw [Complex.re_sum] at h
      exact h
    have he' : P.trace.re = (Fintype.card κ : ℝ) - t * leverage H C := by
      simp [P, sourcePrecision, leverage, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_one, Complex.mul_re]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    linarith
  calc
    -(t / (1 - t)) * leverage H C =
        ∑ i : κ, -(1 - hp.isHermitian.eigenvalues i) / (1 - t) := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib, hs]
      ring
    _ ≤ ∑ i : κ, Real.log (hp.isHermitian.eigenvalues i) :=
      Finset.sum_le_sum fun i _ => scalar_log_lower (sub_pos.mpr ht1) (hb i).1 (hb i).2
    _ = Real.log P.det.re := (FiniteRangeLogDet.logdet_eq P hp).symm

/-- Real-coordinate entropy, including the actual source-dependent minimum. -/
theorem real_source_entropy (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀ i k, (H i k).im = 0)
    (hCr : ∀ i k, (C i k).im = 0)
    (hC : ∀ v, (∑ i, ‖(C *ᵥ v) i‖ ^ 2) ≤ quadratic H v)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (m : ι → ℝ) :
    0 ≤ Real.log (∫ z : ι → ℝ,
        Real.exp (t * sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw H) -
      minimumShift H C t (realEmbed m) ∧
    Real.log (∫ z : ι → ℝ,
        Real.exp (t * sourceEnergy C (realEmbed m) (realEmbed z)) ∂realLaw H) -
      minimumShift H C t (realEmbed m) ≤
        t / (2 * (1 - t)) * leverage H C := by
  have hT := tiltedPrecision_posDef H C hH hC ht ht1
  have hTr := tiltedPrecision_real H C t hR hCr
  have hp := realPartition_pos H hH hR
  have htp := realPartition_pos _ hT hTr
  have he : 2 * Real.log (realPartition (tiltedPrecision H C t) / realPartition H) =
      -Real.log (sourcePrecision H C t).det.re := by
    rw [← Real.log_inv, ← one_div,
      ← partition_tilt_ratio H C hH hC ht ht1,
      partition_real_split _ hTr, partition_real_split H hR,
      Real.log_div htp.ne' hp.ne',
      Real.log_div (mul_pos htp htp).ne' (mul_pos hp hp).ne',
      Real.log_mul htp.ne' htp.ne', Real.log_mul hp.ne' hp.ne']
    ring
  have hl := source_logdet_lower H C hH hC ht ht1
  have hbase := sourceEnergy_real_entropy H C hH hR hCr hC ht ht1 m
  refine ⟨hbase.1, ?_⟩
  rw [sourceEnergy_real_moment H C hH hR hCr t m hT,
    Real.log_mul (Real.exp_pos _).ne' (div_pos htp hp).ne',
    Real.log_exp, add_sub_cancel_left]
  have hc : t / (2 * (1 - t)) * leverage H C =
      (t / (1 - t) * leverage H C) / 2 := by
    field_simp
  rw [hc]
  linarith

/-- The same trace price for the exact ratio of real Gaussian partitions. -/
theorem real_partition_entropy (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hR : ∀ i k, (H i k).im = 0)
    (hCr : ∀ i k, (C i k).im = 0)
    (hC : ∀ v, (∑ i, ‖(C *ᵥ v) i‖ ^ 2) ≤ quadratic H v)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ Real.log (realPartition (tiltedPrecision H C t) / realPartition H) ∧
    Real.log (realPartition (tiltedPrecision H C t) / realPartition H) ≤
      t / (2 * (1 - t)) * leverage H C := by
  have h := real_source_entropy H C hH hR hCr hC ht ht1 0
  have he := sourceEnergy_real_moment H C hH hR hCr t 0
    (tiltedPrecision_posDef H C hH hC ht ht1)
  simp only [show realEmbed (0 : ι → ℝ) = 0 by rfl,
    GaussianRealRows.minimumShift_zero, Real.exp_zero, one_mul, sub_zero] at he h
  rw [he] at h
  exact h

/-- A bounded nonlinear weight keeps its own infimum shift and displacement prices.
Only the Gaussian determinant term is replaced by the covariance trace. -/
theorem nonlinear_entropy_at_minimum (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hHreal : ∀ i j, (H i j).im = 0) (hCreal : ∀ i j, (C i j).im = 0)
    (hC : ∀ v, (∑ i, ‖(C *ᵥ v) i‖ ^ 2) ≤ quadratic H v)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (m : ι → ℝ)
    (R : (ι → ℝ) → ℝ) (hR : Measurable R) {K a : ℝ} (hRb : ∀ x, |R x| ≤ K)
    (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hlip : ∀ x y, |R x - R y| ≤ Mettapedia.Analysis.WeightedLipschitzExtension.weightedDistance L x y)
    (hcol : ∀ j, ∑ i, L i * |((H⁻¹ * C.conjTranspose) i j).re| ≤ a) :
    Real.log (∫ z, Real.exp (t * sourceEnergy C (realEmbed m) (realEmbed z))
      ∂(realLaw H).tilted (fun z => -R z)) -
        GaussianNonlinearSources.realMinimumShift H C t m R ≤
      t / (2 * (1 - t)) * leverage H C +
        2 * (∑ i, L i * |(shiftedCenter H C t (realEmbed m) i).re|) +
        (Fintype.card κ : ℝ) * GaussianNonlinearSources.noisePrice (1 - t) (Real.sqrt t * a) := by
  have h := GaussianNonlinearSources.log_nonlinear_real_source_at_minimum
    H C hH hHreal hCreal hC ht ht1 m R hR hRb L hL hlip hcol
  have hb := (real_partition_entropy H C hH hHreal hCreal hC ht ht1).2
  linarith only [h, hb]

omit [DecidableEq κ] in
/-- Simultaneous inverse-coupling rescaling leaves the effective source count unchanged. -/
theorem leverage_scaled (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) {β : ℝ} (hβ : 0 < β) :
    leverage (β • H) (Real.sqrt β • C) = leverage H C := by
  have hs : Real.sqrt β * β⁻¹ * Real.sqrt β = 1 := by
    calc
      _ = (Real.sqrt β * Real.sqrt β) * β⁻¹ := by ring
      _ = 1 := by rw [Real.mul_self_sqrt hβ.le, mul_inv_cancel₀ hβ.ne']
  unfold leverage sourceCovariance
  rw [inverse_real_smul H hH hβ]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  have hs' : Real.sqrt β * (β⁻¹ * Real.sqrt β) = 1 := by nlinarith only [hs]
  rw [hs', one_smul]

/-- Nonnegative leverage, bounded by the number of rows when the full source is dominated. -/
theorem leverage_bounds (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef)
    (hC : ∀ v, (∑ i, ‖(C *ᵥ v) i‖ ^ 2) ≤ quadratic H v) :
    0 ≤ leverage H C ∧ leverage H C ≤ Fintype.card κ := by
  have he (M : Matrix κ κ ℂ) (i : κ) : quadratic M (Pi.single i 1) = (M i i).re := by
    simp [quadratic, Pi.star_single]
  have hb (i : κ) : 0 ≤ (sourceCovariance H C i i).re ∧
      (sourceCovariance H C i i).re ≤ 1 := by
    have hl := sourceCovariance_nonneg H C hH (Pi.single i 1)
    have hu := sourceCovariance_upper H C hH zero_lt_one
      (by simpa only [one_mul] using hC) (Pi.single i 1)
    rw [he] at hl hu
    have hm : (∑ x : κ, ‖(Pi.single i (1 : ℂ) : κ → ℂ) x‖ ^ 2) = 1 := by
      apply Complex.ofReal_injective
      rw [normSum_eq_dot]
      simp [Pi.star_single]
    exact ⟨hl, by simpa only [hm, div_one] using hu⟩
  unfold leverage Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  exact ⟨Finset.sum_nonneg (fun i _ => (hb i).1),
    (Finset.sum_le_sum (fun i _ => (hb i).2)).trans_eq (by simp)⟩

section rows

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The existing normalized row-map law, at every positive inverse coupling. -/
theorem rows_entropy (L : (ι → ℝ) →ₗ[ℝ] F) (C : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    {γ β t : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (ht : 0 ≤ t) (ht1 : t < 1)
    (hL : ∀ x : ι → ℝ, γ * (∑ i, (x i) ^ 2) ≤ ‖L x‖ ^ 2)
    (hC : ∀ x : ι → ℝ, (∑ i, (C x i) ^ 2) ≤ ‖L x‖ ^ 2) :
    0 ≤ Real.log (∫ x, Real.exp ((t * β / 2) * (∑ i, (C x i) ^ 2))
      ∂GaussianRealRows.law L β) ∧
    Real.log (∫ x, Real.exp ((t * β / 2) * (∑ i, (C x i) ^ 2))
      ∂GaussianRealRows.law L β) ≤
        t / (2 * (1 - t)) * leverage (GaussianRealRows.gram L) (GaussianRealRows.rows C) := by
  have hp := GaussianRealRows.gram_posDef L hγ hL
  have hd := GaussianRealRows.rows_domination L C hC
  have h := real_source_entropy (β • GaussianRealRows.gram L)
    (Real.sqrt β • GaussianRealRows.rows C) (hp.smul hβ)
    (real_entries_real_smul _ (GaussianRealRows.gram_real L) β)
    (real_entries_real_smul _ (GaussianRealRows.rows_real C) (Real.sqrt β))
    (scaled_domination _ _ hd hβ.le) ht ht1 (0 : ι → ℝ)
  have he (x : ι → ℝ) :
      t * sourceEnergy (Real.sqrt β • GaussianRealRows.rows C) 0 (realEmbed x) =
        (t * β / 2) * (∑ i, (C x i) ^ 2) := by
    rw [sourceEnergy_scaled _ hβ.le, GaussianRealRows.sourceEnergy_rows]
    ring
  simpa only [show realEmbed (0 : ι → ℝ) = 0 by rfl, he,
    GaussianRealRows.minimumShift_zero, sub_zero, leverage_scaled _ _ hp hβ,
    GaussianRealRows.law] using h

end rows

/-- A full-rank source with no zero rows may still have a much smaller effective count. -/
theorem quarter_identity_leverage :
    leverage (1 : Matrix ι ι ℂ) ((1 / 4 : ℂ) • (1 : Matrix ι ι ℂ)) =
      (Fintype.card ι : ℝ) / 16 := by
  simp [leverage, sourceCovariance, Matrix.conjTranspose_smul, Matrix.trace_smul,
    Matrix.trace_one, Complex.mul_re]
  ring

/-- At tilt one half this full-rank control costs only one thirty-second per row. -/
theorem quarter_identity_trace_price :
    (1 / 2 : ℝ) / (2 * (1 - 1 / 2)) *
        leverage (1 : Matrix ι ι ℂ) ((1 / 4 : ℂ) • (1 : Matrix ι ι ℂ)) =
      (Fintype.card ι : ℝ) / 32 := by
  rw [quarter_identity_leverage]
  ring

omit [DecidableEq ι] in
/-- Exact comparison with the earlier row-count envelope; no floating-point input. -/
theorem quarter_identity_eightfold :
    8 * ((Fintype.card ι : ℝ) / 32) ≤
      -(Fintype.card ι : ℝ) / 2 * Real.log (1 - (1 / 2 : ℝ)) := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  norm_num only at hl ⊢
  have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hl hn]

end Mettapedia.ProbabilityTheory.GaussianSourceTrace
