/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.ExponentialTiltEntropy
import Mathlib.Probability.Moments.Covariance

/-!
# Bounded local insertions in a normalized law

Multiplication by `exp R` retains its normalizer exactly. If `|R| <= K`
almost everywhere under a probability law, any integrable exponential
source remains integrable after the insertion. Its logarithmic moment
changes by at most `2*K`: one contribution is the sourced integral and
the other is the normalization. The underlying law need not be Gaussian,
log-concave, a product, or independent of other parameters.

This compares a source before and after a bounded modification. It does
not bound the source moment under the unmodified law, nor spatial
correlations. In particular, using an extensive bound for `R` gives an
extensive comparison; locality must be supplied by the application.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace Mettapedia.ProbabilityTheory.BoundedTiltComparison
open ExponentialTiltEntropy
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma integrable_exp_add {F R : Ω → ℝ} {K : ℝ}
    (hF : Integrable (fun x => Real.exp (F x)) μ) (hR : AEMeasurable R μ)
    (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    Integrable (fun x => Real.exp (F x + R x)) μ := by
  have hFm : AEMeasurable F μ := by
    simpa only [Real.log_exp] using hF.aestronglyMeasurable.aemeasurable.log
  apply (hF.mul_const (Real.exp K)).mono' ((hFm.add hR).exp.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)) (Real.exp_pos _).le

lemma integrable_exp {R : Ω → ℝ} {K : ℝ}
    (hR : AEMeasurable R μ) (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    Integrable (fun x => Real.exp (R x)) μ := by
  simpa using integrable_exp_add μ (F:=fun _ => 0) (by simp) hR hbound

theorem integrable_exp_tilted {F R : Ω → ℝ} {K : ℝ}
    (hF : Integrable (fun x => Real.exp (F x)) μ) (hR : AEMeasurable R μ)
    (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    Integrable (fun x => Real.exp (F x)) (μ.tilted R) := by
  rw [integrable_tilted_iff (integrable_exp μ hR hbound)]
  simpa only [Real.exp_add, smul_eq_mul, mul_comm] using integrable_exp_add μ hF hR hbound

theorem abs_log_partition_le {R : Ω → ℝ} {K : ℝ}
    (hR : AEMeasurable R μ) (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    |Real.log (∫ x, Real.exp (R x) ∂μ)| ≤ K := by
  have hh := abs_log_integral_exp_sub_le μ R (fun _ => 0)
    (integrable_exp μ hR hbound) (by simp) (by simpa using hbound)
  simpa only [Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Real.log_one, sub_zero] using hh

theorem log_moment_tilted {F R : Ω → ℝ}
    (hR : Integrable (fun x => Real.exp (R x)) μ)
    (hFR : Integrable (fun x => Real.exp (F x + R x)) μ) :
    Real.log (∫ x, Real.exp (F x) ∂(μ.tilted R)) =
      Real.log (∫ x, Real.exp (F x + R x) ∂μ) - Real.log (∫ x, Real.exp (R x) ∂μ) := by
  rw [integral_exp_tilted R F]
  simp only [Pi.add_apply, add_comm (R _) (F _)]
  exact Real.log_div (integral_exp_pos hFR).ne' (integral_exp_pos hR).ne'

theorem abs_log_moment_tilted_sub {F R : Ω → ℝ} {K : ℝ}
    (hF : Integrable (fun x => Real.exp (F x)) μ) (hR : AEMeasurable R μ)
    (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    |Real.log (∫ x, Real.exp (F x) ∂(μ.tilted R)) -
      Real.log (∫ x, Real.exp (F x) ∂μ)| ≤ 2*K := by
  have he := integrable_exp μ hR hbound
  have hFR := integrable_exp_add μ hF hR hbound
  have h1 := abs_log_integral_exp_sub_le μ (fun x => F x+R x) F hFR hF (by
    simpa only [add_sub_cancel_left] using hbound)
  have h2 := abs_log_partition_le μ hR hbound
  rw [log_moment_tilted μ he hFR]
  have h := abs_sub (Real.log (∫ x,Real.exp (F x+R x) ∂μ)-Real.log (∫ x,Real.exp (F x) ∂μ))
    (Real.log (∫ x,Real.exp (R x) ∂μ))
  have heq : Real.log (∫ x,Real.exp (F x+R x) ∂μ) - Real.log (∫ x,Real.exp (R x) ∂μ) -
      Real.log (∫ x,Real.exp (F x) ∂μ) =
      (Real.log (∫ x,Real.exp (F x+R x) ∂μ)-Real.log (∫ x,Real.exp (F x) ∂μ)) -
      Real.log (∫ x,Real.exp (R x) ∂μ) := by ring
  rw [heq]
  linarith only [h,h1,h2]

private theorem abs_exp_sub_one_le_mul (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * (Real.exp x + 1) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), abs_of_nonneg hx]
    have h : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    calc
      Real.exp x - 1 = (1 - Real.exp (-x)) * Real.exp x := by
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ x * Real.exp x := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
      _ ≤ x * (Real.exp x + 1) := by gcongr; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)), abs_of_nonpos hx]
    calc
      -(Real.exp x - 1) ≤ -x := by linarith [Real.add_one_le_exp x]
      _ ≤ -x * (Real.exp x + 1) := by
        have := mul_nonneg (neg_nonneg.mpr hx) (Real.exp_nonneg x)
        linarith

/-- A uniform log tilt of size `K` changes a bounded mean by at most `4*K*M`.
The bound is linear in the tilt size for every `K ≥ 0`. -/
theorem abs_integral_tilted_sub_le {F R : Ω → ℝ} {M K : ℝ} (hK : 0 ≤ K)
    (hF : AEStronglyMeasurable F μ) (hFM : ∀ᵐ x ∂μ, |F x| ≤ M)
    (hR : AEMeasurable R μ) (hRK : ∀ᵐ x ∂μ, |R x| ≤ K) :
    |(∫ x, F x ∂(μ.tilted R)) - ∫ x, F x ∂μ| ≤ 4 * K * M := by
  let Z := ∫ x, Real.exp (R x) ∂μ
  let w (x : Ω) := Real.exp (R x) / Z
  have he := integrable_exp μ hR hRK
  have hZ : 0 < Z := integral_exp_pos he
  have hw : Integrable w μ := he.div_const _
  have hZw : ∫ x, w x ∂μ = 1 := by
    rw [show (∫ x, w x ∂μ) = Z / Z by exact integral_div _ _]
    exact div_self hZ.ne'
  have hw0 (x : Ω) : 0 ≤ w x := div_nonneg (Real.exp_nonneg _) hZ.le
  have hlog : |Real.log Z| ≤ K := abs_log_partition_le μ hR hRK
  have hFw : Integrable (fun x => w x * F x) μ := by
    apply (hw.mul_const M).mono' (hw.aestronglyMeasurable.mul hF)
    filter_upwards [hFM] with x hx
    simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)] using
      mul_le_mul_of_nonneg_left hx (hw0 x)
  have hIF : Integrable F μ := (MemLp.of_bound (p := 1) hF M
    (by simpa only [Real.norm_eq_abs] using hFM)).integrable le_rfl
  have hbd : ∀ᵐ x ∂μ, ‖w x * F x - F x‖ ≤ (2 * K * M) * (w x + 1) := by
    filter_upwards [hFM, hRK] with x hf hr
    have heq : Real.exp (R x - Real.log Z) = w x := by
      rw [Real.exp_sub, Real.exp_log hZ]
    have hL : |R x - Real.log Z| ≤ 2 * K := (abs_sub _ _).trans (by linarith)
    rw [Real.norm_eq_abs, ← sub_one_mul, abs_mul]
    calc
      |w x - 1| * |F x| ≤ (|R x - Real.log Z| * (w x + 1)) * |F x| :=
        mul_le_mul_of_nonneg_right (heq ▸ abs_exp_sub_one_le_mul _) (abs_nonneg _)
      _ ≤ (2 * K * (w x + 1)) * M := by gcongr
      _ = (2 * K * M) * (w x + 1) := by ring
  rw [integral_tilted R F]
  change |(∫ x, w x * F x ∂μ) - ∫ x, F x ∂μ| ≤ _
  rw [← integral_sub hFw hIF]
  calc
    |∫ x, w x * F x - F x ∂μ| ≤ ∫ x, ‖w x * F x - F x‖ ∂μ :=
      by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun x => w x * F x - F x))
    _ ≤ ∫ x, (2 * K * M) * (w x + 1) ∂μ :=
      integral_mono_ae (hFw.sub hIF).norm ((hw.add (integrable_const 1)).const_mul _) hbd
    _ = 4 * K * M := by
      rw [integral_const_mul, integral_add hw (integrable_const 1), hZw]
      simp
      ring

open _root_.ProbabilityTheory in
/-- Coupling two arbitrary probability factors by a bounded log interaction
controls the covariance of one bounded observable from each factor. -/
theorem abs_covariance_prod_tilted_le {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {R : Ω × Y → ℝ}
    {F : Ω → ℝ} {G : Y → ℝ} {K M N : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hR : AEMeasurable R (μ.prod ν)) (hRK : ∀ᵐ x ∂(μ.prod ν), |R x| ≤ K)
    (hF : Measurable F) (hG : Measurable G) (hFM : ∀ x, |F x| ≤ M) (hGN : ∀ y, |G y| ≤ N) :
    |covariance (fun p => F p.1) (fun p => G p.2) ((μ.prod ν).tilted R)| ≤ 12 * K * M * N := by
  let P := μ.prod ν
  let Q := P.tilted R
  let f (p : Ω × Y) := F p.1
  let g (p : Ω × Y) := G p.2
  let : IsProbabilityMeasure Q := isProbabilityMeasure_tilted (integrable_exp P hR hRK)
  have hf : Measurable f := hF.comp measurable_fst
  have hg : Measurable g := hG.comp measurable_snd
  have hfB (p : Ω × Y) : ‖f p‖ ≤ M := hFM p.1
  have hgB (p : Ω × Y) : ‖g p‖ ≤ N := hGN p.2
  have hcov₀ : covariance f g P = 0 := covariance_fst_snd_prod
    (MemLp.of_bound hF.aestronglyMeasurable M (Filter.Eventually.of_forall hFM))
    (MemLp.of_bound hG.aestronglyMeasurable N (Filter.Eventually.of_forall hGN))
  rw [covariance_eq_sub (MemLp.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hfB))
    (MemLp.of_bound hg.aestronglyMeasurable N (Filter.Eventually.of_forall hgB))] at hcov₀
  have hdf := abs_integral_tilted_sub_le P hK hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hfB) hR hRK
  have hdg := abs_integral_tilted_sub_le P hK hg.aestronglyMeasurable
    (Filter.Eventually.of_forall hgB) hR hRK
  have hdfg := abs_integral_tilted_sub_le P hK
    (hf.mul hg).aestronglyMeasurable (Filter.Eventually.of_forall (fun p => by
      rw [Pi.mul_apply, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hgB p) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hfB p) hN))) hR hRK
  have hm₁ : |∫ p, f p ∂P| ≤ M := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hfB))
  have hm₂ : |∫ p, g p ∂Q| ≤ N := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := Q) (Filter.Eventually.of_forall hgB))
  change |covariance f g Q| ≤ _
  rw [covariance_eq_sub (MemLp.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hfB))
    (MemLp.of_bound hg.aestronglyMeasurable N (Filter.Eventually.of_forall hgB))]
  let df := (∫ p, f p ∂Q) - ∫ p, f p ∂P
  let dg := (∫ p, g p ∂Q) - ∫ p, g p ∂P
  let dfg := (∫ p, (f * g) p ∂Q) - ∫ p, (f * g) p ∂P
  have hsplit : (∫ p, (f * g) p ∂Q) - (∫ p, f p ∂Q) * (∫ p, g p ∂Q) =
      dfg - (df * (∫ p, g p ∂Q) + (∫ p, f p ∂P) * dg) := by
    dsimp only [df, dg, dfg]
    rw [sub_eq_zero.mp hcov₀]
    ring
  rw [hsplit]
  calc
    _ ≤ |dfg| + (|df * (∫ p, g p ∂Q)| + |(∫ p, f p ∂P) * dg|) :=
      (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ 4 * K * (M * N) + ((4 * K * M) * N + M * (4 * K * N)) := by
      rw [abs_mul, abs_mul]
      exact add_le_add hdfg (add_le_add
        (mul_le_mul hdf hm₂ (abs_nonneg _) (by positivity))
        (mul_le_mul hm₁ hdg (abs_nonneg _) hM))
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
/-- Restricting both partitions to an energy sublevel can only decrease
the low-precision to high-precision ratio. The cross-multiplied form
also covers a cap of measure zero. -/
theorem energy_cap_partition_cross_le (E : Ω → ℝ) (hE : Measurable E)
    {a b r : ℝ} (hab : a ≤ b)
    (ha : Integrable (fun x => Real.exp (-a * E x)) μ)
    (hb : Integrable (fun x => Real.exp (-b * E x)) μ) :
    let S : Set Ω := {x | E x < r}
    (∫ x in S, Real.exp (-a * E x) ∂μ) * (∫ x, Real.exp (-b * E x) ∂μ) ≤
      (∫ x in S, Real.exp (-b * E x) ∂μ) * (∫ x, Real.exp (-a * E x) ∂μ) := by
  intro S
  let f (x : Ω) := Real.exp (-a * E x)
  let g (x : Ω) := Real.exp (-b * E x)
  let c := Real.exp ((b-a)*r)
  have hS : MeasurableSet S := measurableSet_lt hE measurable_const
  have hfg (x : Ω) : f x = Real.exp ((b-a)*E x) * g x := by
    dsimp only [f,g]
    rw [← Real.exp_add]
    congr 1
    ring
  have hin : (∫ x in S, f x ∂μ) ≤ c * ∫ x in S, g x ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ha.integrableOn (hb.integrableOn.const_mul c) hS
    intro x hx
    change f x ≤ c * g x
    rw [hfg]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt hx) (sub_nonneg.mpr hab))) (Real.exp_nonneg _)
  have hout : c * (∫ x in Sᶜ, g x ∂μ) ≤ ∫ x in Sᶜ, f x ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hb.integrableOn.const_mul c) ha.integrableOn hS.compl
    intro x hx
    change c * g x ≤ f x
    rw [hfg]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_not_gt hx) (sub_nonneg.mpr hab))) (Real.exp_nonneg _)
  have hp : (∫ x in S, f x ∂μ) * (∫ x in Sᶜ, g x ∂μ) ≤
      (∫ x in S, g x ∂μ) * (∫ x in Sᶜ, f x ∂μ) := by
    calc
      _ ≤ (c * ∫ x in S, g x ∂μ) * (∫ x in Sᶜ, g x ∂μ) :=
        mul_le_mul_of_nonneg_right hin (integral_nonneg (fun _ => Real.exp_nonneg _))
      _ = (∫ x in S, g x ∂μ) * (c * ∫ x in Sᶜ, g x ∂μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hout (integral_nonneg (fun _ => Real.exp_nonneg _))
  change (∫ x in S, f x ∂μ) * (∫ x, g x ∂μ) ≤
    (∫ x in S, g x ∂μ) * (∫ x, f x ∂μ)
  rw [← integral_add_compl hS (show Integrable f μ from ha),
    ← integral_add_compl hS (show Integrable g μ from hb)]
  simpa only [mul_add, mul_comm (∫ x in S, g x ∂μ) (∫ x in S, f x ∂μ), add_le_add_iff_left]
    using hp

end Mettapedia.ProbabilityTheory.BoundedTiltComparison
