module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circulation control of the rescaled swirl source

This is the radial estimate in Constantin--Ignatova--Vicol,
*Regularity of asymptotically axisymmetric solutions to the 3D Navier--Stokes
equations with analytic forcing*, arXiv:2609.20803v2, Remark 5.2, (5.12).

For a rescaled swirl profile `S`, its potential-vorticity source is
`F = S² / R²`. The radial volume element in the lifted four-dimensional
space is `R³ dR`, so the relevant integral is `∫ S² R dR`. A velocity
bound `|S| ≤ K` and a circulation bound `|R S| ≤ D` give a logarithmic
bound on this integral. No bound on `S / R` is assumed.

The integral estimate and its power-log decay are certified here. Constructing
the ancient limit, proving the NS circulation bound, and applying the local
regularity criterion are separate PDE obligations.
-/

public section

noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSwirlSource

open Set Filter MeasureTheory
open scoped Topology

/-- The source in the lifted radial measure, including the null endpoint. -/
theorem lifted_source_density (S R : ℝ) :
    (S / R) ^ 2 * R ^ 3 = S ^ 2 * R := by
  by_cases hR : R = 0
  · simp [hR]
  · field_simp

private theorem square_le_of_abs_le {x K : ℝ} (h : |x| ≤ K) :
    x ^ 2 ≤ K ^ 2 := by
  nlinarith [sq_abs x, mul_self_le_mul_self (abs_nonneg x) h]

/-- Velocity controls the source near the axis; circulation controls it
away from the axis. The transition radius is `D / K`. -/
theorem radial_source_integral_le {S : ℝ → ℝ} {K D L : ℝ}
    (hS : Continuous S) (hK : 0 < K) (hD : 0 < D) (hL : 0 ≤ L)
    (hvel : ∀ R ∈ Icc 0 L, |S R| ≤ K)
    (hcirc : ∀ R ∈ Icc 0 L, |R * S R| ≤ D) :
    (∫ R in (0 : ℝ)..L, S R ^ 2 * R) ≤
      D ^ 2 * (1 / 2 + max 0 (Real.log (L * K / D))) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun R => S R ^ 2 * R) volume a b :=
    fun a b => ((hS.pow 2).mul continuous_id).intervalIntegrable a b
  have hik : ∀ a b : ℝ, IntervalIntegrable (fun R => K ^ 2 * R) volume a b :=
    fun a b => (continuous_const.mul continuous_id).intervalIntegrable a b
  have hnear : ∀ a, 0 ≤ a → a ≤ L →
      (∫ R in (0 : ℝ)..a, S R ^ 2 * R) ≤ K ^ 2 * a ^ 2 / 2 := by
    intro a ha haL
    calc
      _ ≤ ∫ R in (0 : ℝ)..a, K ^ 2 * R := by
        apply intervalIntegral.integral_mono_on ha (hi 0 a) (hik 0 a)
        intro R hR
        exact mul_le_mul_of_nonneg_right
          (square_le_of_abs_le (hvel R ⟨hR.1, hR.2.trans haL⟩)) hR.1
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hlog : 0 ≤ max 0 (Real.log (L * K / D)) := le_max_left _ _
  by_cases hsmall : L ≤ D / K
  · have hLK : L * K ≤ D := (le_div_iff₀ hK).mp hsmall
    have hsquare : (L * K) ^ 2 ≤ D ^ 2 := by
      nlinarith [mul_self_le_mul_self (mul_nonneg hL hK.le) hLK]
    have hrest := mul_nonneg (sq_nonneg D) hlog
    nlinarith [hnear L hL le_rfl]
  · have ha : 0 < D / K := div_pos hD hK
    have haL : D / K < L := lt_of_not_ge hsmall
    have hfar : (∫ R in D / K..L, S R ^ 2 * R) ≤
        D ^ 2 * Real.log (L / (D / K)) := by
      have hcont : ContinuousOn (fun R : ℝ => R⁻¹) (Icc (D / K) L) :=
        continuousOn_id.inv₀ (fun R hR => ne_of_gt (ha.trans_le hR.1))
      have hint : IntervalIntegrable (fun R : ℝ => D ^ 2 * R⁻¹) volume (D / K) L :=
        (continuousOn_const.mul hcont).intervalIntegrable_of_Icc haL.le
      calc
        _ ≤ ∫ R in D / K..L, D ^ 2 * R⁻¹ := by
          apply intervalIntegral.integral_mono_on haL.le (hi _ _) hint
          intro R hR
          have hRpos : 0 < R := ha.trans_le hR.1
          have hs := square_le_of_abs_le
            (hcirc R ⟨hRpos.le, hR.2⟩)
          rw [← div_eq_mul_inv, le_div_iff₀ hRpos]
          nlinarith only [hs]
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans haL)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (D / K)) (hi (D / K) L)
    have hleft : K ^ 2 * (D / K) ^ 2 / 2 = D ^ 2 / 2 := by
      field_simp
    have hratio : L / (D / K) = L * K / D := by field_simp
    have hn := hnear (D / K) ha.le haL.le
    rw [hleft] at hn
    rw [hratio] at hfar
    have hm := mul_le_mul_of_nonneg_left
      (le_max_right (0 : ℝ) (Real.log (L * K / D))) (sq_nonneg D)
    linarith

/-- The logarithmic loss in the radial integral is dominated by every
positive power. In (5.12), the exponent is `2 * h`. -/
theorem power_log_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t ^ a * (1 + |Real.log t|)) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => t ^ a) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).continuousWithinAt.tendsto
  have hl := (tendsto_log_mul_rpow_nhdsGT_zero ha).abs
  have hsum := hp.add hl
  simp only [abs_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht) a)]
  ring

/-- The explicit logarithmic price allows arbitrary polynomial velocity
growth. Its decay exponent comes only from the circulation. -/
theorem scaled_radial_price_le {K D L h p t : ℝ}
    (hK : 0 < K) (hD : 0 < D) (hL : 0 < L) (ht : 0 < t) :
    (D * t ^ h) ^ 2 * (1 / 2 + max 0 (Real.log (L * (K * t ^ p) / (D * t ^ h)))) ≤
      (D ^ 2 * (1 / 2 + |Real.log (L * K / D)| + |p - h|)) *
        (t ^ (2 * h) * (1 + |Real.log t|)) := by
  let A := Real.log (L * K / D)
  have htp := Real.rpow_pos_of_pos ht p
  have hth := Real.rpow_pos_of_pos ht h
  have hlog : Real.log (L * (K * t ^ p) / (D * t ^ h)) =
      A + (p - h) * Real.log t := by
    dsimp [A]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hL.ne' (by positivity), Real.log_mul hK.ne' htp.ne',
      Real.log_mul hD.ne' hth.ne', Real.log_rpow ht,
      Real.log_rpow ht, Real.log_div (by positivity) hD.ne',
      Real.log_mul hL.ne' hK.ne']
    ring
  have hsquare : (D * t ^ h) ^ 2 = D ^ 2 * t ^ (2 * h) := by
    rw [mul_pow, mul_comm (2 : ℝ) h, Real.rpow_mul ht.le]
    norm_num
  rw [hlog, hsquare]
  have habs : max 0 (A + (p - h) * Real.log t) ≤
      |A| + |p - h| * |Real.log t| := by
    apply max_le
    · positivity
    · calc
        _ ≤ |A| + |(p - h) * Real.log t| :=
          add_le_add (le_abs_self _) (le_abs_self _)
        _ = _ := by rw [abs_mul]
  have hc : 1 / 2 + max 0 (A + (p - h) * Real.log t) ≤
      (1 / 2 + |A| + |p - h|) * (1 + |Real.log t|) := by
    nlinarith [abs_nonneg A, abs_nonneg (p - h), abs_nonneg (Real.log t),
      mul_nonneg (abs_nonneg A) (abs_nonneg (Real.log t))]
  calc
    _ ≤ (D ^ 2 * t ^ (2 * h)) *
        ((1 / 2 + |A| + |p - h|) * (1 + |Real.log t|)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by dsimp [A]; ring

/-- The scalar price itself vanishes, so it also controls integrals
over additional finite-measure parameters with uniform profile bounds. -/
theorem scaled_radial_price_tendsto_zero {K D L h p : ℝ}
    (hK : 0 < K) (hD : 0 < D) (hL : 0 < L) (hh : 0 < h) :
    Tendsto (fun t : ℝ => (D * t ^ h) ^ 2 *
      (1 / 2 + max 0 (Real.log (L * (K * t ^ p) / (D * t ^ h)))))
      (𝓝[>] 0) (𝓝 0) := by
  have hl := (power_log_tendsto_zero (by positivity : 0 < 2 * h)).const_mul
    (D ^ 2 * (1 / 2 + |Real.log (L * K / D)| + |p - h|))
  simp only [mul_zero] at hl
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact scaled_radial_price_le hK hD hL ht

/-- Polynomial growth of the velocity profile is allowed: a positive power
of decay in the rescaled circulation still removes its integrated source.
The bounds need hold only eventually as the scale parameter tends to zero. -/
theorem radial_sources_tendsto_zero {S : ℝ → ℝ → ℝ} {K D L h p : ℝ}
    (hK : 0 < K) (hD : 0 < D) (hL : 0 < L) (hh : 0 < h)
    (hprofiles : ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (S t) ∧
      (∀ R ∈ Icc 0 L, |S t R| ≤ K * t ^ p) ∧
      (∀ R ∈ Icc 0 L, |R * S t R| ≤ D * t ^ h)) :
    Tendsto (fun t => ∫ R in (0 : ℝ)..L, S t R ^ 2 * R) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (scaled_radial_price_tendsto_zero (p := p) hK hD hL hh)
  · filter_upwards with t
    exact intervalIntegral.integral_nonneg hL.le
      (fun R hR => mul_nonneg (sq_nonneg _) hR.1)
  · filter_upwards [hprofiles, self_mem_nhdsWithin] with t ht htpos
    exact radial_source_integral_le ht.1
      (mul_pos hK (Real.rpow_pos_of_pos htpos p))
      (mul_pos hD (Real.rpow_pos_of_pos htpos h)) hL.le ht.2.1 ht.2.2

end Mettapedia.FluidDynamics.NavierStokes.CIVSwirlSource
