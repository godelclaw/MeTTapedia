import Mettapedia.QuantumTheory.YangMills.WilsonShortHistoryPrecision
import Mettapedia.QuantumTheory.YangMills.WilsonWordTaylor
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Matching Wilson responses on the periodic cover

The coefficients of an absolutely summable lifted response are determined
by its finite torus sums. Local gauge comparisons retain a quadratic error
after their pure-gradient linear terms cancel. The older two-kernel inverse
has room for the support of those gauge comparisons in the frozen weight.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Filter
open scoped Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonLiftedReferenceMatching

open StrongCouplingCrossing (Site)
open WilsonKineticWinding (residue)

private theorem eventually_residue_ne {k l : Fin 4 → ℤ} (hne : k ≠ l) :
    ∀ᶠ n : ℕ in atTop, residue n k ≠ residue n l := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra! h
    exact hne (funext h)
  filter_upwards [eventually_ge_atTop (Int.natAbs (l i - k i))] with n hn he
  have he' : (k i : ZMod (n + 3)) = (l i : ZMod (n + 3)) := congrFun he i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (k i) (l i) (n + 3)).mp he'
  have hm := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hi.symm)
  simp only [Int.natAbs_natCast] at hm
  omega

/-- Vanishing of every finite periodization forces every lifted coefficient
to vanish. The limit keeps the full absolutely summable winding family. -/
theorem eq_zero_of_periodization {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : (Fin 4 → ℤ) → E) (hf : Summable (fun k => ‖f k‖))
    (hperiod : ∀ n (p : Site 4 n), (∑' k, if residue n k = p then f k else 0) = 0) :
    ∀ l, f l = 0 := by
  classical
  intro l
  let F (n : ℕ) (k : Fin 4 → ℤ) := if residue n k = residue n l then f k else 0
  let G (k : Fin 4 → ℤ) := if k = l then f k else 0
  have hp (k : Fin 4 → ℤ) : Tendsto (F · k) atTop (𝓝 (G k)) := by
    by_cases h : k = l
    · subst k
      simp [F, G]
    · have he : (F · k) =ᶠ[atTop] fun _ => G k :=
        (eventually_residue_ne h).mono fun n hn => by simp [F, G, hn, h]
      exact tendsto_const_nhds.congr' he.symm
  have hb : ∀ᶠ n in atTop, ∀ k, ‖F n k‖ ≤ ‖f k‖ := by
    exact Eventually.of_forall (fun n k => by
      by_cases h : residue n k = residue n l <;> simp [F, h, norm_nonneg])
  have h := tendsto_tsum_of_dominated_convergence hf hp hb
  have hzero (n : ℕ) : (∑' k, F n k) = 0 := hperiod n (residue n l)
  simp only [G, tsum_ite_eq, hzero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_one)
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open WilsonActionTaylor (norm_word_score_error wordRelativeScore relativeScore)

/-- The exact endpoint change of an ordered link, after removing the two
linear endpoint increments, has a square-sum remainder. -/
theorem endpoint_gauge_difference_le (g u h : SU2) :
    ‖(quaternion (g * u * h⁻¹)).im - (quaternion u).im -
          (quaternion g).im + (quaternion h).im‖ ≤
      (‖quaternion g - 1‖ + ‖quaternion u - 1‖ + ‖quaternion h - 1‖) ^ 2 / 2 := by
  have hn : ‖star (quaternion h) - 1‖ = ‖quaternion h - 1‖ := by
    calc
      _ = ‖star (quaternion h - 1)‖ := by rw [star_sub, star_one]
      _ = _ := norm_star _
  have hw := norm_word_score_error [(g, 1), (u, 1), (h⁻¹, 1)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_nil,
    one_mul, mul_one, inv_one, wordRelativeScore, List.sum_cons, relativeScore,
    quaternion_one, quaternion_inv_star, Quaternion.im_star, hn, add_zero] at hw
  have he : (quaternion (g * u * h⁻¹)).im - (quaternion u).im -
          (quaternion g).im + (quaternion h).im =
      (quaternion (g * (u * h⁻¹))).im -
        ((quaternion g).im + ((quaternion u).im + -(quaternion h).im)) := by
    rw [mul_assoc]
    abel
  rw [he]
  convert hw using 2
  ring

open WilsonGaussianSourceLocality (frozenSpatialRate)
open WilsonHistoryLocalConfinement (curvedHessianRate confinementFactor parentCurvatureFactor)

/-- The degree and support arithmetic for the older two-kernel inverse,
with endpoints labelled on the lattice of the fixed current field. -/
theorem lifted_inverse_budget :
    let J : ℝ := (8 * 400000000 + 33) ^ 4
    let g := (99 / 100 : ℝ) * (7 / 8) * curvedHessianRate 4 1
    320 * frozenSpatialRate * (5 * J + 16) < 26 ∧
      2 * 833 * J < Real.exp 96 ∧ (163 / (10 : ℝ) ^ 9) ^ 2 < g / 40 := by
  intro J g
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 320 * (15 / (10 : ℝ) ^ 41) * (5 * J + 16) := by
        gcongr
        exact WilsonShortHistoryPrecision.frozenSpatialRate_upper
      _ < _ := by norm_num [J]
  · have h : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    calc
      _ < (27 / 10 : ℝ) ^ 96 := by norm_num [J]
      _ ≤ Real.exp 1 ^ 96 := pow_le_pow_left₀ (by norm_num) h _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  · have hpi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
    have hc : confinementFactor 4 1 = (328676549136 : ℝ) := by
      norm_num [confinementFactor, parentCurvatureFactor]
    have hden : 0 < 40 * (Real.pi ^ 2 * (328676549136 : ℝ)) := by positivity
    have he : g / 40 = ((99 / 100 : ℝ) * (7 / 8) * 4) /
        (40 * (Real.pi ^ 2 * (328676549136 : ℝ))) := by
      dsimp [g, curvedHessianRate]
      rw [hc]
      ring
    rw [he]
    apply (lt_div_iff₀ hden).mpr
    have hp := mul_lt_mul_of_pos_left hpi
      (show 0 < (163 / (10 : ℝ) ^ 9) ^ 2 * 40 * 328676549136 by positivity)
    linarith only [hp]

end Mettapedia.QuantumTheory.YangMills.WilsonLiftedReferenceMatching
