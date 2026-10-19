-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
-- Released under Apache 2.0 license; see ../licenses/CIVAxisymmetric-LICENSE.
import MettapediaNS.CIVAxisResidual

/-!
# Removal of the axis in the actual scalar residual

Adapted from the cutoff splitting in Armstrong--Vicol,
https://github.com/scottnarmstrong/CIVAxisymmetric/blob/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Zoom/FiniteResidual.lean

Modifications: the lane's time-first Euclidean coordinates, actual
adjoint pairing with its divergence, and a separate off-axis source
limit. No prescribed-force derivative bound enters. Linearity is proved
for genuine first and second derivatives. The rescaling index tends to
infinity first at each fixed positive cutoff; the cutoff is removed last.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAxisRemoval

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVPartialDiffusion CIVAxisCutoff CIVAxisResidual
open scoped Topology ContDiff

private theorem directional_add {f g : Point → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (v : Point) :
    directional v (fun p => f p + g p) = fun p => directional v f p + directional v g p := by
  funext p
  simp only [directional, fderiv_fun_add (hf.differentiable (by simp) p)
    (hg.differentiable (by simp) p), _root_.add_apply]

/-- Splitting a test preserves the SAME scalar and drift/divergence
fields. No independent choices of interior histories are introduced. -/
theorem pairing_add {f g : Point → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q : Point → ℝ) (b : Point → LiftSpace) (d : Point → ℝ) :
    pairing q b d (fun p => f p + g p) = fun p => pairing q b d f p + pairing q b d g p := by
  have h2 (v : Point) : directional v (directional v (fun p => f p + g p)) =
      fun p => directional v (directional v f) p + directional v (directional v g) p := by
    rw [directional_add hf hg, directional_add (directional_smooth hf v) (directional_smooth hg v)]
  funext p
  simp only [pairing_eq, partialLaplacian, h2, Finset.sum_add_distrib]
  simp only [directional_add hf hg, fderiv_fun_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p), _root_.add_apply]
  ring

theorem pairing_split {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (q : Point → ℝ) (b : Point → LiftSpace) (d : Point → ℝ) (ε : ℝ) :
    pairing q b d Φ = fun p => pairing q b d (nearTest ε Φ) p + pairing q b d (offTest ε Φ) p := by
  calc
    _ = pairing q b d (fun p => nearTest ε Φ p + offTest ε Φ p) :=
      congrArg (pairing q b d) (test_split ε Φ)
    _ = _ := pairing_add (nearTest_smooth hΦ ε) (offTest_smooth hΦ ε) q b d

theorem integral_pairing_split {q d : Point → ℝ} {b : Point → LiftSpace}
    (hq : Continuous q) (hb : Continuous b) (hd : Continuous d)
    {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (ε : ℝ) :
    (∫ p, pairing q b d Φ p) = (∫ p, pairing q b d (nearTest ε Φ) p) +
      (∫ p, pairing q b d (offTest ε Φ) p) := by
  rw [pairing_split hΦ q b d ε]
  exact integral_add
    (pairing_integrable hq hb hd (nearTest_smooth hΦ ε) (nearTest_compact hc ε))
    (pairing_integrable hq hb hd (offTest_smooth hΦ ε) (offTest_compact hc ε))

/-- Uniform smallness near the axis and the separate fixed-cutoff
limit give the full tested residual limit. Every integral is finite. -/
theorem pairing_tendsto_zero_of_cutoffs {q d : ℕ → Point → ℝ} {b : ℕ → Point → LiftSpace}
    (hq : ∀ n, Continuous (q n)) (hb : ∀ n, Continuous (b n)) (hd : ∀ n, Continuous (d n))
    {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) {C : ℝ}
    (hnear : ∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |∫ p, pairing (q n) (b n) (d n) (nearTest ε Φ) p| ≤ C * ε ^ 2)
    (hoff : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => ∫ p, pairing (q n) (b n) (d n) (offTest ε Φ) p) atTop (𝓝 0)) :
    (∀ n, Integrable (pairing (q n) (b n) (d n) Φ) volume) ∧
      Tendsto (fun n => ∫ p, pairing (q n) (b n) (d n) Φ p) atTop (𝓝 0) := by
  refine ⟨fun n => pairing_integrable (hq n) (hb n) (hd n) hΦ hc, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ζ hζ
  have hscale := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul C
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hscale
  obtain ⟨j, hj⟩ := (hscale.eventually (eventually_lt_nhds (half_pos hζ))).exists
  let ε : ℝ := 1 / ((j : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity : 0 < (j : ℝ) + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hsmall : C * ε ^ 2 < ζ / 2 := hj
  have hOff : ∀ᶠ n in atTop,
      |∫ p, pairing (q n) (b n) (d n) (offTest ε Φ) p| < ζ / 2 := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
      (hoff ε hε).eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hζ))
  filter_upwards [hnear, hOff] with n hn ho
  rw [dist_zero_right, Real.norm_eq_abs, integral_pairing_split (hq n) (hb n) (hd n) hΦ hc ε]
  exact (abs_add_le _ _).trans_lt (by linarith [hn ε hε hε1])

end Mettapedia.FluidDynamics.NavierStokes.CIVAxisRemoval
