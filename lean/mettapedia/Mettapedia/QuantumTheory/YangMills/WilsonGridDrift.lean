import Mettapedia.Analysis.LogarithmicShell
import Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Period drift on paired Fourier grids

For the singular quartic symbol, compare sides `n` and `bn` at fixed
dilation. The coefficient uses all nonzero integer labels in the cutoff
ball, with the angular trace of the ordered colour products. An arbitrary
off-shell longitudinal column is allowed. The same limit holds after
adding a compactly supported symbol of order at worst `-3`.

Identifying the remainder of a particular lattice Hessian with such a
symbol and controlling the changes of background are separate steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Metric
open Mettapedia.Analysis.LatticeQuadrature Mettapedia.ProbabilityTheory.Spherical
namespace Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift

lemma area_four : (area (Fin 4)).real Set.univ = 2 * Real.pi ^ 2 := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (show 0 ≤ Real.pi ^ 2 / 2 by positivity)]
  ring

lemma integral_angular (f : Angular) :
    (∫ u, f u ∂area (Fin 4)) = 2 * Real.pi ^ 2 * mean (Fin 4) f := by
  change _ = _ * ((∫ u, f u ∂area (Fin 4)) / (area (Fin 4)).real Set.univ)
  rw [area_four, mul_div_cancel₀ _ (by positivity)]

lemma integrated_symbol (x : Fin 4 → Vector3) (E : Background (Fin 3)) :
    (∫ u, integrand (fun i => adj (x i)) E u ∂area (Fin 4)) / (2 * Real.pi) ^ 4 =
      -(11 / (3 * Real.pi ^ 2)) * action x := by
  rw [integral_angular, mul_div_right_comm, logarithm, CouplingDrift.oneLoopCoefficient]
  ring

/-- Scaled integer frequencies correspond to `p = 2π k/n`. The residual
`G` is in the same Fourier units as the critical term. -/
def gridCoefficient (x : Fin 4 → Vector3) (E : Background (Fin 3))
    (a : ℝ) (G : Space (Fin 4) → ℝ) (n : ℕ) :=
  meshSum n (cutoff (integrand (fun i => adj (x i)) E) a + G) / (2 * Real.pi) ^ 4

theorem grid_difference (x : Fin 4 → Vector3) (E : Background (Fin 3))
    {a : ℝ} (ha : 0 < a) {G : Space (Fin 4) → ℝ} (hG : Admissible G)
    (hc : ∀ᵐ p, ContinuousAt G p) {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n => gridCoefficient x E a G (b * n) - gridCoefficient x E a G n) atTop
      (𝓝 (-(11 / (3 * Real.pi ^ 2)) * action x * Real.log b)) := by
  have ht := (tendsto_mesh_difference (integrand (fun i => adj (x i)) E)
    hG hc ha hb).div_const ((2 * Real.pi) ^ 4)
  simp only [gridCoefficient, ← sub_div]
  rw [← integrated_symbol x E, div_mul_eq_mul_div]
  exact ht

theorem homogeneous_difference (x : Fin 4 → Vector3) (E : Background (Fin 3))
    {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n => gridCoefficient x E a 0 (b * n) - gridCoefficient x E a 0 n) atTop
      (𝓝 (-(11 / (3 * Real.pi ^ 2)) * action x * Real.log b)) := by
  refine grid_difference x E ha ⟨rfl, 0, 0, le_rfl, ?_⟩ ?_ hb
  · simp
  · exact .of_forall fun _ => continuousAt_const

/-- The noncommuting two-colour probe has quartic action 2 at unit
amplitudes. The normalized difference is eventually strictly negative. -/
theorem doubling_probe (E : Background (Fin 3))
    {a : ℝ} (ha : 0 < a) {G : Space (Fin 4) → ℝ} (hG : Admissible G)
    (hc : ∀ᵐ p, ContinuousAt G p) :
    ∀ᶠ n in atTop, (gridCoefficient (probe 1 1) E a G (2 * n) -
      gridCoefficient (probe 1 1) E a G n) / 2 ∈ Set.Ioo (-0.2576 : ℝ) (-0.2575) := by
  have ht := (grid_difference (probe 1 1) E ha hG hc (b := 2) (by decide)).div_const 2
  apply ht.eventually
  have he : -(11 / (3 * Real.pi ^ 2)) * action (probe 1 1) * Real.log (↑(2 : ℕ)) / 2 =
      -(4 * (2 : ℝ) ^ 2 * CouplingDrift.oneLoopCoefficient * Real.log 2) := by
    rw [action_probe, Nat.cast_ofNat, CouplingDrift.oneLoopCoefficient]
    ring
  obtain ⟨hl, hu⟩ := CouplingDrift.su2_blockStepDrift_bounds
  rw [he]
  exact Ioo_mem_nhds (neg_lt_neg hu) (neg_lt_neg hl)

end Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift
