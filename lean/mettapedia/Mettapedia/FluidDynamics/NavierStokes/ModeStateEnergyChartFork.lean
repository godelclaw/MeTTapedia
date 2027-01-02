module

public import Mettapedia.FluidDynamics.NavierStokes.ModeStateSobolevChartFork
public import Mathlib.Analysis.PSeries

/-!
# Energy-Style Chart Fork on the Shared Mode State

The squared amplification and its compensating inverse power cancel exactly.
The resulting energy radius is independent of the amplification exponent; it
is an inverse-square coordinate observation. The uncompensated hard threshold
retains the exponent and is discontinuous at zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia
namespace FluidDynamics
namespace NavierStokes

open Filter
open scoped Classical

section ModeStateEnergyChartFork

/-- Inverse power compensating squared polynomial amplification. -/
def energyCompensationWeight (m n : ℕ) : ℝ := 1 / (n + 1 : ℝ) ^ (2 * m + 2)

/-- The amplified expression, before proving its cancellation. -/
def amplifiedEnergyTerm (m : ℕ) (x : ModeState) (n : ℕ) : ℝ :=
  (sobolevAmplification m x n) ^ 2 * energyCompensationWeight m n

/-- The canonical compensated term has no amplification parameter. -/
def compensatedEnergyTerm (x : ModeState) (n : ℕ) : ℝ :=
  (x.coeff n) ^ 2 * inverseSquareModeWeights.weight n

def compensatedEnergyRadius (x : ModeState) : ℝ := ∑' n, compensatedEnergyTerm x n

def compensatedEnergyStatistic (x : ModeState) : ℝ := x.coeff 0 + compensatedEnergyRadius x

/-- A hard threshold of the amplified, uncompensated energy. -/
def hardEnergyThresholdRadius (m : ℕ) (x : ModeState) : ℝ :=
  if ∃ n, 1 ≤ (sobolevAmplification m x n) ^ 2 then 1 else 0

theorem energyCompensationWeight_nonneg (m n : ℕ) : 0 ≤ energyCompensationWeight m n := by
  unfold energyCompensationWeight
  positivity

/-- Algebraic cancellation of the independently supplied amplified expression. -/
theorem amplifiedEnergyTerm_eq_compensatedEnergyTerm (m : ℕ) (x : ModeState) (n : ℕ) :
    amplifiedEnergyTerm m x n = compensatedEnergyTerm x n := by
  unfold amplifiedEnergyTerm sobolevAmplification energyCompensationWeight
    compensatedEnergyTerm inverseSquareModeWeights
  have h1 : (n + 1 : ℝ) ^ (2 * m + 2) ≠ 0 := by positivity
  have h2 : (n + 1 : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

theorem amplifiedEnergy_sum_eq_compensatedRadius (m : ℕ) (x : ModeState) :
    (∑' n, amplifiedEnergyTerm m x n) = compensatedEnergyRadius x := by
  simp only [amplifiedEnergyTerm_eq_compensatedEnergyTerm, compensatedEnergyRadius]

theorem continuous_compensatedEnergyRadius : Continuous compensatedEnergyRadius :=
  (squareModeObservable inverseSquareModeWeights).continuous_value

theorem hardEnergyThresholdRadius_tailSpikeStableAt_one (m : ℕ) :
    TailSpikeStableAt (hardEnergyThresholdRadius m) 1 := by
  intro N
  have hbase : (1 : ℝ) ≤ (N + 1 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hsq : (1 : ℝ) ≤ ((N + 1 : ℝ) ^ m) ^ 2 := one_le_pow₀ hbase
  have witness : ∃ n, 1 ≤ (sobolevAmplification m (tailSpikeMode N) n) ^ 2 :=
    ⟨N, by simpa [sobolevAmplification, tailSpikeMode] using hsq⟩
  exact if_pos witness

theorem hardEnergyThresholdRadius_modeZero (m : ℕ) :
    hardEnergyThresholdRadius m modeZero = 0 := by
  simp [hardEnergyThresholdRadius, sobolevAmplification, modeZero]

theorem not_continuousAt_hardEnergyThresholdRadius_modeZero (m : ℕ) :
    ¬ ContinuousAt (hardEnergyThresholdRadius m) modeZero := by
  refine not_continuousAt_of_tailSpikeStableAt
    (hardEnergyThresholdRadius_tailSpikeStableAt_one m) ?_
  simp [hardEnergyThresholdRadius_modeZero]

theorem not_continuousAt_hardEnergyThreshold_cutoffPotential_modeZero (m : ℕ) :
    ¬ ContinuousAt
      (cutoffPotential (fun r => r) (hardEnergyThresholdRadius m) unitStatisticMode)
      modeZero := by
  exact not_continuousAt_cutoffPotential_of_tailSpikeStableAt
    (hardEnergyThresholdRadius_tailSpikeStableAt_one m)
    tendsto_unitStatisticMode_tailSpikeMode
    (by
      unfold cutoffPotential
      rw [hardEnergyThresholdRadius_modeZero]
      norm_num [unitStatisticMode, modeZero])

theorem not_continuousAt_hardEnergyThreshold_coleHopfPhi_modeZero (m : ℕ) :
    ¬ ContinuousAt
      (coleHopfPhi 1
        (cutoffPotential (fun r => r) (hardEnergyThresholdRadius m) unitStatisticMode))
      modeZero := by
  exact not_continuousAt_coleHopfPhi_of_tailSpikeStableAt
    (hardEnergyThresholdRadius_tailSpikeStableAt_one m)
    tendsto_unitStatisticMode_tailSpikeMode
    (by norm_num)
    (by
      unfold cutoffPotential
      rw [hardEnergyThresholdRadius_modeZero]
      norm_num [unitStatisticMode, modeZero])

/-! ## Coordinate formulas and truncation limits -/

def sobolevEnergyWeight (m n : ℕ) : ℝ :=
  1 / ((n + 1 : ℝ) ^ (2 * m + 2 : ℕ))

def sobolevEnergyTerm (m : ℕ) (x : ModeState) (n : ℕ) : ℝ :=
  (sobolevAmplification m x n) ^ (2 : ℕ) * sobolevEnergyWeight m n

def sobolevEnergyRadius (m : ℕ) (x : ModeState) : ℝ :=
  ∑' n, sobolevEnergyTerm m x n

def sobolevEnergyStatistic (m : ℕ) (x : ModeState) : ℝ :=
  x.coeff 0 + sobolevEnergyRadius m x

theorem summable_sobolevEnergyWeight (m : ℕ) :
    Summable (fun n : ℕ => sobolevEnergyWeight m n) := by
  have hm : 1 < 2 * m + 2 := by omega
  simpa [sobolevEnergyWeight] using
    (_root_.summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (2 * m + 2 : ℕ)) 1).2
      (Real.summable_one_div_nat_pow.mpr hm)

theorem sobolevEnergyWeight_nonneg (m n : ℕ) :
    0 ≤ sobolevEnergyWeight m n := by
  unfold sobolevEnergyWeight
  positivity

theorem continuous_sobolevEnergyTerm (m n : ℕ) :
    Continuous fun x : ModeState => sobolevEnergyTerm m x n := by
  exact ((continuous_sobolevAmplification m n).pow 2).mul
      (continuous_const : Continuous fun _ : ModeState => sobolevEnergyWeight m n)

theorem sobolevEnergyTerm_eq_inverseSquareScaled (m : ℕ) (x : ModeState) (n : ℕ) :
    sobolevEnergyTerm m x n = (x.coeff n) ^ (2 : ℕ) * inverseSquareModeWeights.weight n := by
  unfold sobolevEnergyTerm sobolevAmplification sobolevEnergyWeight inverseSquareModeWeights
  have h1 : ((n + 1 : ℝ) ^ (2 * m + 2 : ℕ)) ≠ 0 := by positivity
  have h2 : ((n + 1 : ℝ) ^ (2 : ℕ)) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

theorem norm_sobolevEnergyTerm_le_inverseSquare (m : ℕ) (x : ModeState) (n : ℕ) :
    ‖sobolevEnergyTerm m x n‖ ≤ inverseSquareModeWeights.weight n := by
  rw [sobolevEnergyTerm_eq_inverseSquareScaled]
  have hsq_nonneg : 0 ≤ (x.coeff n) ^ (2 : ℕ) := by positivity
  have hsq_le_one : (x.coeff n) ^ (2 : ℕ) ≤ 1 := by
    have hsq : (x.coeff n) ^ (2 : ℕ) ≤ (1 : ℝ) ^ (2 : ℕ) := by
      rw [sq_le_sq]
      simpa using x.abs_le_one n
    simpa using hsq
  have hw_nonneg : 0 ≤ inverseSquareModeWeights.weight n :=
    inverseSquareModeWeights.weight_nonneg n
  have hprod_nonneg :
      0 ≤ (x.coeff n) ^ (2 : ℕ) * inverseSquareModeWeights.weight n :=
    mul_nonneg hsq_nonneg hw_nonneg
  calc
    ‖(x.coeff n) ^ (2 : ℕ) * inverseSquareModeWeights.weight n‖
        = (x.coeff n) ^ (2 : ℕ) * inverseSquareModeWeights.weight n := by
            rw [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg]
    _ ≤ 1 * inverseSquareModeWeights.weight n := by
      gcongr
    _ = inverseSquareModeWeights.weight n := by ring

theorem continuous_sobolevEnergyRadius (m : ℕ) :
    Continuous (sobolevEnergyRadius m) := by
  unfold sobolevEnergyRadius
  refine continuous_tsum (fun n => continuous_sobolevEnergyTerm m n)
    inverseSquareModeWeights.summable_weight ?_
  intro n x
  exact norm_sobolevEnergyTerm_le_inverseSquare m x n

theorem continuous_sobolevEnergyStatistic (m : ℕ) :
    Continuous (sobolevEnergyStatistic m) := by
  unfold sobolevEnergyStatistic
  exact (continuous_coeffObservable 0).add (continuous_sobolevEnergyRadius m)

theorem tendsto_sobolevEnergyRadius_truncateModes (m : ℕ) (x : ModeState) :
    Tendsto (fun N => sobolevEnergyRadius m (truncateModes N x))
      Filter.atTop (nhds (sobolevEnergyRadius m x)) := by
  exact (continuous_sobolevEnergyRadius m).continuousAt.tendsto.comp
    (tendsto_truncateModes_modeState x)

theorem tendsto_sobolevEnergyStatistic_truncateModes (m : ℕ) (x : ModeState) :
    Tendsto (fun N => sobolevEnergyStatistic m (truncateModes N x))
      Filter.atTop (nhds (sobolevEnergyStatistic m x)) := by
  exact (continuous_sobolevEnergyStatistic m).continuousAt.tendsto.comp
    (tendsto_truncateModes_modeState x)

theorem continuous_sobolevEnergy_cutoffPotential
    (m : ℕ) {cutoff : ℝ → ℝ} (hcutoff : Continuous cutoff) :
    Continuous (cutoffPotential cutoff (sobolevEnergyRadius m) (sobolevEnergyStatistic m)) := by
  exact continuous_cutoffPotential hcutoff
    (continuous_sobolevEnergyRadius m) (continuous_sobolevEnergyStatistic m)

theorem continuous_sobolevEnergy_coleHopfPhi
    (m : ℕ) {ν : ℝ} {cutoff : ℝ → ℝ} (hcutoff : Continuous cutoff) :
    Continuous (coleHopfPhi ν
      (cutoffPotential cutoff (sobolevEnergyRadius m) (sobolevEnergyStatistic m))) := by
  exact continuous_cutoffColeHopfPhi hcutoff
    (continuous_sobolevEnergyRadius m) (continuous_sobolevEnergyStatistic m)

end ModeStateEnergyChartFork

end NavierStokes
end FluidDynamics
end Mettapedia
