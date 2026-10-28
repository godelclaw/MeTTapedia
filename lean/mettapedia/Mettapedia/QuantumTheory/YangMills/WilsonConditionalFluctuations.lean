import Mettapedia.ProbabilityTheory.CompactGibbsLocalization
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCenter

/-!
# Normalized local fluctuations of the Wilson conditional chart

The actual conditional Hamiltonian includes the normalized averaged SU(2)
kernel and the logarithmic Haar Jacobian. Around its actual stationary
minimum, selected root-coordinate fluctuations have a positive quadratic
exponential moment with entropy proportional to the number of selected
roots. Constants precede volume and retained fields.

The domain is the declared regular product chart. These are centered
coordinate sources, not the physical curvature sources of a full generated
measure. The source minimum shift and the sourced chart-complement ledger
are separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set MeasureTheory
open scoped Classical Topology ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalFluctuations
open Mettapedia.ProbabilityTheory CompactGibbsLocalization
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates SU2WilsonAveragedRooted
open SU2WilsonAveragedBlock SU2WilsonBlockPilot
open SU2WilsonAveragedFixedRoot WilsonConditionalKinetic WilsonConditionalCenter

def fluctuationRate : ℝ := centerGap / 8
def fluctuationEntropy : ℝ := 36 * centerWeightMass / centerGap

lemma fluctuationRate_pos : 0 < fluctuationRate := div_pos centerGap_pos (by norm_num)
lemma fluctuationEntropy_pos : 0 < fluctuationEntropy :=
  div_pos (mul_pos (by norm_num) centerWeightMass_pos) centerGap_pos

lemma calibratedRadius_lt_smoothRadius : calibratedRadius < 1/66 := by
  have hp : 4 ≤ Real.pi^2 := by nlinarith only [Real.two_le_pi]
  have hk : kineticRate 4 ≤ 1 := by
    unfold kineticRate
    apply (div_le_iff₀ (by positivity : 0 < Real.pi^2*(65536+32/(4:ℝ)))).mpr
    norm_num at *
    nlinarith only [hp]
  calc
    calibratedRadius ≤ kineticRate 4/(36*16777216) := min_le_right _ _
    _ ≤ 1/(36*16777216) := div_le_div_of_nonneg_right hk (by norm_num)
    _ < 1/66 := by norm_num

/-- At the explicit center threshold, the actual regular-chart conditional
law has local centered quadratic sources. The positive rate and entropy
constant are independent of the volume, retained field and parameter `p`.
The threshold may depend on `p`.
-/
theorem exists_centered_quadratic_sources (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : centerThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i))) - 1‖ ≤ p / Real.sqrt β) :
    ∃ b : Tangent n,
      (∀ i, ‖b i‖ ≤ centerConstant * (p / Real.sqrt β)) ∧
      (∀ i, ‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (hamiltonian n β α V) b = 0 ∧
      IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) b ∧
      ∀ (T : Finset (RootIndex n)) (ε : ℝ), 0 ≤ ε → ε ≤ fluctuationRate →
        Real.log (∫ A in Metric.closedBall 0 calibratedRadius,
          Real.exp (-hamiltonian n β α V A + (ε*β) * ∑ i ∈ T, ‖A i-b i‖^2)) -
        Real.log (∫ A in Metric.closedBall 0 calibratedRadius,
          Real.exp (-hamiltonian n β α V A)) ≤
          fluctuationEntropy * ε * (T.card : ℝ) := by
  obtain ⟨b,hb,hb2,hstat,hmin⟩ := exists_interior_center p hp hβ hα4 hα8 n V hV
  refine ⟨b,hb,hb2,hstat,hmin,?_⟩
  intro T ε hε hεrate
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith only [hβ1]
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hbnorm : ‖b‖ ≤ calibratedRadius :=
    (pi_norm_le_iff_of_nonneg calibratedRadius_pos.le).mpr
      (fun i => (hb2 i).trans (by linarith only [calibratedRadius_pos]))
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66 : ℝ)) :
      ContDiffAt ℝ 2 (hamiltonian n β α V) A :=
    contDiffAt_hamiltonian n β α V A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr centerRate_pos.le) dist_nonneg
  have hu : ε*β ≤ (β*centerGap/2)/4 := by
    have h := mul_le_mul_of_nonneg_right hεrate hβ0.le
    dsimp only [fluctuationRate] at h
    nlinarith only [h]
  have h := block_log_source_le calibratedRadius_pos calibratedRadius_lt_smoothRadius
    (hamiltonian n β α V) hH b hbnorm hstat (weight n) hs hs1
    (fun o => by simp only [weight,dist_self,mul_zero,Real.exp_zero])
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) (centerWeight_mass_le n)
    (fun o A hA v => hamiltonian_weighted_hessian n hα4 hα8 hp hβ1 hlarge V A v
      (fun i => (norm_le_pi_norm A i).trans hA) hV o)
    T (mul_nonneg hε hβ0.le) hu
  norm_num only [Fintype.card_fin] at h
  convert! h using 1
  unfold fluctuationEntropy
  field_simp [hβ0.ne',centerGap_pos.ne']
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalFluctuations
