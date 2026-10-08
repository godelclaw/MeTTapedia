/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly
import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates

/-!
# Logarithmic Wilson fluctuations on the rooted integration fiber

Each independent co-tree variable is expressed in the exact logarithmic
SU(2) chart. The section preserves the ordered coarse-link products for every
retained field. Its probability law is the original reduced Wilson law,
with the original coarse density as normalizer.

Relative to Euclidean volume on the product of logarithmic balls, the
negative log density is beta times the actual plaquette action minus the
logarithm of the normalized product Haar Jacobian. No Gaussian replacement
is involved in this measure identity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open scoped BigOperators ENNReal Classical
open MeasureTheory Set
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField
open SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonDyadicGeometry

abbrev LogField (n : ℕ) := CoTreeLink n → Vector

def expField (n : ℕ) (A : LogField n) : Field n := fun l => expChart (A l)

/-- The actual rooted representative in logarithmic co-tree coordinates. -/
def sectionConfig (n : ℕ) (c : CoarseConfig n) (A : LogField n) : FineConfig n :=
  sectionField n c (expField n A)

@[simp] theorem block_sectionConfig (n : ℕ) (c : CoarseConfig n) (A : LogField n) :
    blockField (sectionConfig n c A)=c := block_sectionField n c _

@[fun_prop] theorem continuous_expField (n : ℕ) : Continuous (expField n) := by
  apply continuous_pi
  intro l
  exact continuous_expChart.comp (continuous_apply l)

@[fun_prop] theorem continuous_sectionConfig (n : ℕ) (c : CoarseConfig n) : Continuous (sectionConfig n c) :=
  (continuous_sectionField n c).comp (continuous_expField n)

def action (n : ℕ) (c : CoarseConfig n) (A : LogField n) : ℝ :=
  SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (sectionConfig n c A)

/-- Negative log density relative to product Euclidean volume. -/
def hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) (A : LogField n) : ℝ :=
  β*action n c A-Real.log (productJacobian A)

/-- The logarithmic law retains the full Wilson weight and its exact normalizer. -/
def law (n : ℕ) (β : ℝ) (c : CoarseConfig n) : Measure (LogField n) :=
  (Measure.pi (fun _ : CoTreeLink n => logHaar)).withDensity (fun A =>
    ENNReal.ofReal (fineDensity n β (sectionConfig n c A)/coarseDensity n β c))

theorem measurePreserving_expField (n : ℕ) :
    MeasurePreserving (expField n) (Measure.pi (fun _ => logHaar)) (volume : Measure (Field n)) :=
  measurePreserving_pi_expChart (CoTreeLink n)

/-- Exponentiating the logarithmic field gives precisely the reduced Wilson law. -/
theorem map_expField_law (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    (law n β c).map (expField n)=reducedLaw n β c := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (continuous_expField n).measurable hs,law,
    withDensity_apply _ ((continuous_expField n).measurable hs),reducedLaw_eq,
    withDensity_apply _ hs]
  exact (measurePreserving_expField n).setLIntegral_comp_preimage hs
    (show Measurable (fun v : Field n => ENNReal.ofReal
      (fineDensity n β (sectionField n c v)/coarseDensity n β c)) by fun_prop)

instance law_probability (n : ℕ) (β : ℝ) (c : CoarseConfig n) : IsProbabilityMeasure (law n β c) where
  measure_univ := by
    have h := congrArg (fun μ : Measure (Field n) => μ Set.univ) (map_expField_law n β c)
    simpa only [Measure.map_apply (continuous_expField n).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ] using h

theorem exp_neg_hamiltonian {n : ℕ} (β : ℝ) (c : CoarseConfig n) {A : LogField n}
    (hA : A∈logDomain (CoTreeLink n)) :
    Real.exp (-hamiltonian n β c A)=fineDensity n β (sectionConfig n c A)*productJacobian A := by
  rw [hamiltonian,neg_sub,Real.exp_sub,Real.exp_log (productJacobian_pos hA)]
  have he : fineDensity n β (sectionConfig n c A)=Real.exp (-β*action n c A) :=
    reducedWeight_eq_exp_action n β c (expField n A)
  rw [he]
  simp only [neg_mul,Real.exp_neg,div_eq_mul_inv,mul_comm]

/-- The logarithmic Jacobian and the original conditional normalizer are explicit. -/
theorem law_eq_hamiltonian (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    law n β c=(volume.restrict (logDomain (CoTreeLink n))).withDensity
      (fun A => ENNReal.ofReal (Real.exp (-hamiltonian n β c A)/coarseDensity n β c)) := by
  rw [law,pi_logHaar_eq,←withDensity_mul]
  · apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_ball))] with A hA
    simp only [Pi.mul_apply]
    rw [exp_neg_hamiltonian β c hA,ENNReal.ofReal_div_of_pos (coarseDensity_pos n β c),
      ENNReal.ofReal_div_of_pos (coarseDensity_pos n β c),
      ENNReal.ofReal_mul (fineDensity_pos n β (sectionConfig n c A)).le]
    rw [←mul_div_assoc,mul_comm (ENNReal.ofReal (productJacobian A))]
  · unfold productJacobian
    fun_prop
  · fun_prop

theorem integral_law (n : ℕ) (β : ℝ) (c : CoarseConfig n) (F : C(Field n,ℝ)) :
    (∫ A, F (expField n A) ∂law n β c)=∫ v,F v ∂reducedLaw n β c := by
  rw [←map_expField_law n β c]
  exact (integral_map (continuous_expField n).measurable.aemeasurable
    F.continuous.aestronglyMeasurable).symm

end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField
