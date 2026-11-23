/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLines
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse

/-!
# Confinement for a stack of normalized averaged Wilson kernels

The relative output potential is bounded by twice the soft mismatch
plus twice the input alignment defect. The rooted path incidences
turn the latter term into half of the selected older potential.
Summing the exact normalized logarithms over the stack leaves fixed
coefficients for all intermediate layers and explicit end terms.
On a region of intermediate roots, the exact conditional law keeps only
the incident collar. The bare action is constant on that fiber, and
comparison of two product Haar partitions bounds its exponential source.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Finset MeasureTheory Set
open scoped Classical InnerProductSpace Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernelStack

open StrongCouplingCrossing (Link)
open WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel SU2WilsonAveragedRooted
open SU2WilsonAveragedLines (selectedMeanSupport selected_mean_alignment_defect_le)
open SU2WilsonBlockIntegration (potential potential_bounds)
open WilsonHistoryCollarConcentration (selectedPotential)

/-- Two-unit-vector estimate for the actual soft gap, including zero means. -/
theorem potential_le_soft_gap (C V : SU2) (M : ℍ) (hM : ‖M‖ ≤ 1) :
    potential (V * C⁻¹) ≤ 2 * (‖M‖ - pairing V M) + 2 * (1 - pairing C M) := by
  let a := quaternion V
  let b := quaternion C
  have hp : potential (V * C⁻¹) = 1 - ⟪a, b⟫_ℝ := by
    rw [real_inner_comm]
    change potential (V * C⁻¹) = 1 - pairing C (quaternion V)
    rw [pairing_quaternion]
    ring
  have hsum : pairing V M + pairing C M ≤ ‖a + b‖ * ‖M‖ := by
    change ⟪a,M⟫_ℝ + ⟪b,M⟫_ℝ ≤ _
    rw [← inner_add_left]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hw := norm_add_sq_real a b
  have ha : ‖a‖ = 1 := norm_quaternion V
  have hb : ‖b‖ = 1 := norm_quaternion C
  rw [ha, hb] at hw
  rw [hp]
  by_cases hsmall : ‖a + b‖ ≤ 1
  · have h := mul_nonneg (sub_nonneg.mpr hsmall) (norm_nonneg M)
    nlinarith only [hsum, h, sq_nonneg ‖a + b‖, hw]
  · have h := mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr (le_of_not_ge hsmall))
    nlinarith only [hsum, h, sq_nonneg (‖a + b‖ - 2), hw]

private lemma alignment_defect_upper (C V : SU2) (M : ℍ) (hM : ‖M‖ ≤ 1) :
    1 - pairing V M ≤ 2 * potential (V * C⁻¹) + 2 * (1 - pairing C M) := by
  let a := quaternion V
  let b := quaternion C
  have hp : potential (V * C⁻¹) = 1 - ⟪a, b⟫_ℝ := by
    rw [real_inner_comm]
    change potential (V * C⁻¹) = 1 - pairing C (quaternion V)
    rw [pairing_quaternion]
    ring
  have hs := norm_add_sq_real (b - a) (b - M)
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at hs
  have ha : ‖a‖ = 1 := norm_quaternion V
  have hb : ‖b‖ = 1 := norm_quaternion C
  rw [ha, hb] at hs
  rw [hp]
  change 1 - ⟪a,M⟫_ℝ ≤ 2 * (1 - ⟪a,b⟫_ℝ) + 2 * (1 - ⟪b,M⟫_ℝ)
  rw [real_inner_comm a b] at hs
  have hm := pow_le_pow_left₀ (norm_nonneg _) hM 2
  nlinarith only [hs, hm, sq_nonneg ‖b - a + (b - M)‖]

open SU2WilsonAveragedHessian (radialZ radialMean hasDerivAt_log_radialZ)
open SU2WilsonAveragedNormalizer (relativeKernelCost_eq radialRemainder)
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)

/-- The exact relative logarithm is at most the unit-center alignment
cost. The normalizer uses its actual center even if that center is zero. -/
private theorem relative_kernel_cost_le_alignment {s : ℝ} (hs : 0 ≤ s)
    (M : ℍ) (hM : ‖M‖ ≤ 1) (V : SU2) :
    relativeKernelCost s M V ≤ s * (1 - pairing V M) := by
  have hmono : MonotoneOn (fun r => Real.log (radialZ s r)) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun r _ => (hasDerivAt_log_radialZ s r).continuousAt.continuousWithinAt)
      (fun r _ => (hasDerivAt_log_radialZ s r).hasDerivWithinAt)
    intro r hr
    exact mul_nonneg hs (radialMean_nonneg hs (interior_subset hr).1)
  have hl := hmono ⟨norm_nonneg M, hM⟩ (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hM
  rw [relativeKernelCost_eq]
  unfold radialRemainder
  nlinarith only [hl]

/-- The selected rows of one exact normalized kernel have a local
two-sided bound in the relative potentials of their two layers. -/
theorem selected_kernel_cost_bounds {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (C V : Field n) (u : RootConfig n) (T : Finset (Link 4 n)) :
    let p := selectedPotential T (fun l => V l * (C l)⁻¹)
    let q := selectedPotential (selectedMeanSupport T) u
    let K := ∑ l ∈ T, relativeKernelCost s (mean (rootedSection n C u) l) (V l)
    (s/2)*p - (s/4)*q ≤ K ∧ K ≤ 2*s*p + (s/2)*q := by
  let U := rootedSection n C u
  let Δ (l : Link 4 n) := 1 - pairing (C l) (mean U l)
  have hΔ := selected_mean_alignment_defect_le C u T
  change (∑ l ∈ T, Δ l) ≤ _ at hΔ
  have hd := mul_le_mul_of_nonneg_left hΔ hs
  have hlo (l : Link 4 n) :
      (s/2)*potential (V l * (C l)⁻¹) - s*Δ l ≤ relativeKernelCost s (mean U l) (V l) := by
    have h := mul_le_mul_of_nonneg_left
      (potential_le_soft_gap (C l) (V l) (mean U l) (norm_mean_le U l)) (by positivity : 0 ≤ s/2)
    have hk := relativeKernelCost_ge hs (norm_mean_le U l) (V l)
    dsimp only [Δ]
    linarith only [h, hk]
  have hhi (l : Link 4 n) :
      relativeKernelCost s (mean U l) (V l) ≤ 2*s*potential (V l * (C l)⁻¹) + 2*s*Δ l := by
    have h := mul_le_mul_of_nonneg_left
      (alignment_defect_upper (C l) (V l) (mean U l) (norm_mean_le U l)) hs
    have hk := relative_kernel_cost_le_alignment hs (mean U l) (norm_mean_le U l) (V l)
    dsimp only [Δ]
    linarith only [h, hk]
  have h1 := sum_le_sum (s := T) (fun l _ => hlo l)
  have h2 := sum_le_sum (s := T) (fun l _ => hhi l)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h1 h2
  dsimp only [selectedPotential] at hd ⊢
  exact ⟨by linarith only [h1, hd], by linarith only [h2, hd]⟩

open SU2WilsonAveragedLaplace
open SU2WilsonAveragedFixedRoot (fixedRootMap referenceFamily fullDistance_rootedSection)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig noisePotential noisePotential_succ)

def finestPotential (n : ℕ) : (j : ℕ) → NoiseConfig n j → ℝ
  | 0, u => ∑ i, potential (u i)
  | j+1, u => ∑ i : RootIndex (scaleIndex n (j+1)), potential (u (.inr i))

/-- Negative logarithm of the exact kernel product divided by its aligned
value. Fixing the finest field makes its Wilson factor constant. -/
def kernelCost (n j : ℕ) (s : ℝ) (V : Field n) (U : History n j) : ℝ :=
  historyCost n j s 1 (V,U) -
    s * SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j U)

theorem kernelCost_eq_log (n j : ℕ) (s : ℝ) (V : Field n) (U : History n j) :
    kernelCost n j s V U = -Real.log (historyKernel n s j (V,U)) +
      (linkCount n j : ℝ) * Real.log (rho s (1 : ℍ) 1) := by
  simp only [kernelCost, historyCost, ContinuousMap.coe_mk, one_mul]
  ring

private lemma kernelCost_zero (n : ℕ) (s : ℝ) (V : Field n) (U : History n 0) :
    kernelCost n 0 s V U = ∑ l, relativeKernelCost s (mean U l) (V l) := by
  rw [kernelCost, historyCost_zero]
  simp [jointCost, finestField, scaleIndex]

private lemma kernelCost_succ (n j : ℕ) (s : ℝ) (V : Field n) (U : History n (j+1)) :
    kernelCost n (j+1) s V U = kernelCost n j s V U.2 +
      ∑ l, relativeKernelCost s (mean U.1 l) (finestField n j U.2 l) := by
  rw [kernelCost, historyCost_succ, kernelCost]
  simp only [jointCost, one_mul, scaleIndex, finestField]
  ring

private lemma finest_relative_potential (n : ℕ) (C : Field n) :
    ∀ (j : ℕ) (u : NoiseConfig n j),
      (∑ l, potential (finestField n j (fixedRootMap n j C u) l *
        (referenceFamily n C (j+1) l)⁻¹)) = finestPotential n j u
  | 0, u => fullDistance_rootedSection n C u
  | j+1, u => fullDistance_rootedSection (scaleIndex n (j+1)) (referenceFamily n C (j+1))
      (fun i => u (.inr i))

/-- Every normalized kernel in a finite rooted stack contributes to
confinement of the intermediate layers, with explicit end potentials. -/
theorem kernel_stack_cost_bounds (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (C V : Field n) :
    ∀ (j : ℕ) (u : NoiseConfig n j),
      let top := ∑ l, potential (V l * (C l)⁻¹)
      let bottom := finestPotential n j u
      let mid := noisePotential n j u - bottom
      let K := kernelCost n j s V (fixedRootMap n j C u)
      (s/4)*mid + (s/2)*top - (s/4)*bottom ≤ K ∧
        K ≤ (5*s/2)*mid + 2*s*top + (s/2)*bottom := by
  intro j
  induction j with
  | zero =>
      intro u
      have h := selected_kernel_cost_bounds hs C V u univ
      have hq : selectedPotential (selectedMeanSupport (univ : Finset (Link 4 n))) u ≤
          finestPotential n 0 u :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (potential_bounds (u i)).1)
      have hlo := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s/4)
      have hhi := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s/2)
      dsimp only [selectedPotential] at h
      dsimp only [selectedPotential, finestPotential] at hlo hhi
      simp only [fixedRootMap, kernelCost_zero, noisePotential, finestPotential, sub_self, mul_zero,
        zero_add]
      exact ⟨by linarith only [h.1, hlo], by linarith only [h.2, hhi]⟩
  | succ j ih =>
      intro u
      let v : NoiseConfig n j := fun i => u (.inl i)
      let w : RootConfig (scaleIndex n (j+1)) := fun i => u (.inr i)
      let F := finestField n j (fixedRootMap n j C v)
      let R := referenceFamily n C (j+1)
      have h := selected_kernel_cost_bounds hs R F w univ
      have hF : (∑ l, potential (F l * (R l)⁻¹)) = finestPotential n j v :=
        finest_relative_potential n C j v
      have hq : selectedPotential (selectedMeanSupport (univ : Finset (Link 4 (scaleIndex n (j+1))))) w ≤
          finestPotential n (j+1) u :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (potential_bounds (w i)).1)
      have hlo := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s/4)
      have hhi := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s/2)
      have hi := ih v
      dsimp only [selectedPotential] at h
      dsimp only [selectedPotential] at hlo hhi
      dsimp only at hi
      rw [hF] at h
      have hc : kernelCost n (j+1) s V (fixedRootMap n (j+1) C u) =
          kernelCost n j s V (fixedRootMap n j C v) +
            ∑ l, relativeKernelCost s (mean (rootedSection (scaleIndex n (j+1)) R w) l) (F l) :=
        kernelCost_succ n j s V (fixedRootMap n (j+1) C u)
      have hn : noisePotential n (j+1) u = noisePotential n j v + finestPotential n (j+1) u :=
        noisePotential_succ n j u
      dsimp only
      rw [hc, hn, add_sub_cancel_right]
      exact ⟨by nlinarith only [hi.1, h.1, hlo], by nlinarith only [hi.2, h.2, hhi]⟩

open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight noisePotential_nonneg)
open SU2WilsonAveragedRegional
  (collarExterior collarExterior_agrees regionLaw regionLaw_collar regionWeight regionWeight_pos
    noisePotential_update_split integral_exp_coordinatePotential)
open WilsonHistoryCollarConcentration (exteriorPotential noisePotential_collarExterior)
open SU2WilsonAveragedPressure (oneLinkPartition oneLinkPartition_pos)
open SU2HaarLaplace (coordinatePotential)
open WilsonBlockElimination (normalizedLaw expectation integral_normalizedLaw partition_pos)

private lemma fixedCost_eq_action_add_kernel (n j : ℕ) (β α : ℝ) (V : Field n)
    (u : NoiseConfig n j) :
    fixedCost n j β α V u =
      β * SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
        (finestField n j (fixedRootMap n j V u)) +
      kernelCost n j (α*β) V (fixedRootMap n j V u) := by
  simp only [fixedCost, kernelCost, historyCost, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    one_mul]
  ring

/-- Compare the costs on a region of intermediate roots after using the
exact collar identity. The finest action has a common value on the fiber. -/
private lemma regional_cost_bounds (n j : ℕ) {β α : ℝ} (hs : 0 ≤ α*β) (V : Field n)
    (D : Finset (NoiseIndex n (j+1)))
    (hD : ∀ i : RootIndex (scaleIndex n (j+1)), Sum.inr i ∉ D)
    (ξ : NoiseConfig n (j+1)) (u : D → SU2) :
    let s := α*β
    let ζ := collarExterior n (j+1) D ξ
    let z := exteriorPotential n (j+1) D ξ
    let A := β * SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1+1))
      (finestField n (j+1) (fixedRootMap n (j+1) V ζ))
    let K := fixedCost n (j+1) β α V (Function.updateFinset ζ D u)
    A + (s/4)*coordinatePotential u - (s/4)*z ≤ K ∧
      K ≤ A + (5*s/2)*(coordinatePotential u + z) := by
  let ζ := collarExterior n (j+1) D ξ
  let w := Function.updateFinset ζ D u
  have hw (i : RootIndex (scaleIndex n (j+1))) : w (.inr i) = ζ (.inr i) := by
    simp only [w, Function.updateFinset, dite_eq_right (hD i)]
  have hf : finestField n (j+1) (fixedRootMap n (j+1) V w) =
      finestField n (j+1) (fixedRootMap n (j+1) V ζ) := by
    simp only [fixedRootMap, finestField]
    rw [show (fun i : RootIndex (scaleIndex n (j+1)) => w (.inr i)) =
      (fun i => ζ (.inr i)) from funext hw]
  have h1 : ∀ i ∈ D, ζ i = 1 := fun i hi => by simp [ζ, collarExterior, hi]
  have hb : Function.updateFinset ζ D (1 : D → SU2) = ζ := by
    ext i
    by_cases hi : i ∈ D
    · simp [Function.updateFinset, hi, h1 i hi]
    · simp [Function.updateFinset, hi]
  have hz := noisePotential_update_split n (j+1) D ζ (1 : D → SU2)
  rw [hb] at hz
  simp only [coordinatePotential, Pi.one_apply, SU2WilsonAssembly.Periodic.potential_one,
    sum_const_zero, zero_add] at hz
  have hN : noisePotential n (j+1) w =
      coordinatePotential u + exteriorPotential n (j+1) D ξ := by
    dsimp only [w]
    rw [noisePotential_update_split, ← hz, noisePotential_collarExterior]
  have hB : finestPotential n (j+1) w = finestPotential n (j+1) ζ := by
    simp only [finestPotential, hw]
  have hle : finestPotential n (j+1) w ≤ exteriorPotential n (j+1) D ξ := by
    have he := noisePotential_succ n j ζ
    change _ = noisePotential n j (fun i => ζ (.inl i)) + finestPotential n (j+1) ζ at he
    rw [hB, ← noisePotential_collarExterior]
    linarith only [he, noisePotential_nonneg n j (fun i => ζ (.inl i))]
  have hpos : 0 ≤ finestPotential n (j+1) w := sum_nonneg (fun i _ => (potential_bounds _).1)
  have h := kernel_stack_cost_bounds n hs V V (j+1) w
  dsimp only at h
  simp only [mul_inv_cancel, SU2WilsonAssembly.Periodic.potential_one, sum_const_zero,
    mul_zero, add_zero] at h
  dsimp only
  change _ ≤ fixedCost n (j+1) β α V w ∧ fixedCost n (j+1) β α V w ≤ _
  rw [fixedCost_eq_action_add_kernel, hf]
  let A := β * SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1+1))
    (finestField n (j+1) (fixedRootMap n (j+1) V ζ))
  let s := α*β
  let z := exteriorPotential n (j+1) D ξ
  let K := kernelCost n (j+1) s V (fixedRootMap n (j+1) V w)
  change A + (s/4)*coordinatePotential u - (s/4)*z ≤ A + K ∧
    A + K ≤ A + (5*s/2)*(coordinatePotential u + z)
  have hlo : (s/4)*(noisePotential n (j+1) w - finestPotential n (j+1) w) -
      (s/4)*finestPotential n (j+1) w ≤ K := h.1
  have hhi : K ≤ (5*s/2)*(noisePotential n (j+1) w - finestPotential n (j+1) w) +
      (s/2)*finestPotential n (j+1) w := h.2
  rw [hN] at hlo hhi
  have hls := mul_le_mul_of_nonneg_left hle (show 0 ≤ s from hs)
  have hps := mul_nonneg (show 0 ≤ s from hs) hpos
  exact ⟨by nlinarith only [hlo, hls], by nlinarith only [hhi, hps]⟩

/-- Full-Haar exponential source on any set of intermediate roots. The
kernel width is `s = α*β`; the constants and the rate `s/8` are independent
of volume and depth. The exterior collar includes prescribed roots. -/
theorem regional_conditional_source_le (n j : ℕ) {β α : ℝ} (hs : 0 < α*β) (V : Field n)
    (D : Finset (NoiseIndex n (j+1)))
    (hD : ∀ i : RootIndex (scaleIndex n (j+1)), Sum.inr i ∉ D)
    (ξ : NoiseConfig n (j+1)) :
    let s := α*β
    (∫ u, Real.exp ((s/8)*coordinatePotential u) ∂regionLaw n (j+1) β α volume V D ξ) ≤
      Real.exp (8 * Real.log 20 * D.card + (11*s/4)*exteriorPotential n (j+1) D ξ) := by
  let s := α*β
  let ζ := collarExterior n (j+1) D ξ
  let z := exteriorPotential n (j+1) D ξ
  let A := β * SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1+1))
    (finestField n (j+1) (fixedRootMap n (j+1) V ζ))
  let W := regionWeight n (j+1) β α V D ζ
  let F : C(D → SU2, ℝ) := ⟨fun u => Real.exp ((s/8)*coordinatePotential u),
    by unfold coordinatePotential; fun_prop⟩
  let μ : Measure (D → SU2) := volume
  have hW : ∀ u, 0 < W u := regionWeight_pos n (j+1) β α V D ζ
  have hZ : 0 < ∫ u, W u ∂μ := partition_pos μ W hW
  have hpot : Continuous (coordinatePotential (ι := D)) := by unfold coordinatePotential; fun_prop
  have hnum : (∫ u, W u * F u ∂μ) ≤
      Real.exp (-A + (s/4)*z) * oneLinkPartition (s/8)^D.card := by
    rw [← Fintype.card_coe D, ← integral_exp_coordinatePotential (ι := D), ← integral_const_mul]
    apply integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (W.continuous.mul F.continuous))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
        (continuous_const.mul ((continuous_const.mul hpot).rexp)))
    intro u
    change Real.exp (-fixedCost n (j+1) β α V (Function.updateFinset ζ D u)) *
      Real.exp ((s/8)*coordinatePotential u) ≤
        Real.exp (-A + (s/4)*z) * Real.exp (-(s/8)*coordinatePotential u)
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := (regional_cost_bounds n j hs.le V D hD ξ u).1
    dsimp only [s, A, z, ζ]
    nlinarith only [h]
  have hden : Real.exp (-A - (5*s/2)*z) * oneLinkPartition (5*s/2)^D.card ≤
      ∫ u, W u ∂μ := by
    rw [← Fintype.card_coe D, ← integral_exp_coordinatePotential (ι := D), ← integral_const_mul]
    apply integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
        (continuous_const.mul ((continuous_const.mul hpot).rexp)))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ W.continuous)
    intro u
    change Real.exp (-A - (5*s/2)*z) * Real.exp (-(5*s/2)*coordinatePotential u) ≤
      Real.exp (-fixedCost n (j+1) β α V (Function.updateFinset ζ D u))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := (regional_cost_bounds n j hs.le V D hD ξ u).2
    dsimp only [s, A, z, ζ]
    nlinarith only [h]
  have hs' : 0 < s := hs
  have hr : (5*s/2)/(s/8) = 20 := by field_simp [hs'.ne']; ring
  have hratio := SU2WilsonBlockIntegration.Thermal.laplace_le_ratio_pow_mul
    (show 0 < s/8 by positivity) (show s/8 ≤ 5*s/2 by linarith only [hs'])
  change oneLinkPartition (s/8) ≤ ((5*s/2)/(s/8))^8*oneLinkPartition (5*s/2) at hratio
  rw [hr] at hratio
  have hp := pow_le_pow_left₀ (oneLinkPartition_pos (s/8)).le hratio D.card
  have h20 : (20 : ℝ)^8 = Real.exp (8*Real.log 20) := by
    rw [show (8:ℝ)=((8:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [mul_pow, h20, ← Real.exp_nat_mul] at hp
  dsimp only
  rw [regionLaw_collar n (j+1) β α volume V D ξ ζ (collarExterior_agrees n (j+1) D ξ)]
  change (∫ u, F u ∂normalizedLaw μ W) ≤ Real.exp (8*Real.log 20*D.card + (11*s/4)*z)
  rw [integral_normalizedLaw μ W hW F]
  apply (div_le_iff₀ hZ).mpr
  refine hnum.trans ((mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans ?_)
  calc
    _ = Real.exp (8*Real.log 20*D.card + (11*s/4)*z) *
        (Real.exp (-A - (5*s/2)*z) * oneLinkPartition (5*s/2)^D.card) := by
      simp only [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernelStack
