/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelForceRemainder
import Mettapedia.QuantumTheory.YangMills.WilsonCollarNormalization

/-!
# Selected-root sources under the first generated regional Wilson law

Integrating the older Haar variables commutes with fixing current roots.
The surviving weight is the actual first generated Wilson density times
the next normalized kernel. The selected-root source retains the cost of
the retained curvature, prescribed pins, and chosen centers.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset MeasureTheory
open scoped Classical Topology Quaternion ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegionalTail

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonCoordinates (Vector expChart quaternion quaternion_one quaternion_mul quaternion_expChart
  scalar_eq_quaternion_re imaginaryL norm_imaginaryL_le imaginaryL_apply orderedExpWord
  contDiff_orderedExpWord norm_iteratedFDeriv_orderedExpWord realCLM realCLM_apply norm_realCLM_le chartBall)
open StrongCouplingCrossing (Plaquette)
open WilsonDyadicGeometry (doubleIndex gaugeAct)
open WilsonBlockGauge (referenceLift potential_mul_le)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction)
open SU2WilsonAssembly.ScaleTwo.TreeGauge.ReflectionSource (potential_inv)
open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig coarseDensity_eq_noise_reference)
open SU2WilsonAveragedBlock (Field wilsonDensity wilsonDensity_pos coarseDensity density)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight)
open SU2WilsonAveragedLaplace (linkCount exp_neg_historyCost)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos)
open SU2WilsonAveragedKernel (rho rho_pos)
open WilsonRegionalMinimum (currentWeight currentWeight_pos)
open WilsonKernelForceRemainder (coarsestRoots)
open WilsonBlockElimination (normalizedLaw normalizedLaw_eq_tilted_log isProbabilityMeasure_normalizedLaw)
open WilsonHistoryCollarConcentration (pinnedLaw pinnedLaw_probability selectedPotential
  continuous_selectedPotential curvedNoiseSourceRate curvedNoiseSourceRate_pos curvedShellBudget
  pinned_curved_local_exponential_moment pinned_curved_local_exponential_moment_under_site_tilt)
open WilsonHistoryLocalConfinement (upperCostFactor)
open WilsonCollarNormalization (chartEvent chartTail measurableSet_chartEvent
  chart_failure_pattern_of_exponential_moment chart_compl_le_of_singletons)
open Mettapedia.ProbabilityTheory.ConditionalMoments (measurePreserving_tilted_measurable
  fiberLogPartition fiberMarginal measurePreserving_fiberMarginal tilted_add_const integral_cond_mul)

private def pinnedReference {ι : Type*} (P : Finset ι) (z : ι → SU2) (i : ι) : Measure SU2 :=
  if i ∈ P then Measure.dirac (z i) else volume

private instance pinnedReference_probability {ι : Type*} (P : Finset ι) (z : ι → SU2) (i : ι) :
    IsProbabilityMeasure (pinnedReference P z i) := by
  unfold pinnedReference
  split_ifs <;> infer_instance

/-- The first generated regional law on current roots, with the specified
roots pinned and all other current roots integrated over Haar. -/
def currentLaw (n : ℕ) (β α : ℝ) (V : Field n) (P : Finset (RootIndex n)) (z : RootConfig n) :
    Measure (RootConfig n) :=
  normalizedLaw (Measure.pi (pinnedReference P z))
    (currentWeight n (α*β) (wilsonDensity (doubleIndex n) β) V)

instance currentLaw_probability (n : ℕ) (β α : ℝ) (V : Field n)
    (P : Finset (RootIndex n)) (z : RootConfig n) : IsProbabilityMeasure (currentLaw n β α V P z) :=
  isProbabilityMeasure_normalizedLaw _ _ (currentWeight_pos n _ _ (wilsonDensity_pos _ _) V)

private theorem integral_older_weight (n : ℕ) (β α : ℝ) (V : Field n) (u : RootConfig n) :
    let A := wilsonDensity (doubleIndex n) β
    let s := α*β
    let K := (rho s (1:ℍ) 1)^linkCount n 1
    (∫ v : RootConfig (doubleIndex n), fixedWeight n 1 β α V (Sum.elim u v)) =
      currentWeight n s A V u / K := by
  intro A s K
  let U := rootedSection n V u
  let X := rootedSection (doubleIndex n) (referenceLift V)
  have hA : ∀ g Y, A (gaugeAct g Y) = A Y :=
    fun g Y => SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g Y
  have h := coarseDensity_eq_noise_reference (doubleIndex n) s A hA U (referenceLift V)
  change coarseDensity (doubleIndex n) s A U =
    ∫ v, A (X v)*density (doubleIndex n) s (U,X v) at h
  change _ = (coarseDensity (doubleIndex n) s A U*density n s (V,U))/K
  rw [h, ← integral_mul_const, ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ (fun v => ?_)
  dsimp only [fixedWeight, fixedCost, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
  rw [exp_neg_historyCost]
  change A (X v)*(density (doubleIndex n) s (U,X v)*density n s (V,U))/K = _
  ring

/-- Integrating the older Haar variables with a fixed current exterior
produces the exact pinned first-generated law. The complete aligned
vacuum cancels as a constant of the normalized marginal. -/
theorem measurePreserving_currentLaw (n : ℕ) (β α : ℝ) (V : Field n)
    (P : Finset (RootIndex n)) (z : RootConfig n) :
    MeasurePreserving (fun w : NoiseConfig n 1 => fun i => w (coarsestRoots n 1 i))
      (pinnedLaw n 1 β α V (P.map (coarsestRoots n 1)) (Sum.elim z 1))
      (currentLaw n β α V P z) := by
  let A := wilsonDensity (doubleIndex n) β
  let s := α*β
  let K := (rho s (1:ℍ) 1)^linkCount n 1
  let ν := Measure.pi (pinnedReference P z)
  let μ := (volume : Measure (RootConfig (doubleIndex n)))
  let ν' := Measure.pi (pinnedReference (P.map (coarsestRoots n 1)) (Sum.elim z 1))
  let W := currentWeight n s A V
  let Ψ := MeasurableEquiv.sumPiEquivProdPi (fun _ : RootIndex n ⊕ RootIndex (doubleIndex n) => SU2)
  let H (p : RootConfig n × RootConfig (doubleIndex n)) :=
    -fixedCost n 1 β α V (Sum.elim p.1 p.2)
  have hk : 0 < K := pow_pos (rho_pos _ _ _) _
  have hw := currentWeight_pos n s A (wilsonDensity_pos _ _) V
  have hH : Continuous H := by
    apply (fixedCost n 1 β α V).continuous.neg.comp
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  have hpinL (i : RootIndex n) :
      pinnedReference (P.map (coarsestRoots n 1)) (Sum.elim z 1) (.inl i) = pinnedReference P z i := by
    have hmem : (Sum.inl i : NoiseIndex n 1) ∈ P.map (coarsestRoots n 1) ↔ i ∈ P := by
      change coarsestRoots n 1 i ∈ P.map (coarsestRoots n 1) ↔ i ∈ P
      exact mem_map' (coarsestRoots n 1)
    simp only [pinnedReference, hmem, Sum.elim_inl]
    split_ifs <;> rfl
  have hpinR (i : RootIndex (doubleIndex n)) :
      pinnedReference (P.map (coarsestRoots n 1)) (Sum.elim z 1) (.inr i) = volume := by
    have hmem : (Sum.inr i : NoiseIndex n 1) ∉ P.map (coarsestRoots n 1) := by
      rintro h
      obtain ⟨k,_,hk⟩ := mem_map.mp h
      change (Sum.inl k : RootIndex n ⊕ RootIndex (doubleIndex n)) = Sum.inr i at hk
      cases hk
    simp only [pinnedReference, hmem, ite_false]
  have hbase : MeasurePreserving Ψ ν' (ν.prod μ) := by
    have h := measurePreserving_sumPiEquivProdPi
      (X := fun _ : RootIndex n ⊕ RootIndex (doubleIndex n) => SU2)
      (pinnedReference (P.map (coarsestRoots n 1)) (Sum.elim z 1))
    simp_rw [hpinL, hpinR] at h
    rw [← MeasureTheory.volume_pi] at h
    exact h
  have hsource : pinnedLaw n 1 β α V (P.map (coarsestRoots n 1)) (Sum.elim z 1) =
      ν'.tilted (H ∘ Ψ) := by
    change normalizedLaw ν' (fixedWeight n 1 β α V) = _
    rw [normalizedLaw_eq_tilted_log ν' _ (fixedWeight_pos n 1 β α V)]
    apply congrArg ν'.tilted
    funext w
    change Real.log (Real.exp (-fixedCost n 1 β α V w)) =
      -fixedCost n 1 β α V (Sum.elim (fun i => w (.inl i)) (fun i => w (.inr i)))
    rw [Real.log_exp]
    congr 1
  have htarget : fiberMarginal ν μ H = currentLaw n β α V P z := by
    have hi (u : RootConfig n) : fiberLogPartition μ H u = Real.log (W u) + -Real.log K := by
      unfold fiberLogPartition
      change Real.log (∫ v : RootConfig (doubleIndex n), fixedWeight n 1 β α V (Sum.elim u v)) = _
      rw [integral_older_weight, Real.log_div (hw u).ne' hk.ne', sub_eq_add_neg]
    unfold fiberMarginal
    change ν.tilted (fiberLogPartition μ H) = normalizedLaw ν W
    rw [funext hi, tilted_add_const, normalizedLaw_eq_tilted_log ν W hw]
  rw [hsource, ← htarget]
  exact (measurePreserving_fiberMarginal ν μ H hH).comp
    (measurePreserving_tilted_measurable hbase H hH.measurable)

/-- The selected-root exponential source under the actual full law at
fixed retained field and fixed current exterior. -/
theorem currentLaw_exponential_moment (n : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β*plaquetteAction p V ≤ uV)
    (P : Finset (RootIndex n)) (z : RootConfig n) (hpin : ∀ i ∈ P, β*potential (z i) ≤ uP)
    (T : Finset (RootIndex n)) :
    (∫ u, Real.exp (β*curvedNoiseSourceRate α 1*selectedPotential T u) ∂currentLaw n β α V P z) ≤
      Real.exp ((2*curvedShellBudget α 1 uV uP+1)*T.card) := by
  let P' := P.map (coarsestRoots n 1)
  let T' := T.map (coarsestRoots n 1)
  let z' : NoiseConfig n 1 := Sum.elim z 1
  have hz (i : NoiseIndex n 1) (hi : i ∈ P') : β*potential (z' i) ≤ uP := by
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    exact hpin v hv
  have h := pinned_curved_local_exponential_moment hα 1 hβ huV huP n V hV P' z' hz T'
  have hp := measurePreserving_currentLaw n β α V P z
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by fun_prop)]
  simpa only [P', T', selectedPotential, sum_map, card_map] using h

/-- The sum of the selected potentials relative to specified group centers. -/
def centeredPotential {n : ℕ} (T : Finset (RootIndex n)) (c u : RootConfig n) : ℝ :=
  ∑ i ∈ T, potential (u i*(c i)⁻¹)

private theorem continuous_centeredPotential {n : ℕ} (T : Finset (RootIndex n)) (c : RootConfig n) :
    Continuous (centeredPotential T c) := by
  unfold centeredPotential
  apply continuous_finsetSum
  intro i _
  have hp : Continuous (fun u : RootConfig n => u i * (c i)⁻¹) := (continuous_apply i).mul continuous_const
  exact potential.continuous.comp hp

/-- Recentring the full-law source costs the chosen centers' local
potential. This estimate has no regular-chart conditioning. -/
theorem currentLaw_centered_exponential_moment (n : ℕ) {α β uV uP uC : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β*plaquetteAction p V ≤ uV)
    (P : Finset (RootIndex n)) (z : RootConfig n) (hpin : ∀ i ∈ P, β*potential (z i) ≤ uP)
    (T : Finset (RootIndex n)) (c : RootConfig n) (hc : ∀ i ∈ T, β*potential (c i) ≤ uC) :
    let σ := curvedNoiseSourceRate α 1
    let τ := β*σ/2
    let H := 2*curvedShellBudget α 1 uV uP+1+σ*uC
    (∫ u, Real.exp (τ*centeredPotential T c u) ∂currentLaw n β α V P z) ≤ Real.exp (H*T.card) := by
  intro σ τ H
  let μ := currentLaw n β α V P z
  have hσ : 0 < σ := curvedNoiseSourceRate_pos hα 1
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hpoint (u : RootConfig n) :
      τ*centeredPotential T c u ≤ β*σ*selectedPotential T u+σ*uC*T.card := by
    have ht : centeredPotential T c u ≤ 2*(selectedPotential T u+selectedPotential T c) := by
      unfold centeredPotential selectedPotential
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum (fun i _ => by
        simpa only [potential_inv] using potential_mul_le (u i) (c i)⁻¹)
    have hu : β*selectedPotential T c ≤ uC*T.card := by
      unfold selectedPotential
      rw [mul_sum]
      simpa only [sum_const, nsmul_eq_mul, mul_comm uC] using sum_le_sum hc
    have hl := mul_le_mul_of_nonneg_left ht hτ
    have hh := mul_le_mul_of_nonneg_left hu hσ.le
    dsimp only [τ] at hl ⊢
    nlinarith only [hl, hh]
  have hL : Continuous (fun u : RootConfig n => Real.exp (τ*centeredPotential T c u)) :=
    (continuous_const.mul (continuous_centeredPotential T c)).rexp
  have hR : Continuous (fun u : RootConfig n => Real.exp (β*σ*selectedPotential T u+σ*uC*T.card)) := by
    fun_prop
  have h := integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hL)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hR)
    (fun u => Real.exp_le_exp.mpr (hpoint u))
  simp_rw [Real.exp_add] at h
  rw [integral_mul_const] at h
  refine h.trans ((mul_le_mul_of_nonneg_right
    (currentLaw_exponential_moment n hα hβ huV huP V hV P z hpin T) (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  dsimp only [H]
  ring

/-- The joint price for a selected pattern under the exact normalized
first-generated law. The threshold includes the curvature, pin and
center debits of the full-Haar source bound. -/
theorem currentLaw_centered_failure_pattern (n : ℕ) {α β uV uP uC : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β*plaquetteAction p V ≤ uV)
    (P : Finset (RootIndex n)) (z : RootConfig n) (hpin : ∀ i ∈ P, β*potential (z i) ≤ uP)
    (T : Finset (RootIndex n)) (c : RootConfig n) (hc : ∀ i ∈ T, β*potential (c i) ≤ uC)
    (δ : ℝ) :
    let σ := curvedNoiseSourceRate α 1
    let τ := β*σ/2
    let H := 2*curvedShellBudget α 1 uV uP+1+σ*uC
    (currentLaw n β α V P z).real {u | ∀ i ∈ T, δ ≤ potential (u i*(c i)⁻¹)} ≤
      Real.exp ((H-τ*δ)*T.card) := by
  intro σ τ H
  let μ := currentLaw n β α V P z
  have hτ : 0 ≤ τ := by
    dsimp only [τ, σ]
    exact div_nonneg (mul_nonneg hβ.le (curvedNoiseSourceRate_pos hα 1).le) (by norm_num)
  have hsub : {u : RootConfig n | ∀ i ∈ T, δ ≤ potential (u i*(c i)⁻¹)} ⊆
      {u | δ*T.card ≤ centeredPotential T c u} := by
    intro u hu
    change ∀ i ∈ T, δ ≤ potential (u i*(c i)⁻¹) at hu
    change δ*(T.card : ℝ) ≤ centeredPotential T c u
    simpa only [centeredPotential, sum_const, nsmul_eq_mul, mul_comm δ] using sum_le_sum hu
  apply (measureReal_mono (μ:=μ) hsub).trans
  have hI : Integrable (fun u => Real.exp (τ*centeredPotential T c u)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      (continuous_const.mul (continuous_centeredPotential T c)).rexp
  have h := _root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (δ*T.card) hτ hI
  unfold _root_.ProbabilityTheory.mgf at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (currentLaw_centered_exponential_moment n hα hβ huV huP V hV P z hpin T c hc)
    (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

/-- The actual normalized full history tilted only on the selected
current roots. Older coordinates still use their full Haar integrals. -/
def currentTiltedHistory (n : ℕ) (β α t : ℝ) (V : Field n)
    (P : Finset (RootIndex n)) (z : RootConfig n) (T : Finset (RootIndex n)) (c : RootConfig n) :
    Measure (NoiseConfig n 1) :=
  (pinnedLaw n 1 β α V (P.map (coarsestRoots n 1)) (Sum.elim z 1)).tilted
    (fun w => β*t*centeredPotential T c (fun i => w (coarsestRoots n 1 i)))

instance currentTiltedHistory_probability (n : ℕ) (β α t : ℝ) (V : Field n)
    (P : Finset (RootIndex n)) (z : RootConfig n) (T : Finset (RootIndex n)) (c : RootConfig n) :
    IsProbabilityMeasure (currentTiltedHistory n β α t V P z T c) := by
  have h : Continuous (fun w : NoiseConfig n 1 => β*t*centeredPotential T c
      (fun i => w (coarsestRoots n 1 i))) :=
    continuous_const.mul ((continuous_centeredPotential T c).comp (continuous_pi fun _ => continuous_apply _))
  exact isProbabilityMeasure_tilted (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ h.rexp)

/-- The full history, with a centered source on any set of current roots,
retains a selected-root moment for both current and older roots. All
normalization is under the tilted law with the actual pinned exterior. -/
theorem pinnedHistory_exponential_moment_under_currentTilt (n : ℕ) {α β uV uP uC t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (huC : 0 ≤ uC)
    (ht : 0 ≤ t) (htσ : t ≤ curvedNoiseSourceRate α 1/4)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β*plaquetteAction p V ≤ uV)
    (P : Finset (RootIndex n)) (z : RootConfig n) (hpin : ∀ i ∈ P, β*potential (z i) ≤ uP)
    (T : Finset (RootIndex n)) (c : RootConfig n) (hc : ∀ i ∈ T, β*potential (c i) ≤ uC)
    (S : Finset (NoiseIndex n 1)) :
    let U := uP+(8*Real.log 2+2*t*uC)/upperCostFactor α
    (∫ w, Real.exp (β*curvedNoiseSourceRate α 1*selectedPotential S w)
      ∂currentTiltedHistory n β α t V P z T c) ≤
      Real.exp ((2*curvedShellBudget α 1 uV U+1)*S.card) := by
  intro U
  let k := coarsestRoots n 1
  let T' := T.map k
  let c' : NoiseConfig n 1 := Sum.elim c 1
  let Q (i : NoiseIndex n 1) : C(SU2, ℝ) :=
    if i ∈ T' then ⟨fun v => β*t*potential (v*(c' i)⁻¹), by
      have hp : Continuous (fun v : SU2 => v * (c' i)⁻¹) := continuous_id.mul continuous_const
      have h := (potential.continuous.comp hp).const_mul (β*t)
      exact h⟩ else 0
  have hσ := curvedNoiseSourceRate_pos hα 1
  have hc' (i : NoiseIndex n 1) (hi : i ∈ T') : β*potential (c' i) ≤ uC := by
    obtain ⟨o,ho,rfl⟩ := mem_map.mp hi
    exact hc o ho
  have hQ (i : NoiseIndex n 1) (v : SU2) : 0 ≤ Q i v := by
    by_cases hi : i ∈ T'
    · simpa only [Q, ite_eq_left hi, ContinuousMap.coe_mk] using
        mul_nonneg (mul_nonneg hβ.le ht) (potential_bounds (v*(c' i)⁻¹)).1
    · simp [Q,hi]
  have hQ' (i : NoiseIndex n 1) (v : SU2) :
      Q i v ≤ (β*curvedNoiseSourceRate α 1/2)*potential v+2*t*uC := by
    by_cases hi : i ∈ T'
    · have hp : potential (v*(c' i)⁻¹) ≤ 2*(potential v+potential (c' i)) := by
        simpa only [potential_inv] using potential_mul_le v (c' i)⁻¹
      have h1 := mul_le_mul_of_nonneg_left hp (mul_nonneg hβ.le ht)
      have h2 := mul_le_mul_of_nonneg_right (show 2*t ≤ curvedNoiseSourceRate α 1/2 by linarith)
        (mul_nonneg hβ.le (potential_bounds v).1)
      have h3 := mul_le_mul_of_nonneg_left (hc' i hi) (show 0 ≤ 2*t by positivity)
      simp only [Q, ite_eq_left hi, ContinuousMap.coe_mk]
      linarith only [h1,h2,h3]
    · simp only [Q, ite_eq_right hi, ContinuousMap.zero_apply]
      exact add_nonneg (mul_nonneg (by positivity) (potential_bounds v).1) (by positivity)
  have hpin' (i : NoiseIndex n 1) (hi : i ∈ P.map k) : β*potential (Sum.elim z 1 i) ≤ uP := by
    obtain ⟨o,ho,rfl⟩ := mem_map.mp hi
    exact hpin o ho
  have hsource : (fun w : NoiseConfig n 1 => ∑ i, Q i (w i)) =
      fun w => β*t*centeredPotential T c (fun i => w (coarsestRoots n 1 i)) := by
    funext w
    have hq (i : NoiseIndex n 1) :
        Q i (w i) = if i ∈ T' then β*t*potential (w i*(c' i)⁻¹) else 0 := by
      by_cases hi : i ∈ T' <;> simp [Q,hi]
    simp_rw [hq]
    rw [← sum_filter, show univ.filter (· ∈ T') = T' by ext i; simp, show T' = T.map k by rfl,
      sum_map, centeredPotential, mul_sum]
    rfl
  have h := pinned_curved_local_exponential_moment_under_site_tilt hα 1 hβ huV huP
    (show 0 ≤ 2*t*uC by positivity) n V hV (P.map k) (Sum.elim z 1) hpin' Q hQ hQ' S
  dsimp only at h
  rw [hsource] at h
  exact h

/-- The same bound on the actual first-generated marginal retains the
complete normalization of its centered source. -/
theorem currentLaw_exponential_moment_under_centeredTilt (n : ℕ) {α β uV uP uC t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (huC : 0 ≤ uC)
    (ht : 0 ≤ t) (htσ : t ≤ curvedNoiseSourceRate α 1/4)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β*plaquetteAction p V ≤ uV)
    (P : Finset (RootIndex n)) (z : RootConfig n) (hpin : ∀ i ∈ P, β*potential (z i) ≤ uP)
    (T : Finset (RootIndex n)) (c : RootConfig n) (hc : ∀ i ∈ T, β*potential (c i) ≤ uC)
    (S : Finset (RootIndex n)) :
    let μ := (currentLaw n β α V P z).tilted (fun u => β*t*centeredPotential T c u)
    let U := uP+(8*Real.log 2+2*t*uC)/upperCostFactor α
    (∫ u, Real.exp (β*curvedNoiseSourceRate α 1*selectedPotential S u) ∂μ) ≤
      Real.exp ((2*curvedShellBudget α 1 uV U+1)*S.card) := by
  intro μ U
  let Ψ (u : RootConfig n) := β*t*centeredPotential T c u
  have hΨ : Continuous Ψ := continuous_const.mul (continuous_centeredPotential T c)
  have h := pinnedHistory_exponential_moment_under_currentTilt n hα hβ huV huP huC ht htσ
    V hV P z hpin T c hc (S.map (coarsestRoots n 1))
  have hp := measurePreserving_tilted_measurable (measurePreserving_currentLaw n β α V P z) Ψ hΨ.measurable
  change (∫ u, Real.exp (β*curvedNoiseSourceRate α 1*selectedPotential S u) ∂(currentLaw n β α V P z).tilted Ψ) ≤ _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by fun_prop)]
  simpa only [currentTiltedHistory, selectedPotential, sum_map, card_map, U, Ψ, Function.comp_def] using h

section TiltedChart

variable (n : ℕ) {α β uV uP uC t : ℝ}
variable (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (huC : 0 ≤ uC)
variable (ht : 0 ≤ t) (htσ : t ≤ curvedNoiseSourceRate α 1/4)
variable (V : Field n) (hV : ∀ p : Plaquette 4 n, β*plaquetteAction p V ≤ uV)
variable (P : Finset (RootIndex n)) (z : RootConfig n) (hpin : ∀ i ∈ P, β*potential (z i) ≤ uP)
variable (T : Finset (RootIndex n)) (c : RootConfig n) (hc : ∀ i ∈ T, β*potential (c i) ≤ uC)
variable {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)

include hα hβ huV huP huC ht htσ hV hpin hc hr hrπ

/-- A specified chart-failure pattern in either level of the history
costs one tail factor per root under the same full centered source tilt. -/
theorem pinnedHistory_chart_failure_pattern_under_currentTilt (S : Finset (NoiseIndex n 1)) :
    let U := uP+(8*Real.log 2+2*t*uC)/upperCostFactor α
    (currentTiltedHistory n β α t V P z T c).real {w | ∀ i ∈ S, w i ∉ chartBall r} ≤
      (chartTail α β 1 uV U r)^S.card := by
  intro U
  exact chart_failure_pattern_of_exponential_moment _ S
    (mul_nonneg hβ.le (curvedNoiseSourceRate_pos hα 1).le) hr hrπ
    (pinnedHistory_exponential_moment_under_currentTilt n hα hβ huV huP huC ht htσ V hV P z hpin T c hc S)

/-- A finite cavity and its collar can be put in the chart with a cost
proportional to the selected set, independent of the tilt support size. -/
theorem pinnedHistory_chart_compl_le_under_currentTilt (D : Finset (NoiseIndex n 1)) :
    let U := uP+(8*Real.log 2+2*t*uC)/upperCostFactor α
    (currentTiltedHistory n β α t V P z T c).real (chartEvent D r)ᶜ ≤ D.card*chartTail α β 1 uV U r := by
  intro U
  apply chart_compl_le_of_singletons (currentTiltedHistory n β α t V P z T c) D r
  intro i _
  simpa only [mem_singleton, forall_eq, card_singleton, pow_one] using
    pinnedHistory_chart_failure_pattern_under_currentTilt n hα hβ huV huP huC ht htσ V hV P z hpin T c hc hr hrπ {i}

/-- The discarded local chart complement has a quantitative cost for any
bounded measurable mark. The regular term uses its actual probability. -/
theorem pinnedHistory_integral_sub_chart_cond_le_under_currentTilt (D : Finset (NoiseIndex n 1))
    (F : NoiseConfig n 1 → ℝ) (hF : Measurable F) {M : ℝ} (hM : ∀ w, ‖F w‖ ≤ M) :
    let μ := currentTiltedHistory n β α t V P z T c
    let U := uP+(8*Real.log 2+2*t*uC)/upperCostFactor α
    let A := chartEvent D r
    |(∫ w, F w ∂μ)-μ.real A*(∫ w, F w ∂_root_.ProbabilityTheory.cond μ A)| ≤
      D.card*chartTail α β 1 uV U r*M := by
  intro μ U A
  have hA : MeasurableSet A := measurableSet_chartEvent D hrπ
  have hFI : Integrable F μ := (integrable_const M).mono' hF.aestronglyMeasurable (ae_of_all _ hM)
  have hM0 : 0 ≤ M := (norm_nonneg (F 1)).trans (hM 1)
  rw [integral_cond_mul hA F, ← Real.norm_eq_abs]
  exact (norm_integral_sub_setIntegral_le (ae_of_all _ hM) hA hFI).trans
    (mul_le_mul_of_nonneg_right
      (pinnedHistory_chart_compl_le_under_currentTilt n hα hβ huV huP huC ht htσ V hV P z hpin T c hc hr hrπ D) hM0)

end TiltedChart

private def rootPotential (c : SU2) (x : Vector) : ℝ := potential (expChart x * c⁻¹)

private theorem rootPotential_eq_word (c : SU2) :
    rootPotential c = (fun x => 1 - realCLM (orderedExpWord [(imaginaryL,c⁻¹)] x)) := by
  funext x
  simp only [rootPotential, SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_eq_quaternion_re,
    quaternion_mul, quaternion_expChart, realCLM_apply, orderedExpWord, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, imaginaryL_apply]

private theorem contDiff_rootPotential (c : SU2) : ContDiff ℝ ω (rootPotential c) := by
  rw [rootPotential_eq_word]
  exact contDiff_const.sub (realCLM.contDiff.comp (contDiff_orderedExpWord _))

private theorem norm_rootPotential_hessian (c : SU2) (x : Vector) :
    ‖iteratedFDeriv ℝ 2 (rootPotential c) x‖ ≤ Real.exp ‖x‖ := by
  let w : Vector → ℍ := orderedExpWord [(imaginaryL,c⁻¹)]
  let g := realCLM ∘ w
  have hw : ContDiff ℝ ω w := contDiff_orderedExpWord _
  have hg : ContDiffAt ℝ 2 g x :=
    ((realCLM.contDiff.comp hw).of_le (by simp)).contDiffAt
  have hc : ContDiffAt ℝ 2 (fun _ : Vector => (1:ℝ)) x := contDiffAt_const
  rw [rootPotential_eq_word, show (fun y => 1 - realCLM (orderedExpWord [(imaginaryL,c⁻¹)] y)) =
    (fun _ : Vector => (1:ℝ)) - g from rfl, iteratedFDeriv_sub_apply hc hg,
    iteratedFDeriv_const_of_ne (by norm_num : (2:ℕ) ≠ 0)]
  simp only [Pi.zero_apply, zero_sub, norm_neg]
  have hn : ‖iteratedFDeriv ℝ 2 w x‖ ≤ Real.exp ‖x‖ := by
    have h := norm_iteratedFDeriv_orderedExpWord [(imaginaryL,c⁻¹)]
      (fun l hl => by simpa only [List.mem_singleton.mp hl] using norm_imaginaryL_le) x 2
    simpa only [w, List.length_singleton, Nat.cast_one, one_mul, one_pow] using h
  exact (realCLM.norm_iteratedFDeriv_comp_left hw.contDiffAt (by simp : (2:ℕ∞ω)≤ω)).trans
    ((mul_le_mul norm_realCLM_le hn (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- The same centered root source in logarithmic coordinates. -/
def centeredChartPotential {ι : Type*} [Fintype ι] (T : Finset ι) (b x : ι → Vector) : ℝ :=
  ∑ i ∈ T, rootPotential (expChart (b i)) (x i)

theorem contDiff_centeredChartPotential {ι : Type*} [Fintype ι] (T : Finset ι) (b : ι → Vector) :
    ContDiff ℝ ω (centeredChartPotential T b) := by
  unfold centeredChartPotential
  exact ContDiff.sum (fun i _ => (contDiff_rootPotential (expChart (b i))).comp
    (ContinuousLinearMap.proj i : (ι → Vector) →L[ℝ] Vector).contDiff)

/-- Each centered potential vanishes at its reference field, so the
source has zero first derivative there, for every selected set. -/
theorem fderiv_centeredChartPotential_eq_zero {ι : Type*} [Fintype ι] (T : Finset ι) (b : ι → Vector) :
    fderiv ℝ (centeredChartPotential T b) b = 0 := by
  have h1 : potential (1:SU2) = 0 := by
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_eq_quaternion_re, quaternion_one]
    simp
  have h : IsLocalMin (centeredChartPotential T b) b := Filter.Eventually.of_forall (fun x => by
    unfold centeredChartPotential
    apply sum_le_sum
    intro i _
    simp only [rootPotential, mul_inv_cancel, h1]
    exact (potential_bounds _).1)
  exact h.fderiv_eq_zero

/-- The mixed Hessian of the source couples only the two directions at
the same selected root. -/
theorem abs_centeredChartPotential_mixed_hessian_le {ι : Type*} [Fintype ι] (T : Finset ι)
    (b x v w : ι → Vector) {R : ℝ} (hR : ∀ i ∈ T, ‖x i‖ ≤ R) :
    |fderiv ℝ (fderiv ℝ (centeredChartPotential T b)) x v w| ≤
      Real.exp R * ∑ i ∈ T, ‖v i‖ * ‖w i‖ := by
  let f (i : ι) := rootPotential (expChart (b i))
  let L (i : ι) : (ι → Vector) →L[ℝ] Vector := ContinuousLinearMap.proj i
  have hf (i : ι) : ContDiff ℝ 2 (f i) := (contDiff_rootPotential _).of_le (by simp)
  have he : fderiv ℝ (fderiv ℝ (centeredChartPotential T b)) x v w =
      ∑ i ∈ T, iteratedFDeriv ℝ 2 (f i ∘ L i) x ![v,w] := by
    have h := iteratedFDeriv_fun_sum_apply (x := x)
      (fun i (_ : i ∈ T) => ((hf i).comp (L i).contDiff).contDiffAt)
    have h' := congrArg (fun U : (ι → Vector) [×2]→L[ℝ] ℝ => U ![v,w]) h
    change fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ T, (f i ∘ L i) y)) x v w = _
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, _root_.sum_apply] using h'
  rw [he, mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [(L i).iteratedFDeriv_comp_right (hf i) x (by norm_num : (2:ℕ∞ω)≤2)]
  change |iteratedFDeriv ℝ 2 (f i) (x i) (fun k => L i (![v,w] k))| ≤ _
  have hv : (fun k : Fin 2 => L i (![v,w] k)) = ![v i,w i] := by
    funext k
    fin_cases k <;> rfl
  rw [hv, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 (f i) (x i)).le_opNorm _).trans ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_le_mul_of_nonneg_right ((norm_rootPotential_hessian _ _).trans (Real.exp_le_exp.mpr (hR i hi)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The diagonal price uses only the mass on the selected coordinates. -/
theorem abs_centeredChartPotential_hessian_le {ι : Type*} [Fintype ι] (T : Finset ι)
    (b x v : ι → Vector) {R : ℝ} (hR : ∀ i ∈ T, ‖x i‖ ≤ R) :
    |fderiv ℝ (fderiv ℝ (centeredChartPotential T b)) x v v| ≤
      Real.exp R * ∑ i ∈ T, ‖v i‖^2 := by
  simpa only [pow_two] using abs_centeredChartPotential_mixed_hessian_le T b x v v hR

theorem centeredTilt_hessian {ι : Type*} [Fintype ι] (T : Finset ι) (b x v w : ι → Vector)
    (H : (ι → Vector) → ℝ) (hH : ContDiffAt ℝ 2 H x) (τ : ℝ) :
    fderiv ℝ (fderiv ℝ (H - τ • centeredChartPotential T b)) x v w =
      fderiv ℝ (fderiv ℝ H) x v w -
        τ * fderiv ℝ (fderiv ℝ (centeredChartPotential T b)) x v w := by
  have hE : ContDiffAt ℝ 2 (centeredChartPotential T b) x :=
    ((contDiff_centeredChartPotential T b).of_le (by simp)).contDiffAt
  have h := iteratedFDeriv_sub_apply hH (hE.const_smul τ)
  rw [iteratedFDeriv_const_smul_apply' (a := τ) hE] at h
  have h' := congrArg (fun U : (ι → Vector) [×2]→L[ℝ] ℝ => U ![v,w]) h
  change fderiv ℝ (fderiv ℝ (H - (fun y => τ * centeredChartPotential T b y))) x v w = _
  simpa only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h'

/-- A tilted smooth local law keeps the same stationary center. At each
point a positive lower Hessian bound loses at most the local source price. -/
theorem centeredTilt_reserve {ι : Type*} [Fintype ι] (T : Finset ι) (b x v : ι → Vector)
    (H : (ι → Vector) → ℝ) (hb : DifferentiableAt ℝ H b)
    (hH : ContDiffAt ℝ 2 H x) {τ γ R : ℝ} (hτ : 0 ≤ τ)
    (hR : ∀ i ∈ T, ‖x i‖ ≤ R)
    (hgap : γ * (∑ i, ‖v i‖^2) ≤ fderiv ℝ (fderiv ℝ H) x v v) :
    let H' := H - τ • centeredChartPotential T b
    fderiv ℝ H' b = fderiv ℝ H b ∧
      (γ - τ * Real.exp R) * (∑ i, ‖v i‖^2) ≤ fderiv ℝ (fderiv ℝ H') x v v := by
  intro H'
  have hE := contDiff_centeredChartPotential T b
  constructor
  · dsimp only [H']
    rw [fderiv_sub hb (hE.differentiable (by simp) |>.differentiableAt.const_smul τ),
      fderiv_const_smul (hE.differentiable (by simp) |>.differentiableAt), fderiv_centeredChartPotential_eq_zero,
      smul_zero, sub_zero]
  · have h := (abs_le.mp (abs_centeredChartPotential_hessian_le T b x v hR)).2
    have hs : (∑ i ∈ T, ‖v i‖^2) ≤ ∑ i, ‖v i‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hl := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _))) hτ
    dsimp only [H']
    rw [centeredTilt_hessian T b x v v H hH]
    linarith only [hgap, hl]

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegionalTail
