/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryCenter

/-!
# Centered moments of the full pinned Wilson history

The cap is imposed locally. Split the pinned, positively weighted
Haar integral over a free region and its exterior. The chart event
restricts the interior Haar law and the exterior separately.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Finset Set MeasureTheory
open scoped Classical Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonCenteredHistoryMoment

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector expChart logChart logChart_expChart smallHaar smallHaar_probability
  chartBall norm_logChart_lt_of_mem_chartBall quaternion quaternion_one expChart_zero
  norm_quaternion_sub_one_sq)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedRooted (RootIndex RootConfig Tangent)
open SU2WilsonAveragedFixedRoot (fixedWeight)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos)
open SU2WilsonAveragedRegional (regionLaw regionWeight regionWeight_pos collar subset_collar card_collar_le)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedPressure (noiseMultiplicity)
open SU2WilsonAveragedEntropyLocality (sum_exp_origins)
open StrongCouplingCrossing (Plaquette linkAt holonomy exponentialVolumeBound)
open SU2WilsonAveragedSmallFieldHessian (fixedLogHamiltonian)
open WilsonHistoryLocalConfinement (curvedRegularRadius curvedHessianRate curvedHessianRate_pos
  upperCostFactor upperCostFactor_pos)
open WilsonHistoryCollarConcentration (pinnedLaw integral_pinnedLaw curvedNoiseSourceRate curvedShellBudget)
open WilsonCollarNormalization (chartEvent chartTail measurableSet_chartEvent cond_volume_chartEvent)
open WilsonBlockElimination (partition_pos normalizedLaw_eq_tilted_log)
open WilsonPinnedIntegral (pin fill integral_pin continuous_updateFinset)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonWeightedHistoryHessian (curvedRegularRadius_le weightRate weightRate_pos)
open WilsonWeightedHistoryCavity (regionCenteredPotential tiltedRegionLaw
  tiltedRegionLaw_root_moment_le_of_exterior_agreement logarithmicCavityRadius
  logarithmicCavityRadius_ge_four cavityThermalBudget cavityExteriorBudget cavity_bound_at_logarithmicRadius)
open WilsonWeightedHistoryCenter (centerDisplacementBound exists_pinned_stationary_center)
open WilsonKernelForceRemainder (coarsestRoots)
open WilsonGeneratedRegionalTail (currentTiltedHistory currentLaw centeredPotential
  measurePreserving_currentLaw pinnedHistory_integral_sub_chart_cond_le_under_currentTilt)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open Mettapedia.ProbabilityTheory.ConditionalMoments (integral_tilted_eq_ratio integral_cond_mul
  measurePreserving_tilted_measurable exponentialMoment_le_of_tiltedMean)

variable {n j : ℕ}

private def tiltedWeight (β α : ℝ) (V : Field n) (Q : C(NoiseConfig n j,ℝ)) :
    C(NoiseConfig n j,ℝ) :=
  fixedWeight n j β α V * ⟨fun w => Real.exp (Q w), Q.continuous.rexp⟩

private theorem tiltedWeight_pos (β α : ℝ) (V : Field n) (Q : C(NoiseConfig n j,ℝ))
    (w : NoiseConfig n j) : 0 < tiltedWeight β α V Q w :=
  mul_pos (fixedWeight_pos n j β α V w) (Real.exp_pos _)

private theorem continuous_pin (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) :
    Continuous (pin P ξ) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ P <;> simp only [pin, hi, ite_true, ite_false] <;> fun_prop

private theorem integral_pinnedTilt_eq_ratio (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (Q : C(NoiseConfig n j,ℝ))
    (F : NoiseConfig n j → ℝ) (hF : Measurable F) :
    (∫ w, F w ∂(pinnedLaw n j β α V P ξ).tilted Q) =
      (∫ x, tiltedWeight β α V Q (pin P ξ x)*F (pin P ξ x))/
        (∫ x, tiltedWeight β α V Q (pin P ξ x)) := by
  let W := fixedWeight n j β α V
  let Z := ∫ x, W (pin P ξ x)
  have hZ : 0 < Z :=
    partition_pos volume (W.comp ⟨pin P ξ,continuous_pin P ξ⟩)
      (fun x => fixedWeight_pos n j β α V (pin P ξ x))
  have hbase (G : NoiseConfig n j → ℝ) (hG : Measurable G) :
      (∫ w, G w ∂pinnedLaw n j β α V P ξ) = (∫ x, W (pin P ξ x)*G (pin P ξ x))/Z := by
    rw [integral_pinnedLaw n j β α V P ξ G hG]
    unfold Z
    rw [MeasureTheory.volume_pi]
    rw [integral_pin volume P ξ (fun w => W w*G w), integral_pin volume P ξ W]
  rw [integral_tilted_eq_ratio, hbase (fun x => Real.exp (Q x)*F x) (Q.continuous.measurable.exp.mul hF),
    hbase (fun x => Real.exp (Q x)) Q.continuous.measurable.exp, div_div_div_cancel_right₀ hZ.ne']
  simp only [tiltedWeight, ContinuousMap.mul_apply, ContinuousMap.coe_mk, W, mul_assoc]

private theorem integral_regionTilt_eq_ratio (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (ζ : NoiseConfig n j) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (Q : C(NoiseConfig n j,ℝ)) (F : (D → SU2) → ℝ) :
    let W := tiltedWeight β α V Q ∘ Function.updateFinset ζ D
    let ν := Measure.pi (fun _ : D => smallHaar r)
    (∫ u, F u ∂(regionLaw n j β α (smallHaar r) V D ζ).tilted
        (Q ∘ Function.updateFinset ζ D)) =
      (∫ u, W u*F u ∂ν)/(∫ u, W u ∂ν) := by
  intro W ν
  let _ := smallHaar_probability hr hrπ
  let G := regionWeight n j β α V D ζ
  have hG (u : D → SU2) : 0 < G u := regionWeight_pos n j β α V D ζ u
  have hi : Integrable (fun u => Real.exp (Real.log (G u))) ν :=
    integrable_continuous_fun _ ((G.continuous.log (fun u => (hG u).ne')).rexp)
  rw [regionLaw, normalizedLaw_eq_tilted_log _ _ hG, tilted_tilted hi, integral_tilted_eq_ratio]
  simp only [Pi.add_apply, Real.exp_add, Real.exp_log (hG _)]
  rfl

private abbrev Exterior (D : Finset (NoiseIndex n j)) :=
  {i : NoiseIndex n j // i ∉ D} → SU2

private def joinRegion (D : Finset (NoiseIndex n j)) :
    Exterior D × (D → SU2) ≃ᵐ NoiseConfig n j :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NoiseIndex n j => SU2) (· ∈ D)).symm

private theorem joinRegion_apply (D : Finset (NoiseIndex n j)) (p : Exterior D × (D → SU2)) :
    joinRegion D p = Function.updateFinset (fill D 1 p.1) D p.2 := by
  funext i
  change (if h : i ∈ D then p.2 ⟨i,h⟩ else p.1 ⟨i,h⟩) =
    Function.updateFinset (fill D 1 p.1) D p.2 i
  by_cases hi : i ∈ D <;> simp [hi, Function.updateFinset, fill]

private theorem continuous_joinRegion (D : Finset (NoiseIndex n j)) :
    Continuous (joinRegion D) := by
  apply continuous_pi
  intro i
  simp only [joinRegion_apply, Function.updateFinset, fill]
  split_ifs <;> fun_prop

private theorem measurePreserving_joinRegion (D : Finset (NoiseIndex n j)) :
    MeasurePreserving (joinRegion D)
      ((volume : Measure (Exterior D)).prod (volume : Measure (D → SU2))) volume := by
  rw [show (volume : Measure (Exterior D)) = Measure.pi (fun _ => volume) from MeasureTheory.volume_pi,
    show (volume : Measure (D → SU2)) = Measure.pi (fun _ => volume) from MeasureTheory.volume_pi,
    show (volume : Measure (NoiseConfig n j)) = Measure.pi (fun _ => volume) from MeasureTheory.volume_pi]
  have h := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : NoiseIndex n j => (volume : Measure SU2)) (· ∈ D)).symm
  rw [show (Subtype.fintype (· ∈ D) : Fintype D) = Finset.Subtype.fintype D from Subsingleton.elim _ _] at h
  exact Measure.measurePreserving_swap.trans h

/-- A uniform bound in the actual cap-Haar interior fibers bounds the
chart-event integral under the complete tilted pinned history. The
original chart-event mass multiplies the bound. -/
theorem setIntegral_chartEvent_pinned_tilt_le (β α : ℝ) (V : Field n)
    (P D L : Finset (NoiseIndex n j)) (hDP : Disjoint D P) (hDL : D ⊆ L)
    (ξ : NoiseConfig n j) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (Q F : C(NoiseConfig n j,ℝ)) (K : ℝ)
    (hlocal : ∀ ζ : NoiseConfig n j, (∀ i ∈ P, ζ i = ξ i) →
      ζ ∈ chartEvent (L \ D) r →
      (∫ u, F (Function.updateFinset ζ D u) ∂(regionLaw n j β α (smallHaar r) V D ζ).tilted
          (Q ∘ Function.updateFinset ζ D)) ≤ K) :
    let μ := (pinnedLaw n j β α V P ξ).tilted Q
    (∫ w in chartEvent L r, F w ∂μ) ≤ K*μ.real (chartEvent L r) := by
  intro μ
  let A := chartEvent L r
  let C := chartEvent (univ : Finset D) r
  let ν := (volume : Measure (D → SU2))
  let νc := Measure.pi (fun _ : D => smallHaar r)
  let O := (volume : Measure (Exterior D))
  let _ := smallHaar_probability hr hrπ
  let G (w : NoiseConfig n j) := F w-K
  let W := tiltedWeight β α V Q
  let z (x : Exterior D) := pin P ξ (fill D 1 x)
  let E := z ⁻¹' chartEvent (L \ D) r
  let U (p : Exterior D × (D → SU2)) := pin P ξ (joinRegion D p)
  have hA : MeasurableSet A := measurableSet_chartEvent L hrπ
  have hC : MeasurableSet C := measurableSet_chartEvent univ hrπ
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_tilted (integrable_continuous_fun _ Q.continuous.rexp)
  have hz : Continuous z := (continuous_pin P ξ).comp (by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ D <;> simp only [fill, hi, dite_true, dite_false] <;> fun_prop)
  have hE : MeasurableSet E := (measurableSet_chartEvent (L \ D) hrπ).preimage hz.measurable
  have hU : Continuous U := (continuous_pin P ξ).comp (continuous_joinRegion D)
  have hUeq (p : Exterior D × (D → SU2)) : U p = Function.updateFinset (z p.1) D p.2 := by
    dsimp only [U, z]
    rw [joinRegion_apply]
    funext i
    by_cases hi : i ∈ D
    · have hp : i ∉ P := fun h => Finset.disjoint_left.mp hDP hi h
      simp only [pin, Function.updateFinset, hi, hp, ite_false, dite_true]
    · simp only [pin, Function.updateFinset, hi, dite_false]
  have hsplit (p : Exterior D × (D → SU2)) : U p ∈ A ↔ p ∈ E ×ˢ C := by
    rw [hUeq]
    simp only [A, E, C, chartEvent, Set.mem_prod, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun i hi => by
        obtain ⟨hiL,hiD⟩ := mem_sdiff.mp hi
        simpa only [Function.updateFinset, dite_eq_right hiD] using h i hiL,
        fun i _ => by
          simpa only [Function.updateFinset, dite_eq_left i.property, Subtype.coe_eta] using h i (hDL i.property)⟩
    · intro ⟨hL,hD⟩ i hi
      by_cases hd : i ∈ D
      · simpa only [Function.updateFinset, dite_eq_left hd] using hD ⟨i,hd⟩ (mem_univ _)
      · simpa only [Function.updateFinset, dite_eq_right hd] using hL i (mem_sdiff.mpr ⟨hi,hd⟩)
  have hi (p : Exterior D × (D → SU2)) :
      W (U p)*A.indicator G (U p) = (E ×ˢ C).indicator (fun p => W (U p)*G (U p)) p := by
    by_cases hp : p ∈ E ×ˢ C
    · simp only [indicator_of_mem hp, indicator_of_mem ((hsplit p).mpr hp)]
    · simp only [indicator_of_notMem hp, indicator_of_notMem (fun h => hp ((hsplit p).mp h)), mul_zero]
  have hGc : Continuous G := F.continuous.sub continuous_const
  have hg : (∫ w in A, G w ∂μ) ≤ 0 := by
    rw [← integral_indicator hA, integral_pinnedTilt_eq_ratio β α V P ξ Q _ (hGc.measurable.indicator hA)]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (integral_nonneg (fun w => (tiltedWeight_pos β α V Q _).le))
    change (∫ w, W (pin P ξ w)*A.indicator G (pin P ξ w)) ≤ 0
    rw [← (measurePreserving_joinRegion D).integral_comp' (fun w => W (pin P ξ w)*A.indicator G (pin P ξ w))]
    change (∫ p, W (U p)*A.indicator G (U p) ∂O.prod ν) ≤ 0
    simp_rw [hi]
    have hIG : Integrable (fun p => W (U p)*G (U p)) (O.prod ν) :=
      integrable_continuous_fun _ ((W.continuous.comp hU).mul (hGc.comp hU))
    rw [integral_indicator (hE.prod hC), setIntegral_prod _ hIG.integrableOn]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hE] with x hx
    have hcond : _root_.ProbabilityTheory.cond ν C = νc := by
      simpa only [ν, C, νc, Finset.mem_univ, ite_true] using cond_volume_chartEvent (univ : Finset D) hrπ
    rw [← integral_cond_mul hC, hcond]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    simp only [hUeq]
    let f := Function.updateFinset (z x) D
    have hF := hlocal (z x) (fun i hi => by simp only [z, pin, ite_eq_left hi]) hx
    rw [integral_regionTilt_eq_ratio β α V D (z x) hr hrπ Q (fun u => F (f u))] at hF
    have hP : 0 < ∫ u, W (f u) ∂νc := partition_pos νc (W.comp ⟨f,continuous_updateFinset (z x) D⟩)
      (fun _ => tiltedWeight_pos β α V Q _)
    have hb := (div_le_iff₀ hP).mp hF
    change (∫ u, W (f u)*F (f u) ∂νc) ≤ K*(∫ u, W (f u) ∂νc) at hb
    change (∫ u, W (f u)*(F (f u)-K) ∂νc) ≤ 0
    simp only [mul_sub]
    rw [integral_sub, integral_mul_const, mul_comm _ K]
    · linarith only [hb]
    · exact integrable_continuous_fun _ ((W.continuous.mul F.continuous).comp (continuous_updateFinset (z x) D))
    · exact (integrable_continuous_fun _ (W.continuous.comp (continuous_updateFinset (z x) D))).mul_const _
  unfold G at hg
  rw [integral_sub, integral_const, smul_eq_mul, mul_comm _ K] at hg
  · simpa only [Measure.real, Measure.restrict_apply_univ, A] using sub_nonpos.mp hg
  · exact (integrable_continuous_fun μ F.continuous).integrableOn
  · exact (integrable_const K).integrableOn

/-- Independent rooted variables within the projected ball, with pins
kept in the exterior. -/
def freeCavity (n j : ℕ) (P : Finset (NoiseIndex n j)) (o : NoiseIndex n j) (R : ℝ) :
    Finset (NoiseIndex n j) :=
  univ.filter (fun i => i ∉ P ∧ dist (origin n j o) (origin n j i) < R)

theorem mem_freeCavity {P : Finset (NoiseIndex n j)} {o i : NoiseIndex n j} {R : ℝ} :
    i ∈ freeCavity n j P o R ↔ i ∉ P ∧ dist (origin n j o) (origin n j i) < R := by
  simp only [freeCavity, mem_filter, Finset.mem_univ, true_and]

private theorem freeCavity_disjoint (P : Finset (NoiseIndex n j)) (o : NoiseIndex n j) (R : ℝ) :
    Disjoint (freeCavity n j P o R) P :=
  Finset.disjoint_left.mpr (fun _ hi => (mem_freeCavity.mp hi).1)

/-- A volume-independent count of the logarithmic cavity and its
interacting collar, divided by the inverse coupling. -/
def chartCavityBudget (α : ℝ) (j : ℕ) : ℝ :=
  2212*Real.exp (4*weightRate α j)*
    ((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (weightRate α j))

theorem card_logarithmicCavity_collar_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (P : Finset (NoiseIndex n j)) (o : NoiseIndex n j) :
    ((collar n j (freeCavity n j P o (logarithmicCavityRadius α β j))).card:ℝ) ≤
      β*chartCavityBudget α j := by
  let η := weightRate α j
  let R := logarithmicCavityRadius α β j
  let D := freeCavity n j P o R
  have hη := weightRate_pos hα j
  have hcard : (D.card:ℝ) ≤ Real.exp (η*R)*
      ((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 η) := by
    calc
      _ = ∑ _i ∈ D, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ D, Real.exp (η*R)*Real.exp (-η*dist (origin n j o) (origin n j i)) := by
        apply sum_le_sum
        intro i hi
        rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by
          have hd := mul_le_mul_of_nonneg_left (mem_freeCavity.mp hi).2.le hη.le
          linarith only [hd])
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => Real.exp_nonneg _)).trans
          (sum_exp_origins hη n j (origin n j o))
  have hscale : η*R = 4*η+Real.log β := by
    dsimp only [R, η, logarithmicCavityRadius]
    field_simp [hη.ne']
  have hgeom : ((collar n j D).card:ℝ) ≤ 2212*(D.card:ℝ) := by exact_mod_cast card_collar_le n j D
  refine hgeom.trans ((mul_le_mul_of_nonneg_left hcard (by norm_num)).trans_eq ?_)
  rw [hscale, Real.exp_add, Real.exp_log hβ]
  change 2212*(Real.exp (4*η)*β*((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 η)) =
    β*(2212*Real.exp (4*η)*((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 η))
  ring

/-- The actual source on the full group history, with one-root centers
specified in logarithmic coordinates. -/
def centeredHistorySource (β t : ℝ) (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j) :
    C(NoiseConfig n j,ℝ) :=
  ⟨fun u => β*t*∑ i ∈ T, potential (u i*(expChart (b i))⁻¹), by
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro i _
    exact potential.continuous.comp ((continuous_apply i).mul continuous_const)⟩

private def centeredRootMark (b : HistoryTangent n j) (o : NoiseIndex n j) : C(NoiseConfig n j,ℝ) :=
  ⟨fun u => potential (u o*(expChart (b o))⁻¹), potential.continuous.comp
    ((continuous_apply o).mul continuous_const)⟩

/-- The regular contribution to the actual pinned-law root moment,
for a fixed comparison center and an arbitrary centered tilt set. -/
theorem setIntegral_centeredRootMark_le {α β t r : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (hβ : 1 ≤ β) (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728)
    (ht : 0 ≤ t) (ht' : t ≤ curvedHessianRate α j/(8*Real.exp (curvedRegularRadius α j)))
    (hr : 0 < r) (hr' : r ≤ curvedRegularRadius α j)
    (P T : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (b : HistoryTangent n j) (hb : ∀ i, ‖b i‖ ≤ r)
    (hpin : ∀ i ∈ P, ξ i = expChart (b i))
    (hstat : ∀ i ∉ P, ∀ u, fderiv ℝ (fixedLogHamiltonian n j β α V) b (Pi.single i u) = 0)
    (o : NoiseIndex n j) (ho : o ∉ P) :
    let D := freeCavity n j P o (logarithmicCavityRadius α β j)
    let μ := (pinnedLaw n j β α V P ξ).tilted (centeredHistorySource β t T b)
    let A := chartEvent (collar n j D) r
    (∫ u in A, potential (u o*(expChart (b o))⁻¹) ∂μ) ≤
      ((cavityThermalBudget α j+cavityExteriorBudget α j)/β)*μ.real A := by
  intro D μ A
  let R := logarithmicCavityRadius α β j
  let L := collar n j D
  let K := (cavityThermalBudget α j+cavityExteriorBudget α j)/β
  have hπ : r ≤ Real.pi := ((hr'.trans (curvedRegularRadius_le α j))).trans (by linarith [Real.two_le_pi])
  have hd : o ∈ D := mem_freeCavity.mpr ⟨ho, by
    rw [dist_self]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) (logarithmicCavityRadius_ge_four hα hβ j)⟩
  let oD : D := ⟨o,hd⟩
  apply setIntegral_chartEvent_pinned_tilt_le β α V P D L (freeCavity_disjoint P o R)
    (subset_collar n j D) ξ hr hπ (centeredHistorySource β t T b) (centeredRootMark b o) K
  intro ζ hζ hchart
  let z (i : NoiseIndex n j) := if i ∈ P then b i else if i ∈ L \ D then logChart (ζ i) else b i
  have hchart' (i : NoiseIndex n j) (hi : i ∈ L \ D) : ζ i ∈ chartBall r := hchart i hi
  have hz (i : NoiseIndex n j) (_ : i ∉ D) : ‖z i‖ ≤ curvedRegularRadius α j := by
    unfold z
    split_ifs with hi hi'
    · exact (hb i).trans hr'
    · exact (norm_logChart_lt_of_mem_chartBall hπ (hchart' i hi')).le.trans hr'
    · exact (hb i).trans hr'
  have hexp (i : NoiseIndex n j) (hi : i ∈ L) (hiD : i ∉ D) : ζ i = expChart (z i) := by
    by_cases hiP : i ∈ P
    · simpa only [z, ite_eq_left hiP] using (hζ i hiP).trans (hpin i hiP)
    · simp only [z, ite_eq_right hiP, ite_eq_left (mem_sdiff.mpr ⟨hi,hiD⟩)]
      obtain ⟨x,hx,he⟩ := hchart' i (mem_sdiff.mpr ⟨hi,hiD⟩)
      rw [← he, logChart_expChart ((by simpa only [Metric.mem_ball, dist_zero_right] using hx :
        ‖x‖ < r).trans_le hπ)]
  have hnear (i : NoiseIndex n j) (hi : i ∉ D) (hrange : dist (origin n j o) (origin n j i) < R) :
      z i = b i := by
    have hiP : i ∈ P := by
      by_contra hh
      exact hi (mem_freeCavity.mpr ⟨hh,hrange⟩)
    simp only [z, ite_eq_left hiP]
  have h := tiltedRegionLaw_root_moment_le_of_exterior_agreement hα hα8 hβ hthermal V hV ht ht'
    hr hr' T b D ζ z hz hexp hb oD R hnear (fun i hi => hstat i (mem_freeCavity.mp hi).1)
  rw [cavity_bound_at_logarithmicRadius hα (by linarith : 0 < β) j] at h
  have hF (u : D → SU2) :
      centeredRootMark b o (Function.updateFinset ζ D u) = potential (u oD*(expChart (b o))⁻¹) := by
    simp only [centeredRootMark, ContinuousMap.coe_mk, Function.updateFinset, dite_eq_left hd, oD]
  simp_rw [hF]
  exact h

/-- Logarithmic size of both the free comparison coordinates and the
original held coordinates. -/
def centerLogBound (α : ℝ) (j : ℕ) (θV θP : ℝ) : ℝ :=
  max θP (centerDisplacementBound α j θV θP)

private theorem potential_expChart_le_of_norm_le (a : Vector) {θ : ℝ}
    (hθ : 0 ≤ θ) (ha : ‖a‖ ≤ θ) : potential (expChart a) ≤ θ^2/2 := by
  have hc : ‖quaternion (expChart a)-1‖ ≤ ‖a‖ := by
    simpa only [expChart_zero, quaternion_one, sub_zero] using
      WilsonCycleResponse.expChart_chord_global a 0
  have hs := (sq_le_sq₀ (norm_nonneg _) hθ).mpr (hc.trans ha)
  rw [norm_quaternion_sub_one_sq] at hs
  linarith only [hs]

/-- A center chosen for the first generated history and its original
pins controls each free current root under every allowed centered
tilt. The full law is integrated. Only the displayed local exit
probability is charged in addition to the regular thermal term. -/
theorem exists_current_centered_moment_le (n : ℕ) {α β θV θP r : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α 1 ≤ β)
    (hr : 0 < r) (hr' : r ≤ curvedRegularRadius α 1)
    (hθV : 0 ≤ θV) (hθV' : θV ≤ curvedHessianRate α 1/1728)
    (hθP : 0 ≤ θP) (hθP' : θP ≤ r)
    (hmargin : centerDisplacementBound α 1 θV θP ≤ r/2)
    (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θV)
    (P : Finset (RootIndex n)) (a : Tangent n) (ha : ∀ i ∈ P, ‖a i‖ ≤ θP) :
    let z : RootConfig n := fun i => expChart (a i)
    let uV := β*θV^2/2
    let uP := β*θP^2/2
    let uC := β*(centerLogBound α 1 θV θP)^2/2
    ∃ c : RootConfig n, (∀ i, β*potential (c i) ≤ uC) ∧
      ∀ (T : Finset (RootIndex n)) {t : ℝ}, 0 ≤ t → t ≤ curvedNoiseSourceRate α 1/4 →
        t ≤ curvedHessianRate α 1/(8*Real.exp (curvedRegularRadius α 1)) →
        ∀ o ∉ P,
        let U := uP+(8*Real.log 2+2*t*uC)/upperCostFactor α
        (∫ u, potential (u o*(c o)⁻¹) ∂(currentLaw n β α V P z).tilted
            (fun u => β*t*centeredPotential T c u)) ≤
          (cavityThermalBudget α 1+cavityExteriorBudget α 1)/β +
            2*β*chartCavityBudget α 1*chartTail α β 1 uV U r := by
  intro z uV uP uC
  let k := coarsestRoots n 1
  let P' := P.map k
  let a' : HistoryTangent n 1 := Sum.elim a 0
  let ξ : NoiseConfig n 1 := Sum.elim z 1
  have hβ0 : 0 < β := by linarith
  have hrπ : r ≤ Real.pi := (hr'.trans (curvedRegularRadius_le α 1)).trans (by linarith [Real.two_le_pi])
  have ha' (i : NoiseIndex n 1) (hi : i ∉ P'ᶜ) : ‖a' i‖ ≤ θP := by
    have hp : i ∈ P' := by simpa only [Finset.mem_compl, not_not] using hi
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hp
    exact ha l hl
  obtain ⟨b,hkeep,hfree,hball,hstat⟩ := exists_pinned_stationary_center n 1 hα hα8 hβ hthermal hr hr'
    hθV hθV' hθP hθP' hmargin V hV P'ᶜ a' ha'
  have hξ (i : NoiseIndex n 1) (hi : i ∈ P') : ξ i = expChart (b i) := by
    rw [hkeep i (by simpa only [Finset.mem_compl, not_not] using hi)]
    obtain ⟨l,_,rfl⟩ := mem_map.mp hi
    rfl
  have hlog (i : NoiseIndex n 1) : ‖b i‖ ≤ centerLogBound α 1 θV θP := by
    by_cases hi : i ∈ P'
    · have h : i ∉ P'ᶜ := by simpa only [Finset.mem_compl, not_not] using hi
      exact ((hkeep i h).symm ▸ ha' i h).trans (le_max_left _ _)
    · exact (hfree i (Finset.mem_compl.mpr hi)).trans (le_max_right _ _)
  let c (i : RootIndex n) := expChart (b (k i))
  have hc (i : RootIndex n) : β*potential (c i) ≤ uC := by
    exact (mul_le_mul_of_nonneg_left (potential_expChart_le_of_norm_le _
      ((norm_nonneg _).trans (hlog (k i))) (hlog (k i))) hβ0.le).trans_eq (by
        dsimp only [uC]; ring)
  refine ⟨c,hc, ?_⟩
  intro T t ht htσ htγ o ho U
  let T' := T.map k
  let o' := k o
  let R := logarithmicCavityRadius α β 1
  let D := freeCavity n 1 P' o' R
  let L := collar n 1 D
  let K := (cavityThermalBudget α 1+cavityExteriorBudget α 1)/β
  let F := centeredRootMark b o'
  let μ := currentTiltedHistory n β α t V P z T c
  have ho' : o' ∉ P' := by
    intro ho'
    obtain ⟨l,hl,he⟩ := mem_map.mp ho'
    exact ho ((k.injective he) ▸ hl)
  have hQ : (centeredHistorySource β t T' b : NoiseConfig n 1 → ℝ) =
      (fun u => β*t*centeredPotential T c (fun i => u (k i))) := by
    funext u
    simp only [centeredHistorySource, ContinuousMap.coe_mk, T', sum_map, centeredPotential, c]
  have hreg := setIntegral_centeredRootMark_le hα hα8 hβ hthermal V (fun p => (hV p).trans hθV')
    ht htγ hr hr' P' T' ξ b hball hξ (fun i hi => hstat i (Finset.mem_compl.mpr hi)) o' ho'
  dsimp only at hreg
  rw [hQ] at hreg
  change (∫ u in chartEvent L r, F u ∂μ) ≤ K*μ.real (chartEvent L r) at hreg
  have hV' (p : Plaquette 4 n) : β*plaquetteAction p V ≤ uV := by
    have hs := (sq_le_sq₀ (norm_nonneg _) hθV).mpr (hV p)
    rw [norm_quaternion_sub_one_sq] at hs
    have h := mul_le_mul_of_nonneg_left hs hβ0.le
    rw [plaquetteAction_apply]
    dsimp only [uV]
    nlinarith only [h]
  have hz' (i : RootIndex n) (hi : i ∈ P) : β*potential (z i) ≤ uP :=
    (mul_le_mul_of_nonneg_left (potential_expChart_le_of_norm_le _ hθP (ha i hi)) hβ0.le).trans_eq
      (by dsimp only [uP]; ring)
  have hF (w : NoiseConfig n 1) : ‖F w‖ ≤ 2 := by
    change ‖potential (w o'*(expChart (b o'))⁻¹)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (potential_bounds _).1]
    exact (potential_bounds _).2
  have hE := pinnedHistory_integral_sub_chart_cond_le_under_currentTilt n hα hβ0
    (by dsimp only [uV]; positivity) (by dsimp only [uP]; positivity) (by dsimp only [uC]; positivity)
    ht htσ V hV' P z hz' T c (fun i _ => hc i) hr hrπ L F F.continuous.measurable hF
  dsimp only at hE
  change |(∫ u, F u ∂μ)-μ.real (chartEvent L r)*
      (∫ u, F u ∂_root_.ProbabilityTheory.cond μ (chartEvent L r))| ≤
      (L.card:ℝ)*chartTail α β 1 uV U r*2 at hE
  have hA : MeasurableSet (chartEvent L r) := measurableSet_chartEvent L hrπ
  rw [integral_cond_mul hA F] at hE
  have hμ : μ.real (chartEvent L r) ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := μ) (Set.subset_univ (chartEvent L r))
  have hK : 0 ≤ K := by
    dsimp only [K, cavityThermalBudget, cavityExteriorBudget, exponentialVolumeBound]
    positivity [curvedHessianRate_pos hα 1]
  have hcount : (L.card:ℝ) ≤ β*chartCavityBudget α 1 :=
    card_logarithmicCavity_collar_le hα hβ0 P' o'
  have hreg' := hreg.trans (mul_le_of_le_one_right hK hμ)
  have hwhole : (∫ u, F u ∂μ) ≤ K+2*β*chartCavityBudget α 1*chartTail α β 1 uV U r := by
    have htail : (L.card:ℝ)*chartTail α β 1 uV U r*2 ≤
        (β*chartCavityBudget α 1)*chartTail α β 1 uV U r*2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)) (by norm_num)
    calc
      _ ≤ (∫ u in chartEvent L r, F u ∂μ) + (L.card:ℝ)*chartTail α β 1 uV U r*2 := by
        exact sub_le_iff_le_add'.mp ((abs_le.mp hE).2)
      _ ≤ K+(β*chartCavityBudget α 1)*chartTail α β 1 uV U r*2 := add_le_add hreg' htail
      _ = _ := by ring
  have hΨ : Continuous (fun u : RootConfig n => β*t*centeredPotential T c u) := by
    apply Continuous.const_mul
    unfold centeredPotential
    apply continuous_finsetSum
    intro i _
    exact potential.continuous.comp ((continuous_apply i).mul continuous_const)
  have hm := measurePreserving_tilted_measurable (measurePreserving_currentLaw n β α V P z)
    (fun u => β*t*centeredPotential T c u) hΨ.measurable
  have hmark : Continuous (fun u : RootConfig n => potential (u o*(c o)⁻¹)) :=
    potential.continuous.comp ((continuous_apply o).mul continuous_const)
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hmark.measurable.aestronglyMeasurable]
  exact hwhole

private theorem chartTail_mono_pin {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (j : ℕ) (uV r : ℝ)
    {v w : ℝ} (hvw : v ≤ w) :
    chartTail α β j uV v r ≤ chartTail α β j uV w r := by
  let A := upperCostFactor α
  let σ := curvedNoiseSourceRate α j
  let M := (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (Real.log (1+σ/A)/4)
  have hM : 0 ≤ M := by dsimp only [M, exponentialVolumeBound]; positivity
  have hb (p : ℝ) : curvedShellBudget α j uV p =
      1+(8*Real.log (A/σ)+A*p+283136*uV)*M+(σ/A)⁻¹ := rfl
  unfold chartTail
  rw [hb, hb]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvw (upperCostFactor_pos hα).le) hM
  change (A*v)*M ≤ (A*w)*M at h
  linarith only [h]

/-- The price of the local chart complement after multiplying the
one-root moment by the inverse coupling, at the largest allowed tilt. -/
def centeredExitBudget (α β θV θP r τ : ℝ) : ℝ :=
  2*β^2*chartCavityBudget α 1*
    chartTail α β 1 (β*θV^2/2)
      (β*θP^2/2+(8*Real.log 2+2*τ*(β*(centerLogBound α 1 θV θP)^2/2))/upperCostFactor α) r

private theorem centeredExitBudget_mono {α β θV θP r v w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hvw : v ≤ w) :
    centeredExitBudget α β θV θP r v ≤ centeredExitBudget α β θV θP r w := by
  unfold centeredExitBudget
  apply mul_le_mul_of_nonneg_left (chartTail_mono_pin hα β 1 _ r ?_)
    (by unfold chartCavityBudget exponentialVolumeBound; positivity)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (upperCostFactor_pos hα).le
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvw (by norm_num)) (by positivity)

/-- The full generated marginal admits a simultaneous centered source
bound once the explicit local exit budget is at most one. A failure
threshold above the resulting mean has exponential cost in its number
of free roots. The same center works for all selected sets. -/
theorem exists_current_centered_source_le (n : ℕ) {α β θV θP r τ : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α 1 ≤ β)
    (hr : 0 < r) (hr' : r ≤ curvedRegularRadius α 1)
    (hθV : 0 ≤ θV) (hθV' : θV ≤ curvedHessianRate α 1/1728)
    (hθP : 0 ≤ θP) (hθP' : θP ≤ r)
    (hmargin : centerDisplacementBound α 1 θV θP ≤ r/2)
    (hτ : 0 ≤ τ) (hτσ : τ ≤ curvedNoiseSourceRate α 1/4)
    (hτγ : τ ≤ curvedHessianRate α 1/(8*Real.exp (curvedRegularRadius α 1)))
    (hexit : centeredExitBudget α β θV θP r τ ≤ 1)
    (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θV)
    (P : Finset (RootIndex n)) (a : Tangent n) (ha : ∀ i ∈ P, ‖a i‖ ≤ θP) :
    let μ := currentLaw n β α V P (fun i => expChart (a i))
    let C := cavityThermalBudget α 1+cavityExteriorBudget α 1+1
    ∃ c : RootConfig n, ∀ (T : Finset (RootIndex n)), Disjoint T P →
      (∫ u, Real.exp (τ*(β*centeredPotential T c u)) ∂μ) ≤ Real.exp (τ*C*T.card) ∧
        ∀ δ : ℝ, μ.real {u | ∀ i ∈ T, δ ≤ β*potential (u i*(c i)⁻¹)} ≤
          Real.exp (τ*(C-δ)*T.card) := by
  intro μ C
  obtain ⟨c,_,hroot⟩ := exists_current_centered_moment_le n hα hα8 hβ hthermal hr hr'
    hθV hθV' hθP hθP' hmargin V hV P a ha
  refine ⟨c, ?_⟩
  intro T hTP
  let X (u : RootConfig n) := β*centeredPotential T c u
  have hβ0 : 0 < β := by linarith
  have hX : Continuous X := by
    apply Continuous.const_mul
    unfold centeredPotential
    apply continuous_finsetSum
    intro i _
    exact potential.continuous.comp ((continuous_apply i).mul continuous_const)
  have hX0 (u : RootConfig n) : 0 ≤ X u :=
    mul_nonneg hβ0.le (sum_nonneg (fun i _ => (potential_bounds (u i*(c i)⁻¹)).1))
  have hi (t : ℝ) : Integrable (fun x => Real.exp (t*X x)) μ :=
    integrable_continuous_fun _ (hX.const_mul t).rexp
  have hm : (∫ u, Real.exp (τ*X u) ∂μ) ≤ Real.exp ((C*T.card)*τ) := by
    apply exponentialMoment_le_of_tiltedMean μ X hX0 hi hτ
    intro t ht
    let ν := μ.tilted (fun u => β*t*centeredPotential T c u)
    have he (u : RootConfig n) : t*X u = β*t*centeredPotential T c u := by
      dsimp only [X]
      ring
    have hν : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (by simpa only [he] using hi t)
    have hbd (i : RootIndex n) (hi : i ∈ T) :
        (∫ u, β*potential (u i*(c i)⁻¹) ∂ν) ≤ C := by
      have hb := hroot T ht.1 (ht.2.trans hτσ) (ht.2.trans hτγ) i (Finset.disjoint_left.mp hTP hi)
      dsimp only at hb
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hb hβ0.le).trans ?_
      have he := (centeredExitBudget_mono (θV := θV) (θP := θP) (r := r) hα.le hβ0.le ht.2).trans hexit
      have heq : β*((cavityThermalBudget α 1+cavityExteriorBudget α 1)/β) =
          cavityThermalBudget α 1+cavityExteriorBudget α 1 := by field_simp [hβ0.ne']
      rw [mul_add, heq]
      apply add_le_add_right
      refine le_trans (le_of_eq ?_) he
      unfold centeredExitBudget
      ring
    rw [funext he]
    change (∫ u, β*∑ i ∈ T, potential (u i*(c i)⁻¹) ∂ν) ≤ _
    simp_rw [Finset.mul_sum]
    have hcont (i : RootIndex n) : Continuous (fun u : RootConfig n => β*potential (u i*(c i)⁻¹)) :=
      (potential.continuous.comp ((continuous_apply i).mul continuous_const)).const_mul β
    rw [integral_finsetSum _ (fun i _ => integrable_continuous_fun ν (hcont i))]
    simpa only [sum_const, nsmul_eq_mul, mul_comm C] using sum_le_sum hbd
  refine ⟨hm.trans_eq (by congr 1; ring), ?_⟩
  intro δ
  have hsub : {u : RootConfig n | ∀ i ∈ T, δ ≤ β*potential (u i*(c i)⁻¹)} ⊆
      {u | δ*T.card ≤ X u} := by
    intro u hu
    change ∀ i ∈ T, δ ≤ β*potential (u i*(c i)⁻¹) at hu
    change δ*T.card ≤ β*∑ i ∈ T, potential (u i*(c i)⁻¹)
    rw [Finset.mul_sum]
    simpa only [sum_const, nsmul_eq_mul, mul_comm δ] using sum_le_sum hu
  apply (measureReal_mono (μ := μ) hsub).trans
  have h := _root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (δ*T.card) hτ (hi τ)
  unfold _root_.ProbabilityTheory.mgf at h
  refine h.trans ((mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

section TrialForces

open Mettapedia.ProbabilityTheory.LocalConvexity (mass scale weighted_gradient_lower)
open Mettapedia.ProbabilityTheory.LogConcave (freezeCoordinates)
open WilsonWeightedHistoryHessian (rootWeight rootWeight_self rootWeight_pos)
open WilsonWeightedHistoryCavity (frozenTiltedLogHamiltonian frozenTiltedLogHamiltonian_zero
  contDiffAt_frozenTiltedLogHamiltonian frozenTiltedLogHamiltonian_weighted_gap)

/-- Retain the squared local forces before summing the spatial weights. -/
theorem weighted_mass_le_force_row {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (H : (ι → E) → ℝ) (w : ι → ℝ)
    (A : ι → E) {γ : ℝ} (hγ : 0 < γ) (hw : ∀ i, 0 ≤ w i)
    (hgradient : γ * mass (scale w A) ≤ fderiv ℝ H A (scale (fun i => (w i)^2) A) -
      fderiv ℝ H 0 (scale (fun i => (w i)^2) A))
    (hstat : fderiv ℝ H A = 0) :
    γ^2 * mass (scale w A) ≤
      ∑ i, (w i)^2 * ‖(fderiv ℝ H 0).comp
        (ContinuousLinearMap.single ℝ (fun _ : ι => E) i)‖^2 := by
  let F (i : ι) := (fderiv ℝ H 0).comp (ContinuousLinearMap.single ℝ (fun _ : ι => E) i)
  let B := scale (fun i => (w i)^2) A
  have hB : B = ∑ i : ι, Pi.single i (B i) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  have hsum : |fderiv ℝ H 0 B| ≤ ∑ i, (w i)^2 * ‖F i‖ * ‖A i‖ := by
    conv_lhs => rw [hB]
    rw [map_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    calc
      |fderiv ℝ H 0 (Pi.single i (B i))| = ‖F i (B i)‖ := by
        simp only [F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
          Real.norm_eq_abs]
      _ ≤ ‖F i‖ * ‖B i‖ := (F i).le_opNorm (B i)
      _ = (w i)^2 * ‖F i‖ * ‖A i‖ := by
        simp only [B, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w i))]
        ring
  have hbound : γ * mass (scale w A) ≤ ∑ i, (w i)^2 * ‖F i‖ * ‖A i‖ := by
    change γ * mass (scale w A) ≤ fderiv ℝ H A B - fderiv ℝ H 0 B at hgradient
    rw [hstat, zero_apply, zero_sub] at hgradient
    exact hgradient.trans ((neg_le_abs _).trans hsum)
  have hyoung (i : ι) :
      (2 * γ) * ((w i)^2 * ‖F i‖ * ‖A i‖) ≤
        γ^2 * (w i * ‖A i‖)^2 + (w i)^2 * ‖F i‖^2 := by
    nlinarith only [sq_nonneg (γ * w i * ‖A i‖ - w i * ‖F i‖)]
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hyoung i)
  simp only [sum_add_distrib, ← mul_sum] at hs
  have hm : mass (scale w A) = ∑ i, (w i * ‖A i‖)^2 := by
    simp only [mass, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
  rw [← hm] at hs
  nlinarith only [mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2*γ by positivity), hs]

/-- The squared displacement of a stationary root is paid by the actual
trial forces with their spatial weights. The force is the derivative of
the pinned normalized-kernel Hamiltonian at zero free logarithms. -/
theorem stationaryCenter_trial_force_row_le (n j : ℕ) {α β r θV : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hr : r ≤ curvedRegularRadius α j) (V : Field n)
    (hV : ∀ p : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θV)
    (hθV : θV ≤ curvedHessianRate α j/1728)
    (S : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
    (hz : ∀ i ∉ S, ‖z i‖ ≤ r) (B : S → Vector) (hB : ‖B‖ ≤ r)
    (hstat : fderiv ℝ (fixedLogHamiltonian n j β α V ∘ freezeCoordinates S z) B = 0)
    (o : S) :
    let H := fixedLogHamiltonian n j β α V ∘ freezeCoordinates S z
    let w (i : S) := rootWeight α n j o i
    (β*curvedHessianRate α j/8)^2 * ‖B o‖^2 ≤
      ∑ i : S, (w i)^2 * ‖(fderiv ℝ H 0).comp
        (ContinuousLinearMap.single ℝ (fun _ : S => Vector) i)‖^2 := by
  intro H w
  let γ := β*curvedHessianRate α j/8
  let H' := frozenTiltedLogHamiltonian β α 0 V ∅ (0 : HistoryTangent n j) S z
  have heq : H' = H := frozenTiltedLogHamiltonian_zero β α V ∅ 0 S z
  have hγ : 0 < γ := by
    dsimp [γ]
    positivity [curvedHessianRate_pos hα j]
  have hw (i : S) : 0 ≤ w i := (rootWeight_pos α n j o i).le
  have hsmall : r ≤ (1/66 : ℝ) := hr.trans (WilsonWeightedHistoryHessian.curvedRegularRadius_le α j)
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • B‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hB
  have hgradient := weighted_gradient_lower H' w B
    (fun t ht => contDiffAt_frozenTiltedLogHamiltonian β α 0 V ∅ 0 S z (t • B)
      ((hseg t ht).trans hsmall) (fun i hi => (hz i hi).trans hsmall))
    (fun t ht => frozenTiltedLogHamiltonian_weighted_gap hα hα8 hβ hthermal V
      (fun p => (hV p).trans hθV) ∅ 0 S z (fun i hi => (hz i hi).trans hr)
      le_rfl (by positivity [curvedHessianRate_pos hα j]) o (t • B) B ((hseg t ht).trans hr))
  rw [heq] at hgradient
  have hmass := weighted_mass_le_force_row H w B hγ hw hgradient hstat
  have hsingle : ‖B o‖^2 ≤ mass (scale w B) := by
    have h := single_le_sum
      (fun i (_ : i ∈ (univ : Finset S)) => sq_nonneg ‖scale w B i‖) (mem_univ o)
    simpa only [mass, scale, w, rootWeight_self, one_smul] using h
  exact (mul_le_mul_of_nonneg_left hsingle (sq_nonneg γ)).trans hmass

end TrialForces

end Mettapedia.QuantumTheory.YangMills.WilsonCenteredHistoryMoment
