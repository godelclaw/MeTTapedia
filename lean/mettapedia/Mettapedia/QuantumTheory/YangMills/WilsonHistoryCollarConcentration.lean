/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.BoundedTiltComparison
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentSourceGeometry
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropyLocality
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalHistory
import Mettapedia.QuantumTheory.YangMills.WilsonKernelSourcedCore
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryLocalConfinement

/-!
# Local thermal sources under the full flat-retained Wilson posterior

A finite core of large rooted potential either has a quiet surrounding
shell or forces the potential in its enlargements to grow geometrically.
At a quiet shell, the exact regional law cancels all factors that miss the
shell interior. A lower and an upper integral over the same group variables
cancel the thermal Haar volumes. Summing over the first quiet shell gives
a source estimate proportional to the cardinality of the original core.

The measure is the actual history posterior at a flat retained field,
including flat holonomy. All unprescribed roots are integrated over Haar.
The plaquette and complete winding source rates precede history depth.
The entropy, normalizer threshold and auxiliary noise constants depend on
depth. At width four times the Wilson coupling the winding rate includes
the frozen source rate. The same proof gives a marked physical bad-pattern
estimate and identifies its denominator with the actual first generated
current partition in the two-step case.

Pinned roots are represented by Dirac factors, so the regional comparison
pays a local entropy cost for prescribed root values on the thermal scale.
A finite buffer suffices for the quiet-shell argument. The arbitrary pins
beyond it contribute an exponentially decreasing loss to the potential
threshold per root. The complementary log-Haar fiber is identified with
the group integral at identity retention for arbitrary pinned logarithms.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Finset MeasureTheory
open scoped Classical Topology Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonHistoryCollarConcentration
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAssembly.Periodic
open SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonAveragedLaplace
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedRootedHistory SU2WilsonAveragedRegional
open SU2WilsonAveragedPressure SU2WilsonAveragedEntropy
open SU2WilsonAveragedFiniteEnergy (fixedLaw fixedLaw_probability fixedWeight_pos)
open SU2WilsonAveragedResolvent SU2WilsonAveragedEntropyLocality
open WilsonBlockElimination StrongCouplingCrossing WilsonDyadicGeometry
open Mettapedia.ProbabilityTheory.ConditionalMoments
open SU2WilsonAveragedRooted
open WilsonBlockGauge (referenceLift)
open SU2WilsonAveragedRelativeEntropy (coarsestField continuous_coarsestField)
open WilsonBoundaryScoreForcing (coarsestIndex)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply totalAction)
open WilsonHistoryLocalConfinement (confinementFactor confinementFactor_pos confinementFactor_one_le
  upperCostFactor upperCostFactor_pos referenceDebit referenceDebit_le
  fixedCost_sub_reference_lower fixedCost_sub_reference_upper)

private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ℝ} (hf : Continuous f) :
    Integrable f μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

def selectedPotential {ι : Type*} (D : Finset ι) (u : ι→SU2) : ℝ :=
  ∑i∈D,potential (u i)

@[fun_prop] lemma continuous_selectedPotential {ι : Type*} (D : Finset ι) :
    Continuous (selectedPotential D) := by
  unfold selectedPotential
  fun_prop

lemma selectedPotential_nonneg {ι : Type*} (D : Finset ι) (u : ι→SU2) :
    0≤selectedPotential D u :=
  sum_nonneg (fun _ _=>(potential_bounds _).1)

lemma selectedPotential_le {ι : Type*} {D R : Finset ι} (h : D⊆R) (u : ι→SU2) :
    selectedPotential D u≤selectedPotential R u :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _=>(potential_bounds (u i)).1)

lemma selectedPotential_update {ι : Type*} (D : Finset ι) (ξ : ι→SU2) (u : D→SU2) :
    selectedPotential D (Function.updateFinset ξ D u)=SU2HaarLaplace.coordinatePotential u := by
  rw [selectedPotential,←sum_coe_sort D]
  apply sum_congr rfl
  intro i _
  simp only [Function.updateFinset,i.property,↓reduceDIte]

def upperCoefficient (α : ℝ) : ℝ := 2*vacuumCoefficient α

def shellFraction (α : ℝ) (j : ℕ) : ℝ := fixedNoiseRate α j/(4*upperCoefficient α)

def shellEntropy (α : ℝ) (j : ℕ) : ℝ :=
  8*Real.log (4*upperCoefficient α/fixedNoiseRate α j)

lemma upperCoefficient_pos {α : ℝ} (hα : 0<α) : 0<upperCoefficient α := by
  unfold upperCoefficient vacuumCoefficient
  positivity

lemma shellFraction_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<shellFraction α j :=
  div_pos (fixedNoiseRate_pos hα j) (mul_pos (by norm_num) (upperCoefficient_pos hα))

lemma shellEntropy_nonneg {α : ℝ} (hα : 0<α) (j : ℕ) : 0≤shellEntropy α j := by
  unfold shellEntropy
  apply mul_nonneg (by norm_num) (Real.log_nonneg _)
  apply (le_div_iff₀ (fixedNoiseRate_pos hα j)).mpr
  have hl:=fixedNoiseRate_le_one hα j
  unfold upperCoefficient vacuumCoefficient
  linarith only [hα,hl]

private lemma oneLink_laplace_ratio {a b β : ℝ} (ha : 0<a) (hab : a≤b) (hβ : 0<β) :
    oneLinkPartition (β*a)≤Real.exp (8*Real.log (b/a))*oneLinkPartition (β*b) := by
  have hA : 0<β*a := mul_pos hβ ha
  have hB : β*a≤β*b := mul_le_mul_of_nonneg_left hab hβ.le
  have hr : (β*b)/(β*a)=b/a := by field_simp
  have he : Real.exp (8*Real.log (b/a))=(b/a)^8 := by
    rw [show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
      Real.exp_log (div_pos (ha.trans_le hab) ha)]
  rw [he,←hr]
  exact Thermal.laplace_le_ratio_pow_mul hA hB

private lemma oneLink_shell_ratio {α β : ℝ} (hα : 0<α) (hβ : 0<β) (j : ℕ) :
    oneLinkPartition (β*fixedNoiseRate α j/4)≤
      Real.exp (shellEntropy α j)*oneLinkPartition (β*upperCoefficient α) := by
  have hA : 0<fixedNoiseRate α j/4 := by positivity [fixedNoiseRate_pos hα j]
  have hW : fixedNoiseRate α j/4≤upperCoefficient α := by
    have hl:=fixedNoiseRate_le_one hα j
    unfold upperCoefficient vacuumCoefficient
    linarith only [hα,hl]
  have h := oneLink_laplace_ratio hA hW hβ
  rwa [show β*(fixedNoiseRate α j/4)=β*fixedNoiseRate α j/4 by ring,
    show 8*Real.log (upperCoefficient α/(fixedNoiseRate α j/4))=shellEntropy α j by
      unfold shellEntropy
      congr 2
      field_simp] at h

def exteriorPotential (n j : ℕ) (D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) : ℝ :=
  selectedPotential (collar n j D \ D) ξ

lemma noisePotential_collarExterior (n j : ℕ) (D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) :
    noisePotential n j (collarExterior n j D ξ)=exteriorPotential n j D ξ := by
  unfold noisePotential exteriorPotential selectedPotential
  have he : collar n j D \ D=Finset.univ.filter (fun i=>i∈collar n j D ∧ i∉D) := by
    ext i
    simp
  rw [he,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i∈collar n j D ∧ i∉D
  · simp [collarExterior,h]
  · simp [collarExterior,h,potential_one]

private def productLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (ν : NoiseIndex n j→Measure SU2) : Measure (NoiseConfig n j) :=
  normalizedLaw (Measure.pi ν) (fixedWeight n j β α V)

private instance productLaw_probability (n j : ℕ) (β α : ℝ) (V : Field n)
    (ν : NoiseIndex n j→Measure SU2) [∀i,IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (productLaw n j β α V ν) :=
  isProbabilityMeasure_normalizedLaw _ _ (fixedWeight_pos n j β α V)

private def productRegionLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (ν : NoiseIndex n j→Measure SU2) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) : Measure (D→SU2) :=
  normalizedLaw (Measure.pi fun i : D=>ν i) (regionWeight n j β α V D ξ)

private lemma productRegionLaw_collar (n j : ℕ) (β α : ℝ) (V : Field n)
    (ν : NoiseIndex n j→Measure SU2) (D : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j)
    (hξζ : ∀i∈collar n j D,i∉D→ξ i=ζ i) :
    productRegionLaw n j β α V ν D ξ=productRegionLaw n j β α V ν D ζ := by
  let c:=fixedCost n j β α V (Function.updateFinset ξ D 1)-
    fixedCost n j β α V (Function.updateFinset ζ D 1)
  have he : (fun u=>Real.log (regionWeight n j β α V D ξ u))=
      (fun u=>Real.log (regionWeight n j β α V D ζ u)+(-c)) := by
    funext u
    have h:=fixedCost_update_difference n j β α V D ξ ζ hξζ u 1
    simp only [regionWeight,fixedWeight,ContinuousMap.comp_apply,ContinuousMap.coe_mk,Real.log_exp]
    dsimp only [c]
    linarith only [h]
  rw [productRegionLaw,productRegionLaw,normalizedLaw_eq_tilted_log _ _ (regionWeight_pos n j β α V D ξ),
    normalizedLaw_eq_tilted_log _ _ (regionWeight_pos n j β α V D ζ),he,tilted_add_const]

private lemma integral_exp_potential_product {ι : Type*} [Fintype ι]
    (ν : ι→Measure SU2) [∀i,IsProbabilityMeasure (ν i)] (t : ℝ) :
    (∫u : ι→SU2,Real.exp (-t*SU2HaarLaplace.coordinatePotential u) ∂Measure.pi ν)=
      ∏i,∫v,Real.exp (-t*potential v) ∂ν i := by
  simp only [SU2HaarLaplace.coordinatePotential,mul_sum,Real.exp_sum]
  exact integral_fintype_prod_eq_prod (μ:=ν) (fun _ v=>Real.exp (-t*SU2WilsonBlockIntegration.potential v))

private def quietShellMark (n j : ℕ) (fraction m : ℝ) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (L : C(D→SU2,ℝ)) : (D→SU2)→ℝ :=
  {u | m≤SU2HaarLaplace.coordinatePotential u ∧
      exteriorPotential n j D ξ≤fraction*SU2HaarLaplace.coordinatePotential u}.indicator
    (fun u=>Real.exp (L u))

/-- The same product reference pays the upper integral and the partition
lower bound. Any shared energy baseline cancels, and a local debit enters
twice. -/
private theorem quiet_shell_mark_le_of_cost_bounds (n j : ℕ) (β α : ℝ) (V : Field n)
    (c C baseline debit : ℝ) (hc : 0≤c) (hC : 0<C)
    (ν : NoiseIndex n j→Measure SU2) [∀i,IsProbabilityMeasure (ν i)] (K : NoiseIndex n j → ℝ)
    (D : Finset (NoiseIndex n j))
    (hK : ∀i∈D,(∫v,Real.exp (-(c/4)*potential v) ∂ν i)≤
      Real.exp (K i)*(∫v,Real.exp (-C*potential v) ∂ν i))
    (ξ : NoiseConfig n j) (m : ℝ) (L : C(D→SU2,ℝ))
    (hLower : ∀u,c*SU2HaarLaplace.coordinatePotential u+baseline-debit≤
      fixedCost n j β α V (Function.updateFinset (collarExterior n j D ξ) D u))
    (hUpper : ∀u,fixedCost n j β α V (Function.updateFinset (collarExterior n j D ξ) D u)≤
      baseline+debit+C*(exteriorPotential n j D ξ+SU2HaarLaplace.coordinatePotential u))
    (hL : ∀u,L u≤(fixedCost n j β α V
      (Function.updateFinset (collarExterior n j D ξ) D u)-baseline+debit)/4) :
    (∫u,quietShellMark n j (c/(4*C)) m D ξ L u ∂productRegionLaw n j β α V ν D ξ)≤
      Real.exp ((∑ i ∈ D, K i)+2*debit-c*m/4) := by
  let ζ:=collarExterior n j D ξ
  let W:=regionWeight n j β α V D ζ
  let F:=quietShellMark n j (c/(4*C)) m D ξ L
  let z:=exteriorPotential n j D ξ
  let μ : Measure (D→SU2):=Measure.pi fun i : D=>ν i
  let Z (t : ℝ) := ∏i : D,∫v,Real.exp (-t*potential v) ∂ν i
  have hZprod (t : ℝ) :
      (∫u : D→SU2,Real.exp (-t*SU2HaarLaplace.coordinatePotential u) ∂μ)=Z t :=
    integral_exp_potential_product (fun i : D=>ν i) t
  have hW : ∀u,0<W u := regionWeight_pos n j β α V D ζ
  have hZ : 0<∫u,W u ∂μ := partition_pos μ W hW
  have hd : Real.exp (-baseline-debit-C*z)*Z C≤∫u,W u ∂μ := by
    rw [←hZprod,←integral_const_mul]
    apply integral_mono (ci μ (by unfold SU2HaarLaplace.coordinatePotential;fun_prop))
      (ci μ W.continuous)
    intro u
    change Real.exp (-baseline-debit-C*z)*Real.exp (-C*SU2HaarLaplace.coordinatePotential u)≤
      Real.exp (-fixedCost n j β α V (Function.updateFinset ζ D u))
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hUpper u]
  have hpt (u : D→SU2) : W u*F u≤
      Real.exp (-baseline+debit-C*z-c*m/4)*Real.exp (-(c/4)*SU2HaarLaplace.coordinatePotential u) := by
    let M:=SU2HaarLaplace.coordinatePotential u
    by_cases hu : m≤M ∧ z≤c/(4*C)*M
    · have hθ : C*z≤c*M/4 := by
        have hh:=mul_le_mul_of_nonneg_left hu.2 hC.le
        change C*z≤C*(c/(4*C)*M) at hh
        rw [show C*(c/(4*C)*M)=c*M/4 by field_simp [hC.ne']] at hh
        exact hh
      have hm := mul_le_mul_of_nonneg_left hu.1 hc
      have hf : F u=Real.exp (L u) := by
        unfold F quietShellMark
        exact Set.indicator_of_mem (s:={v : D→SU2 | m≤SU2HaarLaplace.coordinatePotential v ∧
          z≤c/(4*C)*SU2HaarLaplace.coordinatePotential v}) (a:=u) hu _
      rw [hf]
      change Real.exp (-fixedCost n j β α V (Function.updateFinset ζ D u))*_≤_
      rw [←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      change -fixedCost n j β α V (Function.updateFinset ζ D u)+L u≤
        -baseline+debit-C*z-c*m/4+(-(c/4))*M
      linarith only [hLower u, hθ, hm, hL u]
    · have hf : F u=0 := by
        unfold F quietShellMark
        exact Set.indicator_of_notMem (s:={v : D→SU2 | m≤SU2HaarLaplace.coordinatePotential v ∧
          z≤c/(4*C)*SU2HaarLaplace.coordinatePotential v}) (a:=u) hu _
      simp only [hf,mul_zero]
      positivity
  have hFP : Integrable (fun u=>W u*F u) μ := by
    have hS : Continuous (SU2HaarLaplace.coordinatePotential (ι:=D)) := by
      unfold SU2HaarLaplace.coordinatePotential
      fun_prop
    have heq : (fun u=>W u*F u)=
        {u | m≤SU2HaarLaplace.coordinatePotential u ∧
          z≤c/(4*C)*SU2HaarLaplace.coordinatePotential u}.indicator
          (fun u=>W u*Real.exp (L u)) := by
      funext u
      change W u*Set.indicator _ _ u=_
      dsimp only [z]
      by_cases hu : m≤SU2HaarLaplace.coordinatePotential u ∧
        exteriorPotential n j D ξ≤c/(4*C)*SU2HaarLaplace.coordinatePotential u
      · simp [hu]
      · simp [hu]
    rw [heq]
    exact (ci μ (W.continuous.mul L.continuous.rexp)).indicator
      ((measurableSet_le measurable_const hS.measurable).inter
        (measurableSet_le measurable_const (measurable_const.mul hS.measurable)))
  have hi := integral_mono hFP (ci μ (by unfold SU2HaarLaplace.coordinatePotential;fun_prop)) hpt
  change (∫u,W u*F u ∂μ)≤
    ∫u,Real.exp (-baseline+debit-C*z-c*m/4)*Real.exp (-(c/4)*SU2HaarLaplace.coordinatePotential u) ∂μ at hi
  rw [integral_const_mul,hZprod] at hi
  have hp : Z (c/4)≤Real.exp (∑ i ∈ D, K i)*Z C := by
    calc
      _≤∏i : D,Real.exp (K i)*(∫v,Real.exp (-C*potential v) ∂ν i) :=
        prod_le_prod₀ (fun i _=>integral_nonneg (fun _=>(Real.exp_pos _).le)) (fun i _=>hK i.val i.property)
      _=_ := by rw [prod_mul_distrib,←Real.exp_sum,sum_coe_sort]
  have hb : (∫u,W u*F u ∂μ)≤Real.exp ((∑ i ∈ D, K i)+2*debit-c*m/4)*(∫u,W u ∂μ) := by
    calc
      _≤Real.exp (-baseline+debit-C*z-c*m/4)*Z (c/4) := hi
      _≤Real.exp (-baseline+debit-C*z-c*m/4)*(Real.exp (∑ i ∈ D, K i)*Z C) :=
        mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      _=Real.exp ((∑ i ∈ D, K i)+2*debit-c*m/4)*(Real.exp (-baseline-debit-C*z)*Z C) := by
        rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
        congr 2
        ring
      _≤_ := mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
  rw [productRegionLaw_collar n j β α V ν D ξ ζ (collarExterior_agrees n j D ξ),
    productRegionLaw,normalizedLaw_eq_tilted_log _ _ hW,integral_tilted]
  change (∫u,(Real.exp (Real.log (W u))/(∫v,Real.exp (Real.log (W v)) ∂μ)) • F u ∂μ)≤_
  simp_rw [Real.exp_log (hW _)]
  simp only [smul_eq_mul,div_mul_eq_mul_div,integral_div]
  exact (div_le_iff₀ hZ).mpr hb

private theorem quiet_shell_mark_le {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (ν : NoiseIndex n j→Measure SU2) [∀i,IsProbabilityMeasure (ν i)] (K : ℝ)
    (D : Finset (NoiseIndex n j))
    (hK : ∀i∈D,(∫v,Real.exp (-(β*fixedNoiseRate α j/4)*potential v) ∂ν i)≤
      Real.exp K*(∫v,Real.exp (-(β*upperCoefficient α)*potential v) ∂ν i))
    (ξ : NoiseConfig n j) (m : ℝ) (L : C(D→SU2,ℝ))
    (hL : ∀u,L u≤fixedCost n j β α V (Function.updateFinset (collarExterior n j D ξ) D u)/4) :
    (∫u,quietShellMark n j (shellFraction α j) m D ξ L u ∂productRegionLaw n j β α V ν D ξ)≤
      Real.exp (K*D.card-β*fixedNoiseRate α j*m/4) := by
  have hb := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  let c := β*fixedNoiseRate α j
  let C := β*upperCoefficient α
  have hc : 0≤c := mul_nonneg hb.le (fixedNoiseRate_pos hα j).le
  have hC : 0<C := mul_pos hb (upperCoefficient_pos hα)
  have he : c/(4*C)=shellFraction α j := by
    dsimp only [c,C,shellFraction]
    field_simp [hb.ne']
  rw [←he, show β*fixedNoiseRate α j*m/4=c*m/4 from rfl,
    show K*D.card-c*m/4=(∑ _i ∈ D, K)+2*0-c*m/4 by simp [nsmul_eq_mul, mul_comm]]
  apply quiet_shell_mark_le_of_cost_bounds n j β α V c C 0 0 hc hC ν (fun _ => K) D hK ξ m L
  · intro u
    simp only [add_zero,sub_zero]
    exact (mul_le_mul_of_nonneg_left (noisePotential_update_bounds n j D _ u).1 hc).trans
      (fixedCost_potential_lower hα hb n j V _)
  · intro u
    have h := fixedCost_flat_potential_upper hα j hβ n V hV (Function.updateFinset (collarExterior n j D ξ) D u)
    rw [show 2*β*vacuumCoefficient α=C by dsimp only [C,upperCoefficient]; ring] at h
    have hm := (noisePotential_update_bounds n j D (collarExterior n j D ξ) u).2
    rw [noisePotential_collarExterior] at hm
    simpa only [zero_add,add_comm (SU2HaarLaplace.coordinatePotential u)] using
      h.trans (mul_le_mul_of_nonneg_left hm hC.le)
  · simpa only [sub_zero,add_zero] using hL

private def shellSet (n j : ℕ) (S : Finset (NoiseIndex n j)) (r : ℕ) :
    Finset (NoiseIndex n j) :=
  univ.filter (fun i=>∃k∈S,dist (origin n j k) (origin n j i)≤4*(r:ℝ))

private lemma subset_shellSet (n j : ℕ) (S : Finset (NoiseIndex n j)) (r : ℕ) :
    S⊆shellSet n j S r := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,i,hi,by rw [dist_self]; positivity⟩

private lemma collar_shellSet_subset (n j : ℕ) (S : Finset (NoiseIndex n j)) (r : ℕ) :
    collar n j (shellSet n j S r)⊆shellSet n j S (r+1) := by
  have h (i k : NoiseIndex n j) (hk : k∈shellSet n j S r)
      (hd : dist (origin n j k) (origin n j i)≤4) :
      i∈shellSet n j S (r+1) := by
    obtain ⟨l,hl,hr⟩:=(mem_filter.mp hk).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,l,hl,?_⟩
    have ht:=dist_triangle (origin n j l) (origin n j k) (origin n j i)
    push_cast
    linarith only [hd,hr,ht]
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact h i i hi (by simp)
  · obtain ⟨f,hf,hi⟩:=mem_biUnion.mp hi
    obtain ⟨k,hk⟩:=(mem_filter.mp hf).2
    exact h i k (mem_inter.mp hk).2
      (WilsonCurrentSourceGeometry.factorSupport_distance n j f k i (mem_inter.mp hk).1 hi)

private lemma shellSet_succ_mass (n j : ℕ) (S : Finset (NoiseIndex n j))
    (r : ℕ) (w : NoiseConfig n j) :
    selectedPotential (shellSet n j S r) w+
      exteriorPotential n j (shellSet n j S r) w≤selectedPotential (shellSet n j S (r+1)) w := by
  have h:=selectedPotential_le (collar_shellSet_subset n j S r) w
  have he:=sum_sdiff (f:=fun i=>potential (w i)) (subset_collar n j (shellSet n j S r))
  unfold exteriorPotential
  dsimp only [selectedPotential] at h ⊢
  linarith only [h,he]

private lemma shellSet_exhausts (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : S.Nonempty) :
    ∃R : ℕ,shellSet n j S R=univ := by
  obtain ⟨k,hk⟩:=hS
  let B:=∑i : NoiseIndex n j,dist (origin n j k) (origin n j i)
  obtain ⟨R,hR⟩:=exists_nat_ge B
  refine ⟨R,eq_univ_of_forall fun i=>?_⟩
  have hi : dist (origin n j k) (origin n j i)≤B :=
    single_le_sum (fun _ _=>dist_nonneg) (mem_univ i)
  exact mem_filter.mpr ⟨mem_univ _,k,hk,by linarith only [hi,hR,show (0:ℝ)≤R by positivity]⟩

def shellSpatialRate (α : ℝ) (j : ℕ) : ℝ := Real.log (1+shellFraction α j)/4

def shellVolume (α : ℝ) (j : ℕ) : ℝ :=
  (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (shellSpatialRate α j)

lemma shellSpatialRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<shellSpatialRate α j :=
  div_pos (Real.log_pos (by linarith only [shellFraction_pos hα j])) (by norm_num)

private lemma shellSet_sum_le_weighted {η : ℝ} (hη : 0 ≤ η) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (r : ℕ) (K : NoiseIndex n j → ℝ) (hK : ∀ i, 0 ≤ K i) :
    (∑ i ∈ shellSet n j S r, K i) ≤ Real.exp (4*η*r)*
      (∑ k ∈ S, ∑ i, Real.exp (-η*dist (origin n j k) (origin n j i))*K i) := by
  let b:=Real.exp (4*η*r)
  let A (k i : NoiseIndex n j) := Real.exp (-η*dist (origin n j k) (origin n j i))
  have hb : 0<b := Real.exp_pos _
  have hm (i : NoiseIndex n j) : (if i∈shellSet n j S r then K i else 0)≤
      ∑k∈S,b*(A k i*K i) := by
    split_ifs with hi
    · obtain ⟨k,hk,hd⟩:=(mem_filter.mp hi).2
      have hz : 1≤b*A k i := by
        dsimp only [b,A]
        rw [←Real.exp_add,←Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have hh:=mul_le_mul_of_nonneg_left hd hη
        nlinarith only [hh]
      have hh := mul_le_mul_of_nonneg_right hz (hK i)
      rw [one_mul,mul_assoc] at hh
      exact hh.trans (single_le_sum (f:=fun k=>b*(A k i*K i))
        (fun k _=>mul_nonneg hb.le (mul_nonneg (Real.exp_pos _).le (hK i))) hk)
    · exact sum_nonneg (fun k _=>mul_nonneg hb.le (mul_nonneg (Real.exp_pos _).le (hK i)))
  have h:=sum_le_sum (s:=(univ : Finset (NoiseIndex n j))) (fun i _=>hm i)
  simp only [Finset.sum_ite_mem,univ_inter] at h
  rw [sum_comm] at h
  simpa only [← mul_sum, b, A] using h

private lemma shellSet_card_exp {η : ℝ} (hη : 0 < η) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (r : ℕ) :
    ((shellSet n j S r).card : ℝ) ≤
      ((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 η)*S.card*Real.exp (4*η*r) := by
  have h := shellSet_sum_le_weighted hη.le n j S r (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := S) (fun i _ => sum_exp_origins hη n j (origin n j i)))
      (Real.exp_pos _).le).trans_eq ?_)
  simp only [sum_const, nsmul_eq_mul]
  ring

private lemma shellSet_card_le {α : ℝ} (hα : 0<α) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (r : ℕ) :
    ((shellSet n j S r).card:ℝ)≤
      shellVolume α j*S.card*(1+shellFraction α j)^r := by
  have he : Real.exp (4*shellSpatialRate α j*r) = (1+shellFraction α j)^r := by
    unfold shellSpatialRate
    rw [show 4*(Real.log (1+shellFraction α j)/4)*(r:ℝ)=(r:ℝ)*Real.log (1+shellFraction α j) by ring,
      Real.exp_nat_mul,Real.exp_log (by positivity [shellFraction_pos hα j])]
  simpa only [shellVolume,he] using shellSet_card_exp (shellSpatialRate_pos hα j) n j S r

private lemma shell_mass_if_all_loud (n j : ℕ) (S : Finset (NoiseIndex n j)) {R : ℕ}
    {ε m : ℝ} (hε : 0≤ε) (w : NoiseConfig n j) (hm : m≤selectedPotential S w)
    (h : ∀r<R, (1+ε)^r*m≤selectedPotential (shellSet n j S r) w →
      ε*selectedPotential (shellSet n j S r) w < exteriorPotential n j (shellSet n j S r) w) :
    (1+ε)^R*m≤selectedPotential (shellSet n j S R) w := by
  have hg (r : ℕ) (hr : r≤R) : (1+ε)^r*m≤selectedPotential (shellSet n j S r) w := by
    induction r with
    | zero=>simpa only [pow_zero,one_mul] using (hm.trans (selectedPotential_le (subset_shellSet n j S 0) w))
    | succ r ih=>
      have hp := ih (Nat.le_of_succ_le hr)
      have hn := h r (by omega) hp
      have hh := shellSet_succ_mass n j S r w
      have h':=(mul_le_mul_of_nonneg_left hp hε)
      rw [pow_succ]
      nlinarith only [hh,hp,hn,h']
  exact hg R le_rfl

private lemma find_quiet_shell (n j : ℕ) (S : Finset (NoiseIndex n j)) {R : ℕ}
    (hR : shellSet n j S R=univ) {ε m : ℝ} (hε : 0≤ε)
    (w : NoiseConfig n j) (hm : m≤selectedPotential S w) :
    ∃r∈range (R+1),
      (1+ε)^r*m≤selectedPotential (shellSet n j S r) w ∧
        exteriorPotential n j (shellSet n j S r) w≤ε*selectedPotential (shellSet n j S r) w := by
  by_contra! h
  have hg := shell_mass_if_all_loud n j S (R:=R) hε w hm
    (fun r hr => h r (mem_range.mpr (by omega)))
  have hbad := h R (mem_range.mpr (Nat.lt_succ_self R)) hg
  have he : exteriorPotential n j (shellSet n j S R) w=0 := by
    rw [hR]
    rw [exteriorPotential,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)]
    exact sum_empty
  rw [he] at hbad
  exact (not_lt_of_ge (mul_nonneg hε (selectedPotential_nonneg _ _))) hbad

/-- The rooted volume estimate at half of the quiet-shell spatial rate. -/
def shellVolumeHalfRate (α : ℝ) (j : ℕ) : ℝ :=
  (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (shellSpatialRate α j/2)

private lemma find_quiet_shell_of_buffer {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (R : ℕ) {m : ℝ}
    (hR : 2*shellVolumeHalfRate α j*S.card < m*Real.exp (2*shellSpatialRate α j*R))
    (w : NoiseConfig n j) (hm : m ≤ selectedPotential S w) :
    ∃ r ∈ range R,
      (1+shellFraction α j)^r*m ≤ selectedPotential (shellSet n j S r) w ∧
        exteriorPotential n j (shellSet n j S r) w ≤
          shellFraction α j*selectedPotential (shellSet n j S r) w := by
  let η := shellSpatialRate α j
  let b := Real.exp (2*η*R)
  have hb : 0 < b := Real.exp_pos _
  have he : b*b=(1+shellFraction α j)^R := by
    dsimp only [b, η, shellSpatialRate]
    rw [←Real.exp_add,
      show 2*(Real.log (1+shellFraction α j)/4)*(R:ℝ)+
          2*(Real.log (1+shellFraction α j)/4)*(R:ℝ) =
        (R:ℝ)*Real.log (1+shellFraction α j) by ring,
      Real.exp_nat_mul,Real.exp_log (by positivity [shellFraction_pos hα j])]
  have hcard := shellSet_card_exp (by dsimp only [η]; positivity [shellSpatialRate_pos hα j]
      : 0 < η/2) n j S R
  have hC : ((shellSet n j S R).card:ℝ) ≤ shellVolumeHalfRate α j*S.card*b := by
    convert hcard using 1
    dsimp only [b,shellVolumeHalfRate,η]
    congr 2
    ring
  have hM : selectedPotential (shellSet n j S R) w ≤ 2*((shellSet n j S R).card:ℝ) := by
    unfold selectedPotential
    calc
      _ ≤ ∑ _i ∈ shellSet n j S R, (2:ℝ) :=
        sum_le_sum (fun i _ => (potential_bounds (w i)).2)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  have hcap : selectedPotential (shellSet n j S R) w < (1+shellFraction α j)^R*m := by
    have hh := mul_lt_mul_of_pos_right hR hb
    change 2*shellVolumeHalfRate α j*S.card*b < (m*b)*b at hh
    rw [← he]
    nlinarith only [hM,mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤2),hh]
  by_contra! h
  exact (not_lt_of_ge (shell_mass_if_all_loud n j S (shellFraction_pos hα j).le w hm
    (fun r hr => h r (mem_range.mpr hr)))) hcap

private lemma productLaw_mark_le_of_regional (n j : ℕ) (β α : ℝ) (V : Field n)
    (ν : NoiseIndex n j→Measure SU2) [∀i,IsProbabilityMeasure (ν i)] (D : Finset (NoiseIndex n j)) (F : NoiseConfig n j→ℝ) (b : ℝ)
    (hF : Integrable (fun u=>fixedWeight n j β α V u*F u) (Measure.pi ν))
    (hbound : ∀ξ : NoiseConfig n j,
      (∫u,F (Function.updateFinset ξ D u) ∂productRegionLaw n j β α V ν D ξ)≤b) :
    (∫u,F u ∂productLaw n j β α V ν)≤b := by
  let W:=fixedWeight n j β α V
  let I:=NoiseIndex n j
  let O:={i : I // i∉D}
  let e:=MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I=>SU2) (fun i=>i∈D)
  let ξ (x : O→SU2) : NoiseConfig n j :=
    fun i=>if h : i∈D then 1 else x ⟨i,h⟩
  let μ : Measure (D→SU2):=Measure.pi fun i : D=>ν i
  let τ : Measure (O→SU2):=Measure.pi fun i : O=>ν i
  have he : MeasurePreserving e.symm (μ.prod τ) (Measure.pi ν) := by
    have h:=(MeasureTheory.measurePreserving_piEquivPiSubtypeProd ν (fun i=>i∈D)).symm
    rw [Subsingleton.elim (Subtype.fintype (fun i => i∈D)) (inferInstance : Fintype D)] at h
    exact h
  have hfill (u : D→SU2) (x : O→SU2) : e.symm (u,x)=Function.updateFinset (ξ x) D u := by
    funext i
    by_cases hi : i∈D <;>
      simp [e,ξ,MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd_symm_apply,Function.updateFinset,hi]
  have hWF : Integrable (fun p : (D→SU2)×(O→SU2)=>W (e.symm p)*F (e.symm p))
      (μ.prod τ) :=
    (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  have hW : Integrable (fun p : (D→SU2)×(O→SU2)=>W (e.symm p))
      (μ.prod τ) :=
    (he.integrable_comp_emb e.symm.measurableEmbedding).mpr (ci (Measure.pi ν) W.continuous)
  have hx (x : O→SU2) :
      (∫u : D→SU2,W (e.symm (u,x))*F (e.symm (u,x)) ∂μ) ≤
        b*(∫u : D→SU2,W (e.symm (u,x)) ∂μ) := by
    let U:=regionWeight n j β α V D (ξ x)
    have hU:=regionWeight_pos n j β α V D (ξ x)
    have hz:=partition_pos μ U hU
    have hs:=hbound (ξ x)
    rw [productRegionLaw,normalizedLaw_eq_tilted_log _ _ hU,integral_tilted] at hs
    simp only [Real.exp_log (hU _),smul_eq_mul,div_mul_eq_mul_div,integral_div] at hs
    simp_rw [hfill]
    exact (div_le_iff₀ hz).mp hs
  have H : (∫u,W u*F u ∂Measure.pi ν)≤b*(∫u,W u ∂Measure.pi ν) := by
    rw [←he.integral_comp' (fun u=>W u*F u),←he.integral_comp' (fun u=>W u),
      integral_prod_symm _ hWF,integral_prod_symm _ hW,←integral_const_mul]
    exact integral_mono hWF.integral_prod_right (hW.integral_prod_right.const_mul b) hx
  rw [productLaw,normalizedLaw_eq_tilted_log _ _ (fixedWeight_pos n j β α V),integral_tilted]
  simp only [Real.exp_log (fixedWeight_pos n j β α V _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  exact (div_le_iff₀ (partition_pos (Measure.pi ν) W (fixedWeight_pos n j β α V))).mpr H

private def fieldShellMark (n j : ℕ) (fraction m : ℝ) (D : Finset (NoiseIndex n j))
    (L : C(NoiseConfig n j,ℝ)) : NoiseConfig n j→ℝ :=
  {w | m≤selectedPotential D w ∧ exteriorPotential n j D w≤fraction*selectedPotential D w}.indicator
    (fun w=>Real.exp (L w))

private lemma measurable_shellSet (n j : ℕ) (fraction m : ℝ) (D : Finset (NoiseIndex n j)) :
    MeasurableSet {w : NoiseConfig n j | m≤selectedPotential D w ∧
      exteriorPotential n j D w≤fraction*selectedPotential D w} :=
  (measurableSet_le measurable_const (continuous_selectedPotential D).measurable).inter
    (measurableSet_le (continuous_selectedPotential (collar n j D \ D)).measurable
      (measurable_const.mul (continuous_selectedPotential D).measurable))

private lemma fieldShellMark_nonneg (n j : ℕ) (fraction m : ℝ) (D : Finset (NoiseIndex n j))
    (L : C(NoiseConfig n j,ℝ)) (w : NoiseConfig n j) : 0≤fieldShellMark n j fraction m D L w := by
  unfold fieldShellMark
  exact Set.indicator_nonneg (fun _ _=>(Real.exp_pos _).le) _

private lemma fieldShellMark_update (n j : ℕ) (fraction m : ℝ) (D : Finset (NoiseIndex n j))
    (L : C(NoiseConfig n j,ℝ)) (ξ : NoiseConfig n j) (u : D→SU2) :
    fieldShellMark n j fraction m D L (Function.updateFinset ξ D u)=
      quietShellMark n j fraction m D ξ
        (L.comp ⟨Function.updateFinset ξ D,WilsonPinnedIntegral.continuous_updateFinset ξ D⟩) u := by
  have hz : exteriorPotential n j D (Function.updateFinset ξ D u)=exteriorPotential n j D ξ := by
    unfold exteriorPotential selectedPotential
    apply sum_congr rfl
    intro i hi
    simp only [Function.updateFinset,(mem_sdiff.mp hi).2,↓reduceDIte]
  by_cases hu : m≤SU2HaarLaplace.coordinatePotential u ∧
      exteriorPotential n j D ξ≤fraction*SU2HaarLaplace.coordinatePotential u
  · simp [fieldShellMark,quietShellMark,selectedPotential_update,hz,hu]
  · simp [fieldShellMark,quietShellMark,selectedPotential_update,hz,hu]

private lemma fieldShellMark_integrable (n j : ℕ) (fraction m : ℝ)
    (μ : Measure (NoiseConfig n j)) [IsProbabilityMeasure μ]
    (D : Finset (NoiseIndex n j)) (L : C(NoiseConfig n j,ℝ)) :
    Integrable (fieldShellMark n j fraction m D L) μ := by
  unfold fieldShellMark
  exact (ci _ L.continuous.rexp).indicator (measurable_shellSet n j fraction m D)

private lemma fieldShellMark_le_of_region (n j : ℕ) (β α : ℝ) (V : Field n)
    (ν : NoiseIndex n j→Measure SU2) [∀i,IsProbabilityMeasure (ν i)]
    (fraction m b : ℝ) (D : Finset (NoiseIndex n j)) (L : C(NoiseConfig n j,ℝ))
    (h : ∀ξ : NoiseConfig n j,
      (∫u,quietShellMark n j fraction m D ξ
        (L.comp ⟨Function.updateFinset ξ D,WilsonPinnedIntegral.continuous_updateFinset ξ D⟩) u
          ∂productRegionLaw n j β α V ν D ξ)≤b) :
    (∫w,fieldShellMark n j fraction m D L w ∂productLaw n j β α V ν)≤b := by
  apply productLaw_mark_le_of_regional n j β α V ν D
  · have hI := (ci (Measure.pi ν)
      ((fixedWeight n j β α V).continuous.mul L.continuous.rexp)).indicator
      (measurable_shellSet n j fraction m D)
    apply hI.congr (ae_of_all _ (fun w=>?_))
    by_cases hw : m≤selectedPotential D w ∧
        exteriorPotential n j D w≤fraction*selectedPotential D w
    · simp [fieldShellMark,hw]
    · simp [fieldShellMark,hw]
  · intro ξ
    simp_rw [fieldShellMark_update]
    exact h ξ

private lemma integrated_quiet_shell_mark_le {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (ν : NoiseIndex n j→Measure SU2) [∀i,IsProbabilityMeasure (ν i)] (K : ℝ)
    (D : Finset (NoiseIndex n j))
    (hK : ∀i∈D,(∫v,Real.exp (-(β*fixedNoiseRate α j/4)*potential v) ∂ν i)≤
      Real.exp K*(∫v,Real.exp (-(β*upperCoefficient α)*potential v) ∂ν i))
    (m : ℝ) (L : C(NoiseConfig n j,ℝ))
    (hLD : WilsonLocalResponse.DependsOn D L)
    (hL : ∀w,L w≤fixedCost n j β α V w/4) :
    (∫w,fieldShellMark n j (shellFraction α j) m D L w ∂productLaw n j β α V ν)≤
      Real.exp (K*D.card-β*fixedNoiseRate α j*m/4) := by
  apply fieldShellMark_le_of_region n j β α V ν (shellFraction α j) m _ D L
  intro ξ
  apply quiet_shell_mark_le hα j hβ n V hV ν K D hK ξ m
  intro u
  have he := hLD (Function.updateFinset ξ D u)
    (Function.updateFinset (collarExterior n j D ξ) D u) (fun i hi=>by
      simp only [Function.updateFinset,hi,↓reduceDIte])
  change L (Function.updateFinset ξ D u)≤_
  rw [he]
  exact hL _

def noiseSourceRate (α : ℝ) (j : ℕ) : ℝ := fixedNoiseRate α j/4

lemma noiseSourceRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<noiseSourceRate α j :=
  div_pos (fixedNoiseRate_pos hα j) (by norm_num)

private def budgetWithEntropy (α : ℝ) (j : ℕ) (K : ℝ) : ℝ :=
  1+K*shellVolume α j+(shellFraction α j)⁻¹

def shellBudget (α : ℝ) (j : ℕ) : ℝ := budgetWithEntropy α j (shellEntropy α j)

def noiseSourceEntropy (α : ℝ) (j : ℕ) : ℝ := 2*shellBudget α j+1

private lemma shellVolume_nonneg {α : ℝ} (hα : 0<α) (j : ℕ) : 0≤shellVolume α j := by
  have h:=shellSpatialRate_pos hα j
  unfold shellVolume exponentialVolumeBound
  have hp : 0≤1-Real.exp (-shellSpatialRate α j) := by
    have he:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.le)
    linarith only [he]
  positivity

private lemma budgetWithEntropy_ge_one {α : ℝ} (hα : 0<α) (j : ℕ) {K : ℝ} (hK : 0≤K) : 1≤budgetWithEntropy α j K := by
  unfold budgetWithEntropy
  have h:=mul_nonneg hK (shellVolume_nonneg hα j)
  have h':=inv_nonneg.mpr (shellFraction_pos hα j).le
  linarith only [h,h']

private lemma shellBudget_ge_one {α : ℝ} (hα : 0<α) (j : ℕ) : 1≤shellBudget α j :=
  budgetWithEntropy_ge_one hα j (shellEntropy_nonneg hα j)

lemma shellBudget_nonneg {α : ℝ} (hα : 0<α) (j : ℕ) : 0≤shellBudget α j :=
  (by norm_num : (0:ℝ)≤1).trans (shellBudget_ge_one hα j)

private lemma budgetWithEntropy_ge_work {α : ℝ} (hα : 0<α) (j : ℕ) (K : ℝ) :
    K*shellVolume α j≤budgetWithEntropy α j K := by
  unfold budgetWithEntropy
  have h := inv_nonneg.mpr (shellFraction_pos hα j).le
  linarith only [h]

private lemma budgetWithEntropy_mul_fraction_ge_one {α : ℝ} (hα : 0<α) (j : ℕ) {K : ℝ} (hK : 0≤K) :
    1≤budgetWithEntropy α j K*shellFraction α j := by
  let ε:=shellFraction α j
  have hε : 0<ε := shellFraction_pos hα j
  have hh : ε⁻¹≤budgetWithEntropy α j K := by
    unfold budgetWithEntropy
    have h:=mul_nonneg hK (shellVolume_nonneg hα j)
    linarith only [h]
  have h:=mul_le_mul_of_nonneg_right hh hε.le
  rwa [inv_mul_cancel₀ hε.ne'] at h

private lemma shell_exp_sum_le {ε v : ℝ} (hε : 0≤ε) (hv : 0≤v) (hvε : 1≤v*ε) (N : ℕ) :
    (∑r∈range N,Real.exp (-v*(1+ε)^r))≤2*Real.exp (-v) := by
  have hh (r : ℕ) :
      Real.exp (-v*(1+ε)^r)≤Real.exp (-v)*(1/2:ℝ)^r := by
    have hg:=one_add_mul_le_pow (a:=ε) (by linarith only [hε]) r
    have hs:=mul_le_mul_of_nonneg_left hg hv
    have he:=mul_le_mul_of_nonneg_right hvε (show (0:ℝ)≤r by positivity)
    have h1 : -v*(1+ε)^r≤-v+(-(r:ℝ)) := by nlinarith only [hs,he]
    apply (Real.exp_le_exp.mpr h1).trans
    rw [Real.exp_add,show -(r:ℝ)=(r:ℝ)*(-1) by ring,Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply pow_le_pow_left₀ (Real.exp_pos _).le _ r
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤Real.exp 1 by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1)
  apply (sum_le_sum (s:=range N) (fun r _=>hh r)).trans
  rw [←mul_sum,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have he:=geom_sum_mul_neg (1/2:ℝ) N
  nlinarith only [he,pow_nonneg (by norm_num : (0:ℝ)≤1/2) N]

private lemma exponential_source_of_shells (n j : ℕ)
    (μ : Measure (NoiseConfig n j)) [IsProbabilityMeasure μ]
    (S : Finset (NoiseIndex n j)) (L : C(NoiseConfig n j,ℝ))
    {a m ε v : ℝ} (ha : 0≤a) (hm : 0≤m) (hε : 0<ε)
    (hv : 1≤v) (hvε : 1≤v*ε)
    (hLin : ∀w,L w≤a*selectedPotential S w)
    (R : ℕ)
    (hCover : ∀w : NoiseConfig n j,m≤selectedPotential S w →
      ∃r∈range (R+1),(1+ε)^r*m≤selectedPotential (shellSet n j S r) w ∧
        exteriorPotential n j (shellSet n j S r) w≤ε*selectedPotential (shellSet n j S r) w)
    (hShell : ∀r∈range (R+1),
      (∫w,fieldShellMark n j ε ((1+ε)^r*m) (shellSet n j S r) L w ∂μ)≤Real.exp (-v*(1+ε)^r)) :
    (∫w,Real.exp (L w) ∂μ)≤Real.exp (a*m+1) := by
  let D (r : ℕ) := shellSet n j S r
  let F (r : ℕ) := fieldShellMark n j ε ((1+ε)^r*m) (D r) L
  let b := a*m
  have hb0 : 0≤b := mul_nonneg ha hm
  have cover (w : NoiseConfig n j) :
      Real.exp (L w)≤Real.exp b+∑r∈range (R+1),F r w := by
    by_cases hw : m≤selectedPotential S w
    · obtain ⟨r,hr,hM,hQ⟩:=hCover w hw
      have he : F r w=Real.exp (L w) := by
        unfold F fieldShellMark
        exact Set.indicator_of_mem
          (s:={u : NoiseConfig n j | (1+ε)^r*m≤selectedPotential (D r) u ∧
            exteriorPotential n j (D r) u≤ε*selectedPotential (D r) u})
          (a:=w) ⟨hM,hQ⟩ _
      rw [←he]
      exact (single_le_sum (f:=fun k=>F k w)
        (fun k _=>fieldShellMark_nonneg n j ε ((1+ε)^k*m) (D k) L w) hr).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    · have hb : Real.exp (L w)≤Real.exp b := by
        apply Real.exp_le_exp.mpr
        change L w ≤ a*m
        exact (hLin w).trans (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hw)) (by positivity))
      exact hb.trans (le_add_of_nonneg_right (sum_nonneg (fun k _=>
        fieldShellMark_nonneg n j ε ((1+ε)^k*m) (D k) L w)))
  have hI (r : ℕ) : Integrable (F r) μ := fieldShellMark_integrable n j ε ((1+ε)^r*m) μ (D r) L
  have hsum : Integrable (fun w=>∑r∈range (R+1),F r w) μ :=
    integrable_finsetSum _ (fun r _=>hI r)
  have hi := integral_mono (μ:=μ)
    (ci μ L.continuous.rexp)
    ((integrable_const (Real.exp b)).add hsum) cover
  change (∫w,Real.exp (L w) ∂μ)≤
    ∫w,Real.exp b+∑r∈range (R+1),F r w ∂μ at hi
  rw [integral_add (integrable_const _) hsum,integral_finsetSum _ (fun r _=>hI r)] at hi
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hi
  have hh:=shell_exp_sum_le hε.le (by linarith only [hv]) hvε (R+1)
  have ht:=sum_le_sum (s:=range (R+1)) (fun r hr=>hShell r hr)
  have hd : 2*Real.exp (-v)≤1 := by
    have h:=(Real.exp_le_exp.mpr (show -v≤-1 by linarith only [hv]))
    rw [Real.exp_neg (1:ℝ)] at h
    have h' : (Real.exp 1)⁻¹≤1/2 := by
      have he : (2:ℝ)≤Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) he
    linarith only [h.trans h']
  apply hi.trans ((add_le_add_right ((ht.trans hh).trans hd) _).trans _)
  have hv0 : 1≤Real.exp b := Real.one_le_exp hb0
  have hfin : Real.exp b+1≤Real.exp (b+1) := by
    rw [Real.exp_add]
    nlinarith only [hv0,mul_le_mul_of_nonneg_left (show (2:ℝ)≤Real.exp 1 by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1) (Real.exp_pos b).le]
  exact hfin

private theorem product_flat_supported_source_of_shells {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (ν : NoiseIndex n j→Measure SU2) [∀i,IsProbabilityMeasure (ν i)] {K : ℝ} (hK₀ : 0≤K)
    (S : Finset (NoiseIndex n j)) (L : C(NoiseConfig n j,ℝ))
    (hLS : WilsonLocalResponse.DependsOn S L)
    {a : ℝ} (ha : 0≤a) (hLin : ∀w,L w≤β*a*selectedPotential S w)
    (hL : ∀w,L w≤fixedCost n j β α V w/4)
    (m₀ : ℝ) (hM : 8*budgetWithEntropy α j K/(β*fixedNoiseRate α j)≤m₀)
    (hShell : S.Nonempty → ∃ R : ℕ,
      (∀ r ≤ R, ∀ i ∈ shellSet n j S r,
        (∫v,Real.exp (-(β*fixedNoiseRate α j/4)*potential v) ∂ν i)≤
          Real.exp K*(∫v,Real.exp (-(β*upperCoefficient α)*potential v) ∂ν i)) ∧
      ∀ w : NoiseConfig n j,
        m₀*S.card≤selectedPotential S w →
        ∃ r ∈ range (R+1), (1+shellFraction α j)^r*
          (m₀*S.card)≤
            selectedPotential (shellSet n j S r) w ∧
          exteriorPotential n j (shellSet n j S r) w≤
            shellFraction α j*selectedPotential (shellSet n j S r) w) :
    (∫w,Real.exp (L w) ∂productLaw n j β α V ν)≤
      Real.exp ((β*a*m₀+1)*S.card) := by
  by_cases hS : S.Nonempty
  · obtain ⟨R,hK,hCover⟩ := hShell hS
    let μ:=productLaw n j β α V ν
    let c:=fixedNoiseRate α j
    let ε:=shellFraction α j
    let v:=budgetWithEntropy α j K*(S.card:ℝ)
    let m:=m₀*(S.card:ℝ)
    let D (r : ℕ) := shellSet n j S r
    let F (r : ℕ) := fieldShellMark n j ε ((1+ε)^r*m) (D r) L
    have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
    have hc : 0<c := fixedNoiseRate_pos hα j
    have hε : 0<ε := shellFraction_pos hα j
    have hS' : (1:ℝ)≤S.card := by exact_mod_cast hS.card_pos
    have hv : 1≤v :=
      (budgetWithEntropy_ge_one hα j hK₀).trans (le_mul_of_one_le_right (by linarith only [budgetWithEntropy_ge_one hα j hK₀]) hS')
    have hvε : 1≤v*ε := by
      have ht:=mul_le_mul_of_nonneg_right (budgetWithEntropy_mul_fraction_ge_one hα j hK₀)
        (show (0:ℝ)≤S.card by positivity)
      change 1*(S.card:ℝ)≤(budgetWithEntropy α j K*ε)*S.card at ht
      change 1≤(budgetWithEntropy α j K*S.card)*ε
      nlinarith only [ht,hS']
    have hdiv : 8*v/(β*c)≤m := by
      calc
        _ = (8*budgetWithEntropy α j K/(β*fixedNoiseRate α j))*(S.card:ℝ) := by
          dsimp only [v,c]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)
    have hmul := (div_le_iff₀ (mul_pos hβ' hc)).mp hdiv
    have hcm : 2*v≤β*c*m/4 := by linarith only [hmul]
    have hm0 : 0≤m := (by positivity : 0≤8*v/(β*c)).trans hdiv
    have hwork (r : ℕ) : K*(D r).card≤v*(1+ε)^r := by
      have hh:=mul_le_mul_of_nonneg_left (shellSet_card_le hα n j S r) hK₀
      have h':=(mul_le_mul_of_nonneg_right (budgetWithEntropy_ge_work hα j K)
        (show 0≤(S.card:ℝ)*(1+ε)^r by positivity))
      change K*(D r).card≤v*(1+ε)^r
      dsimp only [v,ε] at *
      convert hh.trans _ using 1
      nlinarith only [h']
    have hF (r : ℕ) (hr : r ∈ range (R+1)) : (∫w,F r w ∂μ)≤Real.exp (-v*(1+ε)^r) := by
      have hD : WilsonLocalResponse.DependsOn (D r) L := fun w z h=>
        hLS w z (fun i hi=>h i (subset_shellSet n j S r hi))
      apply (integrated_quiet_shell_mark_le hα j hβ n V hV ν K (D r)
        (hK r (by have h := mem_range.mp hr; omega)) ((1+ε)^r*m) L hD hL).trans
      apply Real.exp_le_exp.mpr
      have he : 2*v*(1+ε)^r ≤ β*fixedNoiseRate α j*((1+ε)^r*m)/4 := by
        change _ ≤ β*c*((1+ε)^r*m)/4
        exact (mul_le_mul_of_nonneg_right hcm (by positivity)).trans_eq (by ring)
      linarith only [hwork r,he]
    have hμ : IsProbabilityMeasure μ := productLaw_probability n j β α V ν
    have he := exponential_source_of_shells n j μ S L (mul_nonneg hβ'.le ha) hm0 hε hv hvε
      hLin R hCover hF
    apply he.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [m]
    nlinarith only [hS']
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [he,card_empty,Nat.cast_zero,mul_zero,Real.exp_zero]
    have hμ := productLaw_probability n j β α V ν
    calc
      _≤∫w : NoiseConfig n j,(1:ℝ) ∂productLaw n j β α V ν := by
        apply integral_mono (ci _ L.continuous.rexp) (integrable_const _)
        intro w
        apply Real.exp_le_one_iff.mpr
        simpa only [he,selectedPotential,sum_empty,mul_zero] using hLin w
      _=1 := by simp

private theorem product_flat_supported_source {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (ν : NoiseIndex n j→Measure SU2) [∀i,IsProbabilityMeasure (ν i)] {K : ℝ} (hK₀ : 0≤K)
    (hK : ∀i,(∫v,Real.exp (-(β*fixedNoiseRate α j/4)*potential v) ∂ν i)≤
      Real.exp K*(∫v,Real.exp (-(β*upperCoefficient α)*potential v) ∂ν i))
    (S : Finset (NoiseIndex n j)) (L : C(NoiseConfig n j,ℝ))
    (hLS : WilsonLocalResponse.DependsOn S L)
    {a : ℝ} (ha : 0≤a) (hLin : ∀w,L w≤β*a*selectedPotential S w)
    (hL : ∀w,L w≤fixedCost n j β α V w/4) :
    (∫w,Real.exp (L w) ∂productLaw n j β α V ν)≤
      Real.exp ((8*a*budgetWithEntropy α j K/fixedNoiseRate α j+1)*S.card) := by
  let m := 8*budgetWithEntropy α j K/(β*fixedNoiseRate α j)
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have h := product_flat_supported_source_of_shells hα j hβ n V hV ν hK₀ S L hLS
    ha hLin hL m le_rfl (by
      intro hS
      obtain ⟨R,hR⟩ := shellSet_exhausts n j S hS
      refine ⟨R, (fun _ _ i _ => hK i), ?_⟩
      intro w hm
      exact find_quiet_shell n j S hR (shellFraction_pos hα j).le w hm)
  have he : β*a*m=8*a*budgetWithEntropy α j K/fixedNoiseRate α j := by
    dsimp only [m]
    field_simp [hβ'.ne', (fixedNoiseRate_pos hα j).ne']
  simpa only [he] using h

/-- A supported exponential source under the actual full-Haar Wilson
history at a flat retained field. The constants precede the torus and
the selected rooted coordinates. They retain their dependence on depth.
The shell is chosen from the configuration, then its exact normalized
regional law is integrated with its actual exterior distribution. -/
theorem fixed_flat_supported_source {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (NoiseIndex n j)) (L : C(NoiseConfig n j,ℝ))
    (hLS : WilsonLocalResponse.DependsOn S L)
    {a : ℝ} (ha : 0≤a) (hLin : ∀w,L w≤β*a*selectedPotential S w)
    (hL : ∀w,L w≤fixedCost n j β α V w/4) :
    (∫w,Real.exp (L w) ∂fixedLaw n j β α V)≤
      Real.exp ((8*a*shellBudget α j/fixedNoiseRate α j+1)*S.card) := by
  have hb:=(historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have h:=product_flat_supported_source hα j hβ n V hV (fun _=>volume)
    (shellEntropy_nonneg hα j) (fun _=>oneLink_shell_ratio hα hb j) S L hLS ha hLin hL
  simpa only [productLaw,←MeasureTheory.volume_pi,fixedLaw,shellBudget] using h

private def pinnedReference {ι : Type*} (P : Finset ι) (b : ι→SU2) (i : ι) : Measure SU2 :=
  if i∈P then Measure.dirac (b i) else volume

private instance pinnedReference_probability {ι : Type*} (P : Finset ι) (b : ι→SU2) (i : ι) :
    IsProbabilityMeasure (pinnedReference P b i) := by
  unfold pinnedReference
  split <;> infer_instance

/-- Exact rooted posterior with the coordinates in `P` held at `b`
and all other coordinates integrated over Haar. -/
def pinnedLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) : Measure (NoiseConfig n j) :=
  productLaw n j β α V (pinnedReference P b)

instance pinnedLaw_probability (n j : ℕ) (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) :
    IsProbabilityMeasure (pinnedLaw n j β α V P b) :=
  productLaw_probability n j β α V (pinnedReference P b)

@[simp] lemma pinnedLaw_empty (n j : ℕ) (β α : ℝ) (V : Field n) (b : NoiseConfig n j) :
    pinnedLaw n j β α V ∅ b=fixedLaw n j β α V := by
  have he : pinnedReference (∅ : Finset (NoiseIndex n j)) b=(fun _=>volume) := by
    funext i
    simp [pinnedReference]
  simp only [pinnedLaw,productLaw,he,←MeasureTheory.volume_pi,fixedLaw]

private lemma measurePreserving_pin_reference {ι : Type*} [Fintype ι]
    (P : Finset ι) (b : ι→SU2) :
    MeasurePreserving (WilsonPinnedIntegral.pin P b) (volume : Measure (ι→SU2))
      (Measure.pi (pinnedReference P b)) := by
  let f (i : ι) (v : SU2) := if i∈P then b i else v
  have hf (i : ι) : MeasurePreserving (f i) (volume : Measure SU2) (pinnedReference P b i) := by
    by_cases hi : i∈P
    · simpa only [f,pinnedReference,hi,ite_true] using
        (⟨measurable_const,by rw [Measure.map_const,measure_univ,one_smul]⟩ :
          MeasurePreserving (fun _ : SU2=>b i) volume (Measure.dirac (b i)))
    · simp only [f,pinnedReference,hi,ite_false]
      exact ⟨measurable_id,Measure.map_id⟩
  rw [MeasureTheory.volume_pi]
  exact measurePreserving_pi (fun _=>volume) (pinnedReference P b) hf

/-- The mixed product representation is exactly integration over the
complementary Haar variables, with the literal pinned partition. -/
theorem integral_pinnedLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (F : NoiseConfig n j→ℝ)
    (hF : Measurable F) :
    let W := fixedWeight n j β α V
    let u := WilsonPinnedIntegral.fill P b
    (∫w,F w ∂pinnedLaw n j β α V P b)=
      (∫v,W (u v)*F (u v) ∂Measure.pi (fun _ : {i : NoiseIndex n j // i∉P}=>volume))/
        (∫v,W (u v) ∂Measure.pi (fun _ : {i : NoiseIndex n j // i∉P}=>volume)) := by
  let W:=fixedWeight n j β α V
  have hW (w : NoiseConfig n j) : 0<W w := fixedWeight_pos n j β α V w
  have h:=measurePreserving_pin_reference P b
  have hint (G : NoiseConfig n j→ℝ) (hG : Measurable G) :
      (∫w,G w ∂Measure.pi (pinnedReference P b))=
        ∫v,G (WilsonPinnedIntegral.fill P b v) ∂Measure.pi (fun _ : {i : NoiseIndex n j // i∉P}=>volume) := by
    rw [←h.map_eq,integral_map h.measurable.aemeasurable hG.aestronglyMeasurable,MeasureTheory.volume_pi]
    exact WilsonPinnedIntegral.integral_pin volume P b G
  rw [pinnedLaw,productLaw,normalizedLaw_eq_tilted_log _ _ hW,integral_tilted]
  simp only [Real.exp_log (hW _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rw [hint (fun w=>W w*F w) (W.continuous.measurable.mul hF),hint W W.continuous.measurable]

def pinnedShellBudget (α : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  budgetWithEntropy α j (shellEntropy α j+upperCoefficient α*u)

@[simp] lemma pinnedShellBudget_zero (α : ℝ) (j : ℕ) :
    pinnedShellBudget α j 0 = shellBudget α j := by simp [pinnedShellBudget,shellBudget]

private lemma pinned_root_laplace_ratio {a C β u : ℝ} (ha : 0<a) (haC : a≤C)
    (hβ : 0<β) (n j : ℕ) (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (hu : 0≤u) (i : NoiseIndex n j) (hpin : i∈P → β*potential (b i)≤u) :
    (∫v,Real.exp (-(β*a)*potential v) ∂pinnedReference P b i) ≤
      Real.exp (8*Real.log (C/a)+C*u)*
        (∫v,Real.exp (-(β*C)*potential v) ∂pinnedReference P b i) := by
  have hC := ha.trans_le haC
  have hK : 0≤8*Real.log (C/a) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using haC)))
  by_cases hi : i∈P
  · simp only [pinnedReference,hi,ite_true,integral_dirac]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hpin hi) hC.le
    have hA := mul_nonneg (mul_nonneg hβ.le ha.le) (potential_bounds (b i)).1
    nlinarith only [hh,hA,hK]
  · simp only [pinnedReference,hi,ite_false]
    refine (oneLink_laplace_ratio ha haC hβ).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hC.le hu)))
      (oneLinkPartition_pos _).le

private lemma pinned_root_shell_ratio {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : 0<β) (n : ℕ) (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (hu : 0≤u) (i : NoiseIndex n j) (hpin : i∈P → β*potential (b i)≤u) :
    (∫v,Real.exp (-(β*fixedNoiseRate α j/4)*potential v) ∂pinnedReference P b i) ≤
      Real.exp (shellEntropy α j+upperCoefficient α*u)*
        (∫v,Real.exp (-(β*upperCoefficient α)*potential v) ∂pinnedReference P b i) := by
  have ha : 0<fixedNoiseRate α j/4 := by positivity [fixedNoiseRate_pos hα j]
  have hW : fixedNoiseRate α j/4≤upperCoefficient α := by
    have hl := fixedNoiseRate_le_one hα j
    unfold upperCoefficient vacuumCoefficient
    linarith only [hα,hl]
  have h := pinned_root_laplace_ratio ha hW hβ n j P b hu i hpin
  rwa [show β*(fixedNoiseRate α j/4)=β*fixedNoiseRate α j/4 by ring,
    show 8*Real.log (upperCoefficient α/(fixedNoiseRate α j/4))=shellEntropy α j by
      unfold shellEntropy
      congr 2
      field_simp] at h

/-- Holding any number of roots with `β * potential (b i) ≤ u` adds
at most `upperCoefficient α * u` to the entropy per integrated coordinate.
At aligned pins the entropy is the same as in the full posterior. -/
theorem pinned_flat_supported_source {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n) (hV : totalAction n V=0)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (hu : 0≤u)
    (hpin : ∀i∈P,β*potential (b i)≤u)
    (S : Finset (NoiseIndex n j)) (L : C(NoiseConfig n j,ℝ))
    (hLS : WilsonLocalResponse.DependsOn S L)
    {a : ℝ} (ha : 0≤a) (hLin : ∀w,L w≤β*a*selectedPotential S w)
    (hL : ∀w,L w≤fixedCost n j β α V w/4) :
    (∫w,Real.exp (L w) ∂pinnedLaw n j β α V P b)≤
      Real.exp ((8*a*pinnedShellBudget α j u/fixedNoiseRate α j+1)*S.card) := by
  let C:=upperCoefficient α
  let K:=shellEntropy α j+C*u
  have hC := upperCoefficient_pos hα
  have hK : 0≤K := add_nonneg (shellEntropy_nonneg hα j) (mul_nonneg hC.le hu)
  have hb:=(historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  apply product_flat_supported_source hα j hβ n V hV (pinnedReference P b) hK _ S L hLS ha hLin hL
  intro i
  exact pinned_root_shell_ratio hα j hb n P b hu i (hpin i)

/-- A radius in four-link shells for searching for a quiet collar. The
argument is the potential threshold per root of the original core. -/
def shellBufferRadius (α : ℝ) (j : ℕ) (m : ℝ) : ℕ :=
  ⌈Real.log (1+2*shellVolumeHalfRate α j/m)/(2*shellSpatialRate α j)⌉₊

lemma shellBufferRadius_spec {α m : ℝ} (hα : 0<α) (j : ℕ) (hm : 0<m) :
    2*shellVolumeHalfRate α j <
      m*Real.exp (2*shellSpatialRate α j*shellBufferRadius α j m) := by
  let A := 2*shellVolumeHalfRate α j
  let q := 2*shellSpatialRate α j
  have hq : 0<q := by dsimp only [q]; positivity [shellSpatialRate_pos hα j]
  have hA : 0≤A := by dsimp only [A,shellVolumeHalfRate,exponentialVolumeBound]; positivity
  have hlog : 0<1+A/m := by positivity
  have hR : Real.log (1+A/m) ≤ q*(shellBufferRadius α j m:ℝ) := by
    have h : Real.log (1+A/m)/q ≤ (shellBufferRadius α j m:ℝ) := Nat.le_ceil _
    exact ((div_le_iff₀ hq).mp h).trans_eq (mul_comm _ _)
  have hpay := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR) hm.le
  rw [Real.exp_log hlog,show m*(1+A/m)=m+A by field_simp [hm.ne']] at hpay
  exact (show A<m+A by linarith).trans_le hpay

private lemma shell_pins_thermal {α β u : ℝ} (hα : 0<α) (j : ℕ) (hβ : 0<β)
    (n : ℕ) (P S : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (hu : 0≤u) {R : ℕ}
    (hpin : ∀i∈P, ∀k∈S, dist (origin n j k) (origin n j i)≤4*(R:ℝ) → β*potential (b i)≤u)
    {r : ℕ} (hr : r≤R) (i : NoiseIndex n j) (hi : i∈shellSet n j S r) :
    (∫v,Real.exp (-(β*fixedNoiseRate α j/4)*potential v) ∂pinnedReference P b i) ≤
      Real.exp (shellEntropy α j+upperCoefficient α*u)*
        (∫v,Real.exp (-(β*upperCoefficient α)*potential v) ∂pinnedReference P b i) := by
  apply pinned_root_shell_ratio hα j hβ n P b hu i
  intro hp
  obtain ⟨k,hk,hd⟩ := (mem_filter.mp hi).2
  exact hpin i hp k hk (hd.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)))

/-- The actual normalized full-Haar source obeys the local entropy bound
when only pins in a finite buffer of the source are thermally small.
The prescribed fields beyond the buffer are arbitrary. -/
theorem pinned_flat_supported_source_of_buffer {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (hu : 0≤u) (R : ℕ)
    (m : ℝ) (hM : 8*pinnedShellBudget α j u/(β*fixedNoiseRate α j)≤m)
    (hR : 2*shellVolumeHalfRate α j < m*Real.exp (2*shellSpatialRate α j*R))
    (n : ℕ) (V : Field n) (hV : totalAction n V=0)
    (P S : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (hpin : ∀i∈P, ∀k∈S, dist (origin n j k) (origin n j i)≤4*(R:ℝ) → β*potential (b i)≤u)
    (L : C(NoiseConfig n j,ℝ)) (hLS : WilsonLocalResponse.DependsOn S L)
    {a : ℝ} (ha : 0≤a) (hLin : ∀w,L w≤β*a*selectedPotential S w)
    (hL : ∀w,L w≤fixedCost n j β α V w/4) :
    (∫w,Real.exp (L w) ∂pinnedLaw n j β α V P b)≤
      Real.exp ((β*a*m+1)*S.card) := by
  let K := shellEntropy α j+upperCoefficient α*u
  have hK : 0≤K := add_nonneg (shellEntropy_nonneg hα j)
    (mul_nonneg (upperCoefficient_pos hα).le hu)
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  apply product_flat_supported_source_of_shells hα j hβ n V hV (pinnedReference P b) hK S L hLS
    ha hLin hL m hM
  intro hS
  refine ⟨R, ?_, ?_⟩
  · intro r hr i hi
    exact shell_pins_thermal hα j hβ' n P S b hu hpin hr i hi
  · intro w hw
    have hC : 0<(S.card:ℝ) := by exact_mod_cast hS.card_pos
    have hc := mul_lt_mul_of_pos_right hR hC
    have hz : m*Real.exp (2*shellSpatialRate α j*R)*(S.card:ℝ) =
        (m*S.card)*Real.exp (2*shellSpatialRate α j*R) := by ring
    rw [hz] at hc
    obtain ⟨r,hr,hm,hq⟩ :=
      find_quiet_shell_of_buffer hα n j S R hc w hw
    exact ⟨r,mem_range.mpr (by have hh := mem_range.mp hr; omega),hm,hq⟩

private theorem pinned_flat_local_moment_at_threshold {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (hu : 0≤u)
    (R : ℕ) (m : ℝ)
    (hM : 8*pinnedShellBudget α j u/(β*fixedNoiseRate α j)≤m)
    (hR : 2*shellVolumeHalfRate α j<m*Real.exp (2*shellSpatialRate α j*R))
    (n : ℕ) (V : Field n) (hV : totalAction n V=0)
    (P S : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (hpin : ∀i∈P, ∀k∈S, dist (origin n j k) (origin n j i)≤4*(R:ℝ)→β*potential (b i)≤u) :
    (∫w,Real.exp (β*noiseSourceRate α j*selectedPotential S w) ∂pinnedLaw n j β α V P b)≤
      Real.exp ((β*noiseSourceRate α j*m+1)*S.card) := by
  let L : C(NoiseConfig n j,ℝ) :=
    ⟨fun w=>β*noiseSourceRate α j*selectedPotential S w,by fun_prop⟩
  have hdep : WilsonLocalResponse.DependsOn S L := by
    intro w z h
    have he : selectedPotential S w=selectedPotential S z :=
      sum_congr rfl (fun i hi=>congrArg SU2WilsonBlockIntegration.potential (h i hi))
    change β*noiseSourceRate α j*selectedPotential S w=
      β*noiseSourceRate α j*selectedPotential S z
    rw [he]
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have ha := noiseSourceRate_pos hα j
  have hL (w : NoiseConfig n j) : L w≤fixedCost n j β α V w/4 := by
    have he : selectedPotential S w≤noisePotential n j w := selectedPotential_le (subset_univ _) w
    have ht := mul_le_mul_of_nonneg_left he (mul_nonneg hβ'.le ha.le)
    have hd := fixedCost_potential_lower hα hβ' n j V w
    change β*(fixedNoiseRate α j/4)*selectedPotential S w≤_
    unfold noiseSourceRate at ht
    linarith only [ht,hd]
  exact pinned_flat_supported_source_of_buffer hα j hβ hu R m hM hR n V hV P S b hpin
    L hdep ha.le (fun _=>le_rfl) hL

/-- At the existing source rate, even arbitrary far pins preserve the same
selected-root entropy as when all pins are thermally small. -/
theorem pinned_flat_local_exponential_moment_buffer {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (hu : 0≤u)
    (n : ℕ) (V : Field n) (hV : totalAction n V=0)
    (P S : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (hpin : ∀i∈P, ∀k∈S, dist (origin n j k) (origin n j i)≤
      4*(shellBufferRadius α j (8*pinnedShellBudget α j u/(β*fixedNoiseRate α j)):ℝ) →
        β*potential (b i)≤u) :
    (∫w,Real.exp (β*noiseSourceRate α j*selectedPotential S w) ∂pinnedLaw n j β α V P b) ≤
      Real.exp ((2*pinnedShellBudget α j u+1)*S.card) := by
  let m := 8*pinnedShellBudget α j u/(β*fixedNoiseRate α j)
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have hc := fixedNoiseRate_pos hα j
  have hB : 1≤pinnedShellBudget α j u :=
    budgetWithEntropy_ge_one hα j (add_nonneg (shellEntropy_nonneg hα j)
      (mul_nonneg (upperCoefficient_pos hα).le hu))
  have hm : 0<m := by dsimp only [m]; positivity
  have hR := shellBufferRadius_spec hα j hm
  have h := pinned_flat_local_moment_at_threshold hα j hβ hu _ m le_rfl hR n V hV P S b hpin
  have he : β*noiseSourceRate α j*m=2*pinnedShellBudget α j u := by
    dsimp only [m,noiseSourceRate]
    field_simp [hβ'.ne',hc.ne']
    ring
  simpa only [he] using h

/-- A rooted-potential moment on the actual pinned flat-retained posterior. -/
theorem pinned_flat_local_exponential_moment {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (hu : 0≤u)
    (hpin : ∀i∈P,β*potential (b i)≤u) (S : Finset (NoiseIndex n j)) :
    (∫w,Real.exp (β*noiseSourceRate α j*selectedPotential S w) ∂pinnedLaw n j β α V P b)≤
      Real.exp ((2*pinnedShellBudget α j u+1)*S.card) := by
  exact pinned_flat_local_exponential_moment_buffer hα j hβ hu n V hV P S b
    (fun i hi _ _ _=>hpin i hi)

/-- The possible contribution of the last shell to the potential threshold
per root of the core, with outer pins held fixed. -/
def shellBoundaryLoss (α : ℝ) (j R : ℕ) : ℝ :=
  2*shellVolumeHalfRate α j*Real.exp (-(2*shellSpatialRate α j*R))

lemma shellBoundaryLoss_nonneg (α : ℝ) (j R : ℕ) : 0≤shellBoundaryLoss α j R := by
  unfold shellBoundaryLoss shellVolumeHalfRate exponentialVolumeBound
  positivity

/-- The actual conditional exponential moment with arbitrary far pins.
The normalized local entropy is unchanged and the added potential
threshold per root decays exponentially in the buffer radius. -/
theorem pinned_flat_local_exponential_moment_boundary {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (hu : 0≤u) (R : ℕ)
    (n : ℕ) (V : Field n) (hV : totalAction n V=0)
    (P S : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (hpin : ∀i∈P, ∀k∈S, dist (origin n j k) (origin n j i)≤4*(R:ℝ)→β*potential (b i)≤u) :
    (∫w,Real.exp (β*noiseSourceRate α j*selectedPotential S w) ∂pinnedLaw n j β α V P b)≤
      Real.exp ((2*pinnedShellBudget α j u+1+β*noiseSourceRate α j*shellBoundaryLoss α j R)*S.card) := by
  let m₀ := 8*pinnedShellBudget α j u/(β*fixedNoiseRate α j)
  let m := m₀+shellBoundaryLoss α j R
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have hc := fixedNoiseRate_pos hα j
  have hB : 1≤pinnedShellBudget α j u :=
    budgetWithEntropy_ge_one hα j (add_nonneg (shellEntropy_nonneg hα j)
      (mul_nonneg (upperCoefficient_pos hα).le hu))
  have hm : 0<m₀ := by dsimp only [m₀]; positivity
  have hM : m₀≤m := le_add_of_nonneg_right (shellBoundaryLoss_nonneg α j R)
  have hR : 2*shellVolumeHalfRate α j < m*Real.exp (2*shellSpatialRate α j*R) := by
    calc
      _ = shellBoundaryLoss α j R*Real.exp (2*shellSpatialRate α j*R) := by
        rw [shellBoundaryLoss,mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
      _ < _ := mul_lt_mul_of_pos_right (lt_add_of_pos_left _ hm) (Real.exp_pos _)
  have h := pinned_flat_local_moment_at_threshold hα j hβ hu R m hM hR n V hV P S b hpin
  have he : β*noiseSourceRate α j*m₀=2*pinnedShellBudget α j u := by
    dsimp only [m₀,noiseSourceRate]
    field_simp [hβ'.ne',hc.ne']
    ring
  dsimp only [m] at h
  rw [mul_add,he,add_right_comm] at h
  exact h

/-- The corresponding tail for the rooted potential under the very same
normalized pinned Wilson law and arbitrary data beyond the buffer. -/
theorem pinned_flat_potential_tail_boundary {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (hu : 0≤u) (R : ℕ)
    (n : ℕ) (V : Field n) (hV : totalAction n V=0)
    (P S : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (hpin : ∀i∈P, ∀k∈S, dist (origin n j k) (origin n j i)≤4*(R:ℝ)→β*potential (b i)≤u)
    (m : ℝ) :
    (pinnedLaw n j β α V P b).real {w | m≤selectedPotential S w} ≤
      Real.exp ((2*pinnedShellBudget α j u+1+β*noiseSourceRate α j*shellBoundaryLoss α j R)*S.card
        -β*noiseSourceRate α j*m) := by
  let μ := pinnedLaw n j β α V P b
  let Q := {w : NoiseConfig n j | m≤selectedPotential S w}
  let t := β*noiseSourceRate α j
  let f (w : NoiseConfig n j) := Real.exp (t*selectedPotential S w)
  have hb := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have ht : 0≤t := mul_nonneg hb.le (noiseSourceRate_pos hα j).le
  have hQ : MeasurableSet Q := measurableSet_le measurable_const (continuous_selectedPotential S).measurable
  have hI : Integrable f μ :=
    ci μ (Real.continuous_exp.comp (continuous_const.mul (continuous_selectedPotential S)))
  have hbound (w : NoiseConfig n j) : Q.indicator (fun _=> (1:ℝ)) w ≤ Real.exp (-(t*m))*f w := by
    rw [show Real.exp (-(t*m))*f w = Real.exp (-(t*m)+t*selectedPotential S w) by rw [←Real.exp_add]]
    by_cases hw : w∈Q
    · rw [Set.indicator_of_mem hw]
      have h := mul_le_mul_of_nonneg_left (show m≤selectedPotential S w from hw) ht
      exact Real.one_le_exp (by linarith)
    · rw [Set.indicator_of_notMem hw]
      exact (Real.exp_pos _).le
  have h := integral_mono ((integrable_const (1:ℝ)).indicator hQ) (hI.const_mul _) hbound
  rw [integral_indicator_const _ hQ,smul_eq_mul,mul_one,integral_const_mul] at h
  have hM := pinned_flat_local_exponential_moment_boundary hα j hβ hu R n V hV P S b hpin
  refine h.trans ((mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le).trans_eq ?_)
  rw [←Real.exp_add]
  congr 1
  dsimp only [t]
  ring

lemma shellBoundaryLoss_lt_at_buffer {α m : ℝ} (hα : 0<α) (j : ℕ) (hm : 0<m) :
    shellBoundaryLoss α j (shellBufferRadius α j m)<m := by
  rw [shellBoundaryLoss,Real.exp_neg,←div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (shellBufferRadius_spec hα j hm)

/-- A fixed potential threshold per root admits a buffer independent of
the inverse coupling. The positive energy paid by the tail remains
proportional to that coupling. -/
theorem pinned_flat_potential_per_root_tail {α β u θ : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (hu : 0≤u) (hθ : 0<θ)
    (n : ℕ) (V : Field n) (hV : totalAction n V=0)
    (P S : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (hpin : ∀i∈P, ∀k∈S, dist (origin n j k) (origin n j i)≤
      4*(shellBufferRadius α j (θ/2):ℝ)→β*potential (b i)≤u) :
    (pinnedLaw n j β α V P b).real {w | θ*S.card≤selectedPotential S w} ≤
      Real.exp ((2*pinnedShellBudget α j u+1-β*noiseSourceRate α j*θ/2)*S.card) := by
  let R := shellBufferRadius α j (θ/2)
  let t := β*noiseSourceRate α j
  have hb := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have hδ : shellBoundaryLoss α j R≤θ/2 := (shellBoundaryLoss_lt_at_buffer hα j (by positivity)).le
  have h := pinned_flat_potential_tail_boundary hα j hβ hu R n V hV P S b hpin (θ*S.card)
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hprod := mul_le_mul_of_nonneg_left hδ (show 0≤t from
    mul_nonneg hb.le (noiseSourceRate_pos hα j).le)
  exact (mul_le_mul_of_nonneg_right
    (show 2*pinnedShellBudget α j u+1+t*shellBoundaryLoss α j R-t*θ ≤
      2*pinnedShellBudget α j u+1-t*θ/2 by linarith)
    (Nat.cast_nonneg S.card)).trans_eq' (by ring)

/-- A selected-set exponential moment for rooted noise under the actual
full-Haar posterior at a flat retained field. -/
theorem fixed_flat_local_exponential_moment {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (NoiseIndex n j)) :
    (∫w,Real.exp (β*noiseSourceRate α j*selectedPotential S w) ∂fixedLaw n j β α V)≤
      Real.exp (noiseSourceEntropy α j*S.card) := by
  simpa only [pinnedLaw_empty,pinnedShellBudget_zero,noiseSourceEntropy] using
    pinned_flat_local_exponential_moment hα j hβ n V hV ∅ 1 (le_refl (0:ℝ))
      (fun _ hi=>False.elim (notMem_empty _ hi)) S

section CurvedRetention

/-- The rooted potential tilt rate at fixed history depth. -/
def curvedNoiseSourceRate (α : ℝ) (j : ℕ) : ℝ :=
  (confinementFactor α j)⁻¹/4

lemma curvedNoiseSourceRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) :
    0<curvedNoiseSourceRate α j :=
  div_pos (inv_pos.mpr (confinementFactor_pos hα j)) (by norm_num)

private lemma curvedNoiseSourceRate_le_upper {α : ℝ} (hα : 0<α) (j : ℕ) :
    curvedNoiseSourceRate α j≤upperCostFactor α := by
  have h : 1/confinementFactor α j≤1 :=
    (div_le_iff₀ (confinementFactor_pos hα j)).mpr
      (by simpa only [one_mul] using confinementFactor_one_le hα j)
  unfold curvedNoiseSourceRate upperCostFactor
  rw [←one_div]
  linarith only [h,hα]

def curvedShellFraction (α : ℝ) (j : ℕ) : ℝ :=
  curvedNoiseSourceRate α j/upperCostFactor α

private lemma curvedShellFraction_pos {α : ℝ} (hα : 0<α) (j : ℕ) :
    0<curvedShellFraction α j :=
  div_pos (curvedNoiseSourceRate_pos hα j) (upperCostFactor_pos hα.le)

def curvedShellSpatialRate (α : ℝ) (j : ℕ) : ℝ := Real.log (1+curvedShellFraction α j)/4

lemma curvedShellSpatialRate_pos {α : ℝ} (hα : 0 < α) (j : ℕ) :
    0 < curvedShellSpatialRate α j :=
  div_pos (Real.log_pos (by linarith only [curvedShellFraction_pos hα j])) (by norm_num)

private def curvedShellVolume (α : ℝ) (j : ℕ) : ℝ :=
  (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (curvedShellSpatialRate α j)

private lemma curvedShellVolume_nonneg {α : ℝ} (hα : 0<α) (j : ℕ) :
    0≤curvedShellVolume α j :=
  mul_nonneg (Nat.cast_nonneg _) (volumeBound_pos
    (curvedShellSpatialRate_pos hα j)).le

private lemma shellSet_card_le_curved {α : ℝ} (hα : 0<α) (n j : ℕ)
    (S : Finset (NoiseIndex n j)) (r : ℕ) :
    ((shellSet n j S r).card : ℝ)≤curvedShellVolume α j*S.card*(1+curvedShellFraction α j)^r := by
  let η := curvedShellSpatialRate α j
  have hη : 0<η := curvedShellSpatialRate_pos hα j
  have he : Real.exp (4*η*r)=(1+curvedShellFraction α j)^r := by
    rw [show 4*η*(r:ℝ)=(r:ℝ)*Real.log (1+curvedShellFraction α j) by dsimp only [η,curvedShellSpatialRate];ring,
      Real.exp_nat_mul, Real.exp_log (by positivity [curvedShellFraction_pos hα j])]
  simpa only [curvedShellVolume,he,η] using shellSet_card_exp hη n j S r

private def curvedShellEntropy (α : ℝ) (j : ℕ) (uV uP : ℝ) : ℝ :=
  8*Real.log (upperCostFactor α/curvedNoiseSourceRate α j)+upperCostFactor α*uP+283136*uV

private lemma curvedShellEntropy_nonneg {α uV uP : ℝ} (hα : 0<α) (j : ℕ)
    (huV : 0≤uV) (huP : 0≤uP) : 0≤curvedShellEntropy α j uV uP := by
  have h := Real.log_nonneg ((le_div_iff₀ (curvedNoiseSourceRate_pos hα j)).mpr
    (by simpa only [one_mul] using curvedNoiseSourceRate_le_upper hα j))
  unfold curvedShellEntropy
  positivity [upperCostFactor_pos hα.le]

/-- The entropy and geometric shell budget. Both thermal budgets are
expressed in units of inverse temperature times Wilson potential. -/
def curvedShellBudget (α : ℝ) (j : ℕ) (uV uP : ℝ) : ℝ :=
  1+curvedShellEntropy α j uV uP*curvedShellVolume α j+(curvedShellFraction α j)⁻¹

private lemma integrated_curved_quiet_shell_mark_le_factorwise {α β : ℝ}
    (hα : 0<α) (hβ : 0<β) (n j : ℕ) (V : Field n)
    (ν : NoiseIndex n j → Measure SU2) [∀i, IsProbabilityMeasure (ν i)]
    (K : NoiseIndex n j → ℝ)
    (hRatio : ∀i, (∫v,Real.exp (-(β*curvedNoiseSourceRate α j)*potential v) ∂ν i) ≤
      Real.exp (K i)*
        (∫v,Real.exp (-(β*upperCostFactor α)*potential v) ∂ν i))
    (D : Finset (NoiseIndex n j)) (m : ℝ) (L : C(NoiseConfig n j,ℝ))
    (hL : ∀w,L w≤β*curvedNoiseSourceRate α j*selectedPotential D w) :
    (∫w,fieldShellMark n j (curvedShellFraction α j) m D L w ∂productLaw n j β α V ν)≤
      Real.exp ((∑ i ∈ D, K i) + 2*β*referenceDebit n j V (collar n j D) -
        β*curvedNoiseSourceRate α j*m) := by
  let c := β*(confinementFactor α j)⁻¹
  let C := β*upperCostFactor α
  let debit := β*referenceDebit n j V (collar n j D)
  let base := fixedCost n j β α V 1
  have hc : 0<c := mul_pos hβ (inv_pos.mpr (confinementFactor_pos hα j))
  have hC : 0<C := mul_pos hβ (upperCostFactor_pos hα.le)
  have hc' : c/4=β*curvedNoiseSourceRate α j := by unfold c curvedNoiseSourceRate;ring
  have hf : c/(4*C)=curvedShellFraction α j := by
    unfold c C curvedShellFraction curvedNoiseSourceRate
    field_simp [hβ.ne']
  apply fieldShellMark_le_of_region
  intro ξ
  let ζ := collarExterior n j D ξ
  have hsupport (u : D→SU2) : ∀i∉collar n j D, Function.updateFinset ζ D u i=1 := by
    intro i hi
    have hD : i∉D := fun h=>hi (subset_collar n j D h)
    simp only [Function.updateFinset,hD,↓reduceDIte,ζ,collarExterior,hi,false_and,ite_false]
  have hLower (u : D→SU2) : c*SU2HaarLaplace.coordinatePotential u+base-debit≤
      fixedCost n j β α V (Function.updateFinset ζ D u) := by
    have h := fixedCost_sub_reference_lower hα hβ.le n j V (collar n j D) _ (hsupport u)
    have hm := mul_le_mul_of_nonneg_left (noisePotential_update_bounds n j D ζ u).1 hc.le
    change c*noisePotential n j (Function.updateFinset ζ D u)-
      debit≤_ - base at h
    linarith only [h,hm]
  have hUpper (u : D→SU2) : fixedCost n j β α V (Function.updateFinset ζ D u)≤
      base+debit+C*(exteriorPotential n j D ξ+SU2HaarLaplace.coordinatePotential u) := by
    have h := fixedCost_sub_reference_upper hα.le hβ.le n j V (collar n j D) _ (hsupport u)
    have hm := (noisePotential_update_bounds n j D ζ u).2
    rw [show noisePotential n j ζ=exteriorPotential n j D ξ from noisePotential_collarExterior n j D ξ] at hm
    change _ - base≤ C*noisePotential n j (Function.updateFinset ζ D u)+debit at h
    linarith only [h,mul_le_mul_of_nonneg_left hm hC.le]
  have hK (i : NoiseIndex n j) (_ : i∈D) :
      (∫v,Real.exp (-(c/4)*potential v) ∂ν i) ≤
      Real.exp (K i)*(∫v,Real.exp (-C*potential v) ∂ν i) := by
    rw [hc']
    exact hRatio i
  rw [←hf, ←hc', mul_assoc (2:ℝ) β,
    show c/4*m = c*m/4 by ring]
  apply quiet_shell_mark_le_of_cost_bounds n j β α V c C base debit hc.le hC
    ν K D hK ξ m _ hLower hUpper
  intro u
  have h := hL (Function.updateFinset ξ D u)
  rw [selectedPotential_update,←hc'] at h
  change L (Function.updateFinset ξ D u)≤_
  linarith only [h,hLower u]

private lemma integrated_curved_quiet_shell_mark_le {α β uV uP : ℝ}
    (hα : 0<α) (hβ : 0<β) (huV : 0≤uV)
    (n j : ℕ) (V : Field n) (hV : ∀p,β*plaquetteAction p V≤uV)
    (ν : NoiseIndex n j → Measure SU2) [∀i, IsProbabilityMeasure (ν i)]
    (hRatio : ∀i, (∫v,Real.exp (-(β*curvedNoiseSourceRate α j)*potential v) ∂ν i) ≤
      Real.exp (8*Real.log (upperCostFactor α/curvedNoiseSourceRate α j)+upperCostFactor α*uP)*
        (∫v,Real.exp (-(β*upperCostFactor α)*potential v) ∂ν i))
    (D : Finset (NoiseIndex n j)) (m : ℝ) (L : C(NoiseConfig n j,ℝ))
    (hL : ∀w,L w≤β*curvedNoiseSourceRate α j*selectedPotential D w) :
    (∫w,fieldShellMark n j (curvedShellFraction α j) m D L w ∂productLaw n j β α V ν)≤
      Real.exp (curvedShellEntropy α j uV uP*D.card-β*curvedNoiseSourceRate α j*m) := by
  let K := 8*Real.log (upperCostFactor α/curvedNoiseSourceRate α j)+upperCostFactor α*uP
  have hb : β*referenceDebit n j V (collar n j D)≤141568*uV*(D.card:ℝ) := by
    have h := referenceDebit_le n j V (collar n j D) (show 0≤uV/β by positivity)
      (fun p=>(le_div_iff₀ hβ).mpr (by simpa only [mul_comm] using hV p))
    have h' : ((collar n j D).card:ℝ)≤2212*(D.card:ℝ) := by exact_mod_cast card_collar_le n j D
    calc
      _≤β*(64*(uV/β)*((collar n j D).card:ℝ)) := mul_le_mul_of_nonneg_left h hβ.le
      _=64*uV*((collar n j D).card:ℝ) := by field_simp
      _≤_ := by nlinarith only [mul_le_mul_of_nonneg_left h' huV]
  apply (integrated_curved_quiet_shell_mark_le_factorwise hα hβ n j V ν
    (fun _ => K) hRatio D m L hL).trans
  refine Real.exp_le_exp.mpr ?_
  have ht : (∑ _i ∈ D,K) = K*D.card := by simp [nsmul_eq_mul, mul_comm]
  rw [ht, mul_assoc (2:ℝ) β]
  change K*D.card+2*(β*referenceDebit n j V (collar n j D))-
    β*curvedNoiseSourceRate α j*m≤(K+283136*uV)*D.card-β*curvedNoiseSourceRate α j*m
  linarith only [hb]

private theorem curved_product_local_exponential_moment {α β uV uP : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : 0<β) (huV : 0≤uV) (huP : 0≤uP) (n : ℕ) (V : Field n)
    (hV : ∀p,β*plaquetteAction p V≤uV)
    (ν : NoiseIndex n j → Measure SU2) [∀i, IsProbabilityMeasure (ν i)]
    (hRatio : ∀i, (∫v,Real.exp (-(β*curvedNoiseSourceRate α j)*potential v) ∂ν i) ≤
      Real.exp (8*Real.log (upperCostFactor α/curvedNoiseSourceRate α j)+upperCostFactor α*uP)*
        (∫v,Real.exp (-(β*upperCostFactor α)*potential v) ∂ν i))
    (S : Finset (NoiseIndex n j)) :
    (∫w,Real.exp (β*curvedNoiseSourceRate α j*selectedPotential S w) ∂productLaw n j β α V ν)≤
      Real.exp ((2*curvedShellBudget α j uV uP+1)*S.card) := by
  by_cases hS : S.Nonempty
  · let μ := productLaw n j β α V ν
    let a := β*curvedNoiseSourceRate α j
    let ε := curvedShellFraction α j
    let K := curvedShellEntropy α j uV uP
    let v := curvedShellBudget α j uV uP*S.card
    let m := 2*v/a
    let L : C(NoiseConfig n j,ℝ) := ⟨fun w=>a*selectedPotential S w,by fun_prop⟩
    have ha : 0<a := mul_pos hβ (curvedNoiseSourceRate_pos hα j)
    have he : 0<ε := curvedShellFraction_pos hα j
    have hK : 0≤K := curvedShellEntropy_nonneg hα j huV huP
    have hb := mul_nonneg hK (curvedShellVolume_nonneg hα j)
    have hCard : (1:ℝ)≤S.card := by exact_mod_cast hS.card_pos
    have hv : 1≤v := by
      change 1≤(1+K*curvedShellVolume α j+ε⁻¹)*S.card
      exact hCard.trans (le_mul_of_one_le_left (by positivity)
        (by linarith only [hb,inv_nonneg.mpr he.le]))
    have hve : 1≤v*ε := by
      have h : ε⁻¹≤v := by
        change ε⁻¹≤(1+K*curvedShellVolume α j+ε⁻¹)*S.card
        exact (show ε⁻¹≤1+K*curvedShellVolume α j+ε⁻¹ by linarith only [hb]).trans
          (le_mul_of_one_le_right (by positivity) hCard)
      simpa only [inv_mul_cancel₀ he.ne'] using mul_le_mul_of_nonneg_right h he.le
    have hm : 0≤m := div_nonneg (by linarith only [hv]) ha.le
    have ham : a*m=2*v := by dsimp only [m];field_simp
    obtain ⟨R,hR⟩ := shellSet_exhausts n j S hS
    have hcover := fun w => find_quiet_shell n j S hR he.le w (m:=m)
    have hShell (r : ℕ) (_ : r∈range (R+1)) :
        (∫w,fieldShellMark n j ε ((1+ε)^r*m) (shellSet n j S r) L w ∂μ)≤
          Real.exp (-v*(1+ε)^r) := by
      apply (integrated_curved_quiet_shell_mark_le hα hβ huV n j V hV ν hRatio
        (shellSet n j S r) ((1+ε)^r*m) L (fun w=>
          mul_le_mul_of_nonneg_left (selectedPotential_le (subset_shellSet n j S r) w) ha.le)).trans
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (shellSet_card_le_curved hα n j S r) hK
      have h' : K*curvedShellVolume α j*S.card≤v := by
        change _≤(1+K*curvedShellVolume α j+ε⁻¹)*S.card
        exact mul_le_mul_of_nonneg_right (by linarith only [inv_nonneg.mpr he.le]) (by positivity)
      have h'' := mul_le_mul_of_nonneg_right h' (show 0≤(1+ε)^r by positivity)
      change K*((shellSet n j S r).card:ℝ)-a*((1+ε)^r*m)≤_
      rw [show a*((1+ε)^r*m)=(1+ε)^r*(a*m) by ring,ham]
      change K*((shellSet n j S r).card:ℝ)≤K*(curvedShellVolume α j*S.card*(1+ε)^r) at h
      linarith only [h,h'']
    change (∫w,Real.exp (L w) ∂μ)≤_
    have h := exponential_source_of_shells n j μ S L ha.le hm he hv hve
      (fun _=>le_rfl) R hcover hShell
    apply h.trans (Real.exp_le_exp.mpr ?_)
    rw [ham]
    dsimp only [v]
    nlinarith only [hCard]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS,selectedPotential]

/-- Under the full-Haar history with thermally bounded curvature and pins,
the exponential moment costs only the number of marked roots. -/
theorem pinned_curved_local_exponential_moment {α β uV uP : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : 0<β) (huV : 0≤uV) (huP : 0≤uP) (n : ℕ) (V : Field n)
    (hV : ∀p,β*plaquetteAction p V≤uV)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (hpin : ∀i∈P,β*potential (b i)≤uP)
    (S : Finset (NoiseIndex n j)) :
    (∫w,Real.exp (β*curvedNoiseSourceRate α j*selectedPotential S w) ∂pinnedLaw n j β α V P b)≤
      Real.exp ((2*curvedShellBudget α j uV uP+1)*S.card) :=
  curved_product_local_exponential_moment hα j hβ huV huP n V hV (pinnedReference P b)
    (fun i => pinned_root_laplace_ratio (curvedNoiseSourceRate_pos hα j)
      (curvedNoiseSourceRate_le_upper hα j) hβ n j P b huP i (hpin i)) S

private lemma mem_collar_singleton_of_mem {n j : ℕ} {D : Finset (NoiseIndex n j)}
    {i : NoiseIndex n j} (hi : i ∈ collar n j D) :
    ∃ k ∈ D, i ∈ collar n j {k} := by
  rcases mem_union.mp hi with hD | hF
  · exact ⟨i,hD,subset_collar n j _ (mem_singleton_self _)⟩
  · obtain ⟨f,hf,hif⟩ := mem_biUnion.mp hF
    obtain ⟨k,hk⟩ := (mem_filter.mp hf).2
    have htouch : f ∈ touching n j {k} := mem_filter.mpr
      ⟨mem_univ _,⟨k,mem_inter.mpr ⟨(mem_inter.mp hk).1,mem_singleton_self _⟩⟩⟩
    exact ⟨k,(mem_inter.mp hk).2,factor_subset_collar n j {k} f htouch hif⟩

private lemma referenceDebit_collar_le_sum (n j : ℕ) (V : Field n)
    (D : Finset (NoiseIndex n j)) :
    referenceDebit n j V (collar n j D) ≤ ∑ k ∈ D, referenceDebit n j V (collar n j {k}) := by
  let A (p : Plaquette 4 (scaleIndex n (j+1))) := plaquetteAction p (referenceFamily n V (j+1))
  let reads (B : Finset (NoiseIndex n j)) (p : Plaquette 4 (scaleIndex n (j+1))) :=
    ∃ i ∈ collar n j B, i ∈ fineSupport n j p
  change (∑ p ∈ univ.filter (reads D),A p) ≤ ∑ k ∈ D, ∑ p ∈ univ.filter (reads {k}), A p
  simp only [Finset.sum_filter]
  rw [sum_comm (s := D)]
  apply sum_le_sum
  intro p _
  have hA : 0 ≤ A p := by
    dsimp only [A]
    rw [plaquetteAction_apply]
    exact (potential_bounds _).1
  split_ifs with hp
  · obtain ⟨i,hi,hip⟩ := hp
    obtain ⟨k,hk,hik⟩ := mem_collar_singleton_of_mem hi
    have hread : reads {k} p := ⟨i,hik,hip⟩
    exact (by simp only [ite_eq_left hread] : A p = (if reads {k} p then A p else 0)).le.trans
      (single_le_sum (f := fun k => if reads {k} p then A p else 0)
        (fun k _ => by split_ifs <;> first | exact hA | exact le_rfl) hk)
  · exact sum_nonneg (fun k _ => by split_ifs <;> first | exact hA | exact le_rfl)

private def pinLaplaceEntropy (n j : ℕ) (β α : ℝ) (P : Finset (NoiseIndex n j))
    (b : NoiseConfig n j) (i : NoiseIndex n j) : ℝ :=
  8*Real.log (upperCostFactor α/curvedNoiseSourceRate α j) +
    upperCostFactor α*(if i ∈ P then β*potential (b i) else 0)

/-- Root load from the actual pinned coordinates and inherited retained
plaquettes. Each curvature debit uses only the factors in a one-root collar. -/
def boundaryNoiseLoad (n j : ℕ) (β α : ℝ) (V : Field n) (P : Finset (NoiseIndex n j))
    (b : NoiseConfig n j) (i : NoiseIndex n j) : ℝ :=
  pinLaplaceEntropy n j β α P b i + 2*β*referenceDebit n j V (collar n j {i})

/-- Entropy per marked root, with the held values and retained plaquettes
charged by an exponential convolution in the actual projected geometry. -/
def localNoiseEntropy (n j : ℕ) (β α : ℝ) (V : Field n) (P : Finset (NoiseIndex n j))
    (b : NoiseConfig n j) (k : NoiseIndex n j) : ℝ :=
  3 + 2*(curvedShellFraction α j)⁻¹ + 2*∑ i,
    Real.exp (-(curvedShellSpatialRate α j)*dist (origin n j k) (origin n j i)) *
      boundaryNoiseLoad n j β α V P b i

theorem localNoiseEntropy_eq_add_pins (n j : ℕ) (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (k : NoiseIndex n j) :
    localNoiseEntropy n j β α V P b k = localNoiseEntropy n j β α V ∅ 1 k +
      (2*β*upperCostFactor α)*∑ i,
        (if i ∈ P then Real.exp (-(curvedShellSpatialRate α j)*dist (origin n j k) (origin n j i))
          else 0)*potential (b i) := by
  let e (i : NoiseIndex n j) := Real.exp (-(curvedShellSpatialRate α j)*
    dist (origin n j k) (origin n j i))
  have h (i : NoiseIndex n j) : e i*boundaryNoiseLoad n j β α V P b i =
      e i*boundaryNoiseLoad n j β α V ∅ 1 i +
      (β*upperCostFactor α)*((if i ∈ P then e i else 0)*potential (b i)) := by
    simp only [boundaryNoiseLoad,pinLaplaceEntropy,Finset.notMem_empty,ite_false,mul_zero,add_zero]
    split_ifs <;> ring
  change 3+2*(curvedShellFraction α j)⁻¹+2*∑ i,e i*boundaryNoiseLoad n j β α V P b i =
    3+2*(curvedShellFraction α j)⁻¹+2*∑ i,e i*boundaryNoiseLoad n j β α V ∅ 1 i +
      (2*β*upperCostFactor α)*(∑ i,(if i ∈ P then e i else 0)*potential (b i))
  simp only [h,sum_add_distrib,←mul_sum]
  ring

private lemma boundaryNoiseLoad_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (n j : ℕ) (V : Field n) (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (i : NoiseIndex n j) : 0 ≤ boundaryNoiseLoad n j β α V P b i := by
  have hC := (upperCostFactor_pos hα.le).le
  have hσ := curvedNoiseSourceRate_pos hα j
  have hlog := Real.log_nonneg ((le_div_iff₀ hσ).mpr (by simpa using curvedNoiseSourceRate_le_upper hα j))
  have hpin : 0 ≤ if i ∈ P then β*potential (b i) else 0 := by
    split_ifs
    · exact mul_nonneg hβ (potential_bounds (b i)).1
    · exact le_rfl
  have href : 0 ≤ referenceDebit n j V (collar n j {i}) := by
    unfold referenceDebit
    exact sum_nonneg (fun p _ => by rw [plaquetteAction_apply]; exact (potential_bounds _).1)
  unfold boundaryNoiseLoad pinLaplaceEntropy
  positivity

private theorem product_local_exponential_moment_with_boundary {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (n j : ℕ) (V : Field n) (P S : Finset (NoiseIndex n j))
    (b : NoiseConfig n j) (ν : NoiseIndex n j → Measure SU2)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hRatio : ∀ i,
      (∫ w, Real.exp (-(β*curvedNoiseSourceRate α j)*potential w) ∂ν i) ≤
        Real.exp (pinLaplaceEntropy n j β α P b i)*
          (∫ w, Real.exp (-(β*upperCostFactor α)*potential w) ∂ν i)) :
    (∫ w, Real.exp (β*curvedNoiseSourceRate α j*selectedPotential S w)
       ∂productLaw n j β α V ν) ≤
      Real.exp (∑ k ∈ S,localNoiseEntropy n j β α V P b k) := by
  by_cases hS : S.Nonempty
  · let μ := productLaw n j β α V ν
    let a := β*curvedNoiseSourceRate α j
    let ε := curvedShellFraction α j
    let η := curvedShellSpatialRate α j
    let K := pinLaplaceEntropy n j β α P b
    let B := boundaryNoiseLoad n j β α V P b
    let c (k : NoiseIndex n j) := ∑ i,Real.exp (-η*dist (origin n j k) (origin n j i))*B i
    let v := ∑ k ∈ S, (1+ε⁻¹+c k)
    let m := 2*v/a
    let L : C(NoiseConfig n j,ℝ) := ⟨fun w => a*selectedPotential S w,by fun_prop⟩
    have ha : 0 < a := mul_pos hβ (curvedNoiseSourceRate_pos hα j)
    have he : 0 < ε := curvedShellFraction_pos hα j
    have hB := boundaryNoiseLoad_nonneg hα hβ.le n j V P b
    have hc (k : NoiseIndex n j) : 0 ≤ c k :=
      sum_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (hB i))
    have hcard : (1:ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    have hv (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1+ε⁻¹) : r ≤ v := by
      have h := sum_le_sum (s := S) (fun k _ => show r ≤ 1+ε⁻¹+c k by linarith only [hr',hc k])
      simp only [sum_const,nsmul_eq_mul] at h
      exact (le_mul_of_one_le_left hr hcard).trans h
    have hv1 : 1 ≤ v := hv 1 (by norm_num) (le_add_of_nonneg_right (by positivity))
    have hve : 1 ≤ v*ε := by
      have h := mul_le_mul_of_nonneg_right (hv ε⁻¹ (by positivity) (by linarith)) he.le
      simpa only [inv_mul_cancel₀ he.ne'] using h
    have hm : 0 ≤ m := div_nonneg (by linarith only [hv1]) ha.le
    have ham : a*m = 2*v := by dsimp only [m]; field_simp [ha.ne']
    obtain ⟨R,hR⟩ := shellSet_exhausts n j S hS
    have hcover := fun w => find_quiet_shell n j S hR he.le w (m:=m)
    have hShell (r : ℕ) (_ : r ∈ range (R+1)) :
        (∫ w,fieldShellMark n j ε ((1+ε)^r*m) (shellSet n j S r) L w ∂μ) ≤
          Real.exp (-v*(1+ε)^r) := by
      let D := shellSet n j S r
      have h := integrated_curved_quiet_shell_mark_le_factorwise hα hβ n j V
        ν K hRatio D ((1+ε)^r*m) L
        (fun w => mul_le_mul_of_nonneg_left (selectedPotential_le (subset_shellSet n j S r) w) ha.le)
      apply h.trans (Real.exp_le_exp.mpr ?_)
      have hd := referenceDebit_collar_le_sum n j V D
      have hA : (∑ i ∈ D,K i)+2*β*referenceDebit n j V (collar n j D) ≤ ∑ i ∈ D,B i := by
        unfold B boundaryNoiseLoad
        rw [sum_add_distrib,←mul_sum]
        linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*β by positivity)]
      have hw := shellSet_sum_le_weighted (curvedShellSpatialRate_pos hα j).le n j S r B hB
      have hx : Real.exp (4*η*(r:ℝ))=(1+ε)^r := by
        rw [show 4*η*(r:ℝ)=(r:ℝ)*Real.log (1+ε) by dsimp only [η,curvedShellSpatialRate,ε];ring,
          Real.exp_nat_mul,Real.exp_log (by positivity)]
      change (∑ i ∈ D,B i) ≤ Real.exp (4*η*(r:ℝ))*(∑ k ∈ S,c k) at hw
      rw [hx] at hw
      have hcv : (∑ k ∈ S,c k) ≤ v :=
        sum_le_sum (fun k _ => le_add_of_nonneg_left (by positivity))
      have hfinal := (hA.trans hw).trans (mul_le_mul_of_nonneg_left hcv (by positivity))
      change (∑ i ∈ D,K i)+2*β*referenceDebit n j V (collar n j D)-a*((1+ε)^r*m) ≤ _
      rw [show a*((1+ε)^r*m)=(1+ε)^r*(a*m) by ring,ham]
      linarith only [hfinal]
    have h := exponential_source_of_shells n j μ S L ha.le hm he hv1 hve
      (fun _=>le_rfl) R hcover hShell
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [ham]
    have heq : (∑ k ∈ S,localNoiseEntropy n j β α V P b k) = 2*v+(S.card:ℝ) := by
      unfold v
      rw [mul_sum,show (S.card:ℝ) = ∑ _k ∈ S, (1:ℝ) by simp,←sum_add_distrib]
      apply sum_congr rfl
      intro k _
      change 3+2*ε⁻¹+2*c k=2*(1+ε⁻¹+c k)+1
      ring
    rw [heq]
    linarith only [hcard]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS,selectedPotential]

private theorem pinned_laplace_ratio_with_boundary {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (n j : ℕ) (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (i : NoiseIndex n j) :
    (∫ w, Real.exp (-(β*curvedNoiseSourceRate α j)*potential w) ∂pinnedReference P b i) ≤
      Real.exp (pinLaplaceEntropy n j β α P b i)*
        (∫ w, Real.exp (-(β*upperCostFactor α)*potential w) ∂pinnedReference P b i) := by
  let u := if i ∈ P then β*potential (b i) else 0
  have hu : 0 ≤ u := by
    dsimp only [u]
    split_ifs
    · exact mul_nonneg hβ.le (potential_bounds (b i)).1
    · exact le_rfl
  exact pinned_root_laplace_ratio (curvedNoiseSourceRate_pos hα j)
    (curvedNoiseSourceRate_le_upper hα j) hβ n j P b hu i (fun hi => by simp [u,hi])

/-- A local exponential moment in the full normalized pinned Haar law,
with the actual spatial load of the retained and held values. -/
theorem pinned_local_exponential_moment_with_boundary {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (n j : ℕ) (V : Field n) (P S : Finset (NoiseIndex n j))
    (b : NoiseConfig n j) :
    (∫ w,Real.exp (β*curvedNoiseSourceRate α j*selectedPotential S w)
       ∂pinnedLaw n j β α V P b) ≤
      Real.exp (∑ k ∈ S,localNoiseEntropy n j β α V P b k) :=
  product_local_exponential_moment_with_boundary hα hβ n j V P S b
    (pinnedReference P b) (pinned_laplace_ratio_with_boundary hα hβ n j P b)

/-- Conditioning the exact pinned law on angular caps on any subset of its
free roots preserves the same local moment and spatial boundary load. The
caps are potential sublevels, so they decrease the single-root precision
ratio used in the shell comparison. -/
theorem capped_pinned_local_exponential_moment_with_boundary {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (n j : ℕ) (V : Field n) (P S C : Finset (NoiseIndex n j))
    (b : NoiseConfig n j) (r : NoiseIndex n j → ℝ) (hCP : Disjoint C P)
    (hr : ∀ i ∈ C, 0 < r i) :
    let s (i : NoiseIndex n j) : Set SU2 :=
      if i ∈ C then { v | potential v < r i } else Set.univ
    (∫ w, Real.exp (β*curvedNoiseSourceRate α j*selectedPotential S w)
        ∂_root_.ProbabilityTheory.cond (pinnedLaw n j β α V P b) (Set.univ.pi s)) ≤
      Real.exp (∑ k ∈ S,localNoiseEntropy n j β α V P b k) := by
  intro s
  let μ := pinnedReference P b
  let ν (i : NoiseIndex n j) := _root_.ProbabilityTheory.cond (μ i) (s i)
  have hpotential : Continuous (SU2WilsonBlockIntegration.potential : SU2 → ℝ) := by fun_prop
  have hs (i : NoiseIndex n j) : MeasurableSet (s i) := by
    dsimp only [s]
    split_ifs
    · exact measurableSet_lt hpotential.measurable measurable_const
    · exact MeasurableSet.univ
  have hpos (i : NoiseIndex n j) : 0 < μ i (s i) := by
    by_cases hi : i ∈ C
    · have hnot : i ∉ P := fun hp => (Finset.disjoint_left.mp hCP) hi hp
      simp only [s,hi,ite_true,μ,pinnedReference,hnot,ite_false]
      exact (isOpen_lt hpotential continuous_const).measure_pos volume
        ⟨1,by simpa only [Set.mem_ofPred_eq,potential_one] using hr i hi⟩
    · simp [s,hi]
  let (i : NoiseIndex n j) : IsProbabilityMeasure (ν i) :=
    _root_.ProbabilityTheory.cond_isProbabilityMeasure (hpos i).ne'
  have hcond : _root_.ProbabilityTheory.cond (pinnedLaw n j β α V P b) (Set.univ.pi s) =
      productLaw n j β α V ν := by
    unfold pinnedLaw productLaw
    rw [cond_normalizedLaw _ _ (fixedWeight_pos n j β α V) (MeasurableSet.univ_pi hs),
      cond_pi_rectangle (pinnedReference P b) s hs]
  rw [hcond]
  apply product_local_exponential_moment_with_boundary hα hβ n j V P S b ν
  intro i
  by_cases hi : i ∈ C
  · let a := β*curvedNoiseSourceRate α j
    let d := β*upperCostFactor α
    let f (v : SU2) := Real.exp (-a*potential v)
    let g (v : SU2) := Real.exp (-d*potential v)
    have had : a ≤ d := mul_le_mul_of_nonneg_left (curvedNoiseSourceRate_le_upper hα j) hβ.le
    have hc : (∫ v in s i, f v ∂μ i)*(∫ v, g v ∂μ i) ≤
        (∫ v in s i, g v ∂μ i)*(∫ v, f v ∂μ i) := by
      rw [show s i = {v : SU2 | SU2WilsonBlockIntegration.potential v < r i} by simp [s,hi]]
      exact Mettapedia.ProbabilityTheory.BoundedTiltComparison.energy_cap_partition_cross_le
        (μ i) _ hpotential.measurable had (ci _ (by fun_prop : Continuous f))
        (ci _ (by fun_prop : Continuous g))
    have hp : 0 < (μ i).real (s i) := ENNReal.toReal_pos (hpos i).ne' (measure_ne_top _ _)
    rw [← integral_cond_mul (hs i) f, ← integral_cond_mul (hs i) g] at hc
    have hcross : (∫ v, f v ∂ν i)*(∫ v, g v ∂μ i) ≤
        (∫ v, g v ∂ν i)*(∫ v, f v ∂μ i) :=
      (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_assoc, ν] using hc)
    have hg : 0 < ∫ v, g v ∂μ i :=
      partition_pos (μ i) ⟨g,by fun_prop⟩ (fun _ => Real.exp_pos _)
    have hgcap : 0 ≤ ∫ v, g v ∂ν i := integral_nonneg (fun _ => Real.exp_nonneg _)
    apply (mul_le_mul_iff_left₀ hg).mp
    change (∫ v, f v ∂ν i)*(∫ v, g v ∂μ i) ≤
      (Real.exp (pinLaplaceEntropy n j β α P b i)*(∫ v, g v ∂ν i))*(∫ v, g v ∂μ i)
    refine hcross.trans ((mul_le_mul_of_nonneg_left
      (pinned_laplace_ratio_with_boundary hα hβ n j P b i) hgcap).trans_eq ?_)
    ring
  · simpa only [ν,s,hi,ite_false,_root_.ProbabilityTheory.cond_univ] using
      pinned_laplace_ratio_with_boundary hα hβ n j P b i

/-- The arbitrary-boundary moment pays a prescribed large mass on any
selected set, using the same normalized pinned Haar measure. -/
theorem pinned_potential_tail_with_boundary {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (n j : ℕ) (V : Field n) (P S : Finset (NoiseIndex n j))
    (b : NoiseConfig n j) (m : ℝ) :
    (pinnedLaw n j β α V P b).real {w | m ≤ selectedPotential S w} ≤
      Real.exp ((∑ k ∈ S,localNoiseEntropy n j β α V P b k) -
        β*curvedNoiseSourceRate α j*m) := by
  let μ := pinnedLaw n j β α V P b
  let a := β*curvedNoiseSourceRate α j
  have ha : 0 ≤ a := mul_nonneg hβ.le (curvedNoiseSourceRate_pos hα j).le
  have hI : Integrable (fun w => Real.exp (a*selectedPotential S w)) μ :=
    ci μ (by fun_prop)
  have h := _root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf m ha hI
  unfold _root_.ProbabilityTheory.mgf at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (pinned_local_exponential_moment_with_boundary hα hβ n j V P S b) (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  dsimp only [a]
  ring

/-- The retained and held charge in the rooted moment, in classical units. -/
def classicalBoundaryLoad (n j : ℕ) (α : ℝ) (V : Field n) (P : Finset (NoiseIndex n j))
    (b : NoiseConfig n j) (k : NoiseIndex n j) : ℝ :=
  ∑ i, Real.exp (-(curvedShellSpatialRate α j)*dist (origin n j k) (origin n j i)) *
    (4*referenceDebit n j V (collar n j {i}) +
      2*upperCostFactor α*(if i ∈ P then potential (b i) else 0))

theorem localNoiseEntropy_eq_add_classicalBoundaryLoad (n j : ℕ) (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (k : NoiseIndex n j) :
    localNoiseEntropy n j β α V P b k =
      localNoiseEntropy n j 0 α V P b k + β*classicalBoundaryLoad n j α V P b k := by
  let e (i : NoiseIndex n j) :=
    Real.exp (-(curvedShellSpatialRate α j)*dist (origin n j k) (origin n j i))
  let d (i : NoiseIndex n j) :=
    2*referenceDebit n j V (collar n j {i}) +
      upperCostFactor α*(if i ∈ P then potential (b i) else 0)
  have h (i : NoiseIndex n j) :
      boundaryNoiseLoad n j β α V P b i =
        boundaryNoiseLoad n j 0 α V P b i + β*d i := by
    unfold boundaryNoiseLoad pinLaplaceEntropy d
    split_ifs <;> ring
  have hsum : (∑ i,e i*boundaryNoiseLoad n j β α V P b i) =
      (∑ i,e i*boundaryNoiseLoad n j 0 α V P b i)+β*(∑ i,e i*d i) := by
    simp only [h, mul_add, sum_add_distrib]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have hload : classicalBoundaryLoad n j α V P b k = 2*(∑ i,e i*d i) := by
    unfold classicalBoundaryLoad
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [e,d]
    ring
  change 3+2*(curvedShellFraction α j)⁻¹+2*(∑ i,e i*boundaryNoiseLoad n j β α V P b i) =
    3+2*(curvedShellFraction α j)⁻¹+2*(∑ i,e i*boundaryNoiseLoad n j 0 α V P b i) +
      β*classicalBoundaryLoad n j α V P b k
  rw [hsum,hload]
  ring

private theorem classical_charge_of_integral_bound {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (E G : C(X, ℝ)) (H : ℝ → C(X, ℝ)) (w z : X) (hz : ∀ x, E z ≤ E x)
    (K B : ℝ) (hlo : ∀ β > 0, ∀ x, β*E x ≤ H β x)
    (hhi : ∀ δ > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ x, H β x ≤ β*(E x+δ))
    (hbound : ∀ β > 0, (∫ x, Real.exp (β*G x - H β x) ∂μ) ≤
      Real.exp (K+β*B)*(∫ x, Real.exp (-(H β x)) ∂μ)) :
    G w ≤ E w-E z+B := by
  by_contra! h
  let δ := (G w-(E w-E z+B))/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨β₁,hβ₁⟩ := exists_threshold_neg_log_integral_exp_le μ (E-G) w hδ
  obtain ⟨β₂,hβ₂⟩ := hhi δ hδ
  let β := max β₁ (max β₂ (K/δ))
  obtain ⟨hb,hE⟩ := hβ₁ β (le_max_left _ _)
  have hβ₂' : β₂ ≤ β := (le_max_left _ _).trans (le_max_right _ _)
  have hK : K ≤ β*δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans (le_max_right _ _))
  let I := ∫ x, Real.exp (-β*(E-G) x) ∂μ
  have hI : 0 < I := partition_pos μ
    ⟨fun x => Real.exp (-β*(E-G) x), by fun_prop⟩ (fun _ => Real.exp_pos _)
  have hupper : (∫ x, Real.exp (-(H β x)) ∂μ) ≤ Real.exp (-β*E z) := by
    have h := integral_mono (ci μ (by fun_prop : Continuous (fun x => Real.exp (-(H β x)))))
      (integrable_const (Real.exp (-β*E z))) (fun x =>
        Real.exp_le_exp.mpr (by linarith only [hlo β hb x, mul_le_mul_of_nonneg_left (hz x) hb.le]))
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hlower : Real.exp (-β*δ)*I ≤ ∫ x, Real.exp (β*G x-H β x) ∂μ := by
    dsimp only [I]
    rw [← integral_const_mul]
    apply integral_mono (ci μ (by fun_prop)) (ci μ (by fun_prop))
    intro x
    change Real.exp (-β*δ)*Real.exp (-β*(E-G) x) ≤ Real.exp (β*G x - H β x)
    rw [← Real.exp_add]
    simp only [ContinuousMap.sub_apply]
    exact Real.exp_le_exp.mpr (by linarith only [hβ₂ β hβ₂' x])
  have hd := hlower.trans ((hbound β hb).trans
    (mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le))
  rw [← Real.exp_add] at hd
  have hh := Real.log_le_log (mul_pos (Real.exp_pos _) hI) hd
  rw [Real.log_mul (Real.exp_ne_zero _) hI.ne', Real.log_exp, Real.log_exp] at hh
  have hhE := (div_le_iff₀ hb).mp hE
  change -Real.log I ≤ (E w-G w+δ)*β at hhE
  have hδ' : 4*δ = G w-(E w-E z+B) := by dsimp [δ]; ring
  have hpos : 0 < β*δ := mul_pos hb hδ
  nlinarith only [hh, hhE, hK, congrArg (β * ·) hδ', hpos]

/-- Local potential of any pinned classical history is controlled by its
actual action excess above the pinned minimum plus the spatial boundary
charge. The deduction uses the full pinned Haar moments and the uniform
radial error at fixed volume. -/
theorem classical_pinned_potential_le {α : ℝ} (hα : 0 < α) (n j : ℕ) (V : Field n)
    (P S : Finset (NoiseIndex n j)) (b u w : NoiseConfig n j)
    (hu : ∀ i ∈ P, u i = b i) (hw : ∀ i ∈ P, w i = b i)
    (hmin : ∀ v : NoiseConfig n j, (∀ i ∈ P, v i = b i) →
      historyAction n j α (V,fixedRootMap n j V u) ≤
        historyAction n j α (V,fixedRootMap n j V v)) :
    curvedNoiseSourceRate α j*selectedPotential S w ≤
      historyAction n j α (V,fixedRootMap n j V w) -
        historyAction n j α (V,fixedRootMap n j V u) +
        ∑ k ∈ S, classicalBoundaryLoad n j α V P b k := by
  let X := {i : NoiseIndex n j // i ∉ P} → SU2
  let f : X → NoiseConfig n j := WilsonPinnedIntegral.fill P b
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ P
    · simpa only [f, WilsonPinnedIntegral.fill, dite_eq_left hi] using
        (show Continuous (fun _ : X => b i) from continuous_const)
    · simpa only [f, WilsonPinnedIntegral.fill, dite_eq_right hi] using
        (continuous_apply (⟨i,hi⟩ : {k : NoiseIndex n j // k ∉ P}))
  have hfill (v : NoiseConfig n j) (hv : ∀ i ∈ P, v i = b i) :
      f (fun i : {i : NoiseIndex n j // i ∉ P} => v i) = v := by
    funext i
    by_cases hi : i ∈ P <;> simp [f, WilsonPinnedIntegral.fill, hi, hv]
  let E : C(X, ℝ) := ⟨fun x => historyAction n j α (V,fixedRootMap n j V (f x)),
    (historyAction n j α).continuous.comp
      (continuous_const.prodMk ((continuous_fixedRootMap n V j).comp hf))⟩
  let G : C(X, ℝ) := ⟨fun x => curvedNoiseSourceRate α j*selectedPotential S (f x),
    continuous_const.mul ((continuous_selectedPotential S).comp hf)⟩
  let H (β : ℝ) : C(X, ℝ) := ⟨fun x => fixedCost n j β α V (f x),
    (fixedCost n j β α V).continuous.comp hf⟩
  let μ : Measure X := volume
  have hmin' (x : X) : E (fun i => u i) ≤ E x := by
    change historyAction n j α (V,fixedRootMap n j V (f (fun i => u i))) ≤ E x
    rw [hfill u hu]
    exact hmin (f x) (fun i hi => by simp [f, WilsonPinnedIntegral.fill,hi])
  have hc := classical_charge_of_integral_bound μ E G H
    (fun i => w i) (fun i => u i) hmin'
    (∑ k ∈ S, localNoiseEntropy n j 0 α V P b k)
    (∑ k ∈ S, classicalBoundaryLoad n j α V P b k) ?_ ?_ ?_
  · change curvedNoiseSourceRate α j*selectedPotential S (f (fun i => w i)) ≤
      historyAction n j α (V,fixedRootMap n j V (f (fun i => w i))) -
        historyAction n j α (V,fixedRootMap n j V (f (fun i => u i))) +
          ∑ k ∈ S, classicalBoundaryLoad n j α V P b k at hc
    rwa [hfill u hu, hfill w hw] at hc
  · intro β hβ x
    exact (historyCost_bounds n hβ.le hα.le j V (fixedRootMap n j V (f x))).1
  · intro δ hδ
    let N : ℝ := linkCount n j
    have hd : 0 < δ/(N+1) := div_pos hδ (by unfold N; positivity)
    refine ⟨correctionThreshold α (δ/(N+1)), fun β hβ x => ?_⟩
    obtain ⟨hb,hc⟩ := kernelCorrection_le_of_threshold hα.le hd hβ
    have hN : 0 ≤ N := by unfold N; positivity
    have hδ' : (δ/(N+1))*(N+1)=δ := div_mul_cancel₀ _ (by positivity)
    have hh := (historyCost_bounds n hb.le hα.le j V (fixedRootMap n j V (f x))).2
    change H β x ≤ β*E x+N*kernelCorrection (α*β) at hh
    have hC := mul_le_mul_of_nonneg_left hc hN
    nlinarith only [hh, hC, congrArg (β * ·) hδ', mul_nonneg hb.le hd.le]
  · intro β hβ
    have h := pinned_local_exponential_moment_with_boundary hα hβ n j V P S b
    rw [integral_pinnedLaw n j β α V P b _ (by fun_prop), ← MeasureTheory.volume_pi] at h
    have hp : 0 < ∫ x, Real.exp (-(H β x)) ∂μ :=
      partition_pos μ ⟨fun x => Real.exp (-(H β x)), by fun_prop⟩ (fun _ => Real.exp_pos _)
    have he : (∑ k ∈ S,localNoiseEntropy n j β α V P b k) =
        (∑ k ∈ S,localNoiseEntropy n j 0 α V P b k)+
          β*(∑ k ∈ S,classicalBoundaryLoad n j α V P b k) := by
      simp only [localNoiseEntropy_eq_add_classicalBoundaryLoad n j β α V,
        sum_add_distrib, mul_sum]
    rw [he] at h
    have hh := (div_le_iff₀ hp).mp h
    simpa only [fixedWeight, ContinuousMap.coe_mk, ← Real.exp_add,
      f, G, H, mul_assoc, sub_eq_add_neg, add_comm]
      using hh

/-- A spatially weighted selection pays the action excess at its largest
weight, with each inherited boundary debit at its own weight. -/
theorem classical_pinned_weighted_potential_le {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (V : Field n) (P S : Finset (NoiseIndex n j)) (b u w : NoiseConfig n j)
    (a : NoiseIndex n j → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ i ∈ S, a i ∈ Set.Icc (0 : ℝ) r)
    (hu : ∀ i ∈ P, u i = b i) (hw : ∀ i ∈ P, w i = b i)
    (hmin : ∀ v : NoiseConfig n j, (∀ i ∈ P, v i = b i) →
      historyAction n j α (V,fixedRootMap n j V u) ≤
        historyAction n j α (V,fixedRootMap n j V v)) :
    curvedNoiseSourceRate α j * (∑ i ∈ S, a i * potential (w i)) ≤
      r * (historyAction n j α (V,fixedRootMap n j V w) -
           historyAction n j α (V,fixedRootMap n j V u)) +
        ∑ i ∈ S, a i * classicalBoundaryLoad n j α V P b i := by
  let σ := curvedNoiseSourceRate α j
  let g (i : NoiseIndex n j) := σ * potential (w i) - classicalBoundaryLoad n j α V P b i
  let T := S.filter fun i => 0 ≤ g i
  let excess := historyAction n j α (V,fixedRootMap n j V w) -
    historyAction n j α (V,fixedRootMap n j V u)
  have hT : (∑ i ∈ T, g i) ≤ excess := by
    have h := classical_pinned_potential_le hα n j V P T b u w hu hw hmin
    simpa only [g, σ, excess, sum_sub_distrib, ← mul_sum, sub_le_iff_le_add, selectedPotential]
      using h
  have hcharge : (∑ i ∈ S, a i * g i) ≤ r * excess := calc
    _ ≤ ∑ i ∈ S, if 0 ≤ g i then r * g i else 0 := by
      apply sum_le_sum
      intro i hi
      split_ifs with h
      · exact mul_le_mul_of_nonneg_right (ha i hi).2 h
      · exact mul_nonpos_of_nonneg_of_nonpos (ha i hi).1 (le_of_not_ge h)
    _ = r * ∑ i ∈ T, g i := by rw [← sum_filter, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hT hr
  simp only [g, mul_sub, sum_sub_distrib, mul_left_comm (a _) σ, ← mul_sum,
    sub_le_iff_le_add, σ, excess] at hcharge
  linarith only [hcharge]

/-- A distributed one-root source can be absorbed into the product
reference. The shell bound spends a local entropy debit and keeps its
original exponential rate, even if every root carries a source. -/
theorem pinned_curved_local_exponential_moment_under_site_tilt {α β uV uP e : ℝ}
    (hα : 0 < α) (j : ℕ) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (he : 0 ≤ e)
    (n : ℕ) (V : Field n) (hV : ∀ p, β*plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (hpin : ∀ i ∈ P, β*potential (b i) ≤ uP)
    (Q : NoiseIndex n j → C(SU2, ℝ)) (hQ : ∀ i v, 0 ≤ Q i v)
    (hQ' : ∀ i v, Q i v ≤ (β*curvedNoiseSourceRate α j/2)*potential v+e)
    (S : Finset (NoiseIndex n j)) :
    let μ := (pinnedLaw n j β α V P b).tilted (fun w => ∑ i, Q i (w i))
    let U := uP+(8*Real.log 2+e)/upperCostFactor α
    (∫ w, Real.exp (β*curvedNoiseSourceRate α j*selectedPotential S w) ∂μ) ≤
      Real.exp ((2*curvedShellBudget α j uV U+1)*S.card) := by
  intro μ U
  let σ := curvedNoiseSourceRate α j
  let C := upperCostFactor α
  let H (w : NoiseConfig n j) : ℝ := ∑ i, Q i (w i)
  let ν₀ := pinnedReference P b
  let ν i := (ν₀ i).tilted (Q i)
  have hσ : 0 < σ := curvedNoiseSourceRate_pos hα j
  have hC : 0 < C := upperCostFactor_pos hα.le
  have hσC : σ/2 ≤ C := (div_le_self hσ.le (by norm_num)).trans (curvedNoiseSourceRate_le_upper hα j)
  have hU : 0 ≤ U := add_nonneg huP (div_nonneg
    (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) he) hC.le)
  have hInt (i : NoiseIndex n j) : Integrable (fun v => Real.exp (Q i v)) (ν₀ i) :=
    ci _ (Q i).continuous.rexp
  let _ : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProbabilityMeasure_tilted (hInt i)
  have hRatio (i : NoiseIndex n j) :
      (∫ v, Real.exp (-(β*σ)*potential v) ∂ν i) ≤
        Real.exp (8*Real.log (C/σ)+C*U)*(∫ v, Real.exp (-(β*C)*potential v) ∂ν i) := by
    change (∫ v, Real.exp (-(β*σ)*potential v) ∂(ν₀ i).tilted (Q i)) ≤ _
    dsimp only [ν]
    rw [integral_exp_tilted, integral_exp_tilted, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (integral_exp_pos (hInt i)).le
    have hn : (∫ v, Real.exp (Q i v + -(β*σ)*potential v) ∂ν₀ i) ≤
        Real.exp e*(∫ v, Real.exp (-(β*(σ/2))*potential v) ∂ν₀ i) := by
      rw [← integral_const_mul]
      apply integral_mono (ci _ (by fun_prop)) (ci _ (by fun_prop))
      intro v
      dsimp only
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hQ' i v])
    have hd : (∫ v, Real.exp (-(β*C)*potential v) ∂ν₀ i) ≤
        (∫ v, Real.exp (Q i v + -(β*C)*potential v) ∂ν₀ i) := by
      apply integral_mono (ci _ (by fun_prop)) (ci _ (by fun_prop))
      intro v
      exact Real.exp_le_exp.mpr (le_add_of_nonneg_left (hQ i v))
    have hr := pinned_root_laplace_ratio (half_pos hσ) hσC hβ n j P b huP i (hpin i)
    have hlog : Real.log (C/(σ/2)) = Real.log (C/σ)+Real.log 2 := by
      rw [show C/(σ/2) = C/σ*2 by field_simp [hσ.ne'],
        Real.log_mul (div_ne_zero hC.ne' hσ.ne') (by norm_num)]
    have hU' : C*U = C*uP+8*Real.log 2+e := by
      change C*(uP+(8*Real.log 2+e)/C) = _
      field_simp [hC.ne']
      ring
    calc
      _ ≤ Real.exp e*(∫ v, Real.exp (-(β*(σ/2))*potential v) ∂ν₀ i) := hn
      _ ≤ Real.exp e*(Real.exp (8*Real.log (C/(σ/2))+C*uP)*
          (∫ v, Real.exp (-(β*C)*potential v) ∂ν₀ i)) :=
        mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)
      _ = Real.exp (8*Real.log (C/σ)+C*U)*(∫ v, Real.exp (-(β*C)*potential v) ∂ν₀ i) := by
        rw [← mul_assoc, ← Real.exp_add, hlog, hU']
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)
  have hH : Continuous H := continuous_finsetSum _ (fun i _ => (Q i).continuous.comp (continuous_apply i))
  let W := fixedWeight n j β α V
  have hW (w : NoiseConfig n j) : 0 < W w := fixedWeight_pos n j β α V w
  have hWI : Integrable (fun w => Real.exp (Real.log (W w))) (Measure.pi ν₀) := by
    simp only [Real.exp_log (hW _)]
    exact ci _ W.continuous
  have hm : productLaw n j β α V ν = μ := by
    change normalizedLaw (Measure.pi ν) W = (normalizedLaw (Measure.pi ν₀) W).tilted H
    rw [normalizedLaw_eq_tilted_log _ _ hW, normalizedLaw_eq_tilted_log _ _ hW,
      ← tilted_sum_pi ν₀ (fun i => ⇑(Q i)), tilted_tilted (ci _ hH.rexp), tilted_tilted hWI, add_comm]
  rw [← hm]
  exact curved_product_local_exponential_moment hα j hβ huV hU n V hV ν hRatio S

/-- A specified large-potential pattern has a probability exponentially
small in the number of prescribed roots once its potential threshold pays
the local entropy and curvature debit. All unpinned variables use Haar. -/
theorem pinned_curved_potential_per_root_tail {α β uV uP : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : 0<β) (huV : 0≤uV) (huP : 0≤uP) (n : ℕ) (V : Field n)
    (hV : ∀p,β*plaquetteAction p V≤uV)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (hpin : ∀i∈P,β*potential (b i)≤uP)
    (S : Finset (NoiseIndex n j)) (θ : ℝ) :
    (pinnedLaw n j β α V P b).real {w | θ*S.card≤selectedPotential S w}≤
      Real.exp ((2*curvedShellBudget α j uV uP+1-β*curvedNoiseSourceRate α j*θ)*S.card) := by
  let μ := pinnedLaw n j β α V P b
  let a := β*curvedNoiseSourceRate α j
  have ha : 0≤a := mul_nonneg hβ.le (curvedNoiseSourceRate_pos hα j).le
  have hI : Integrable (fun w=>Real.exp (a*selectedPotential S w)) μ :=
    ci μ (Real.continuous_exp.comp (continuous_const.mul (continuous_selectedPotential S)))
  have h := _root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (θ*(S.card:ℝ)) ha hI
  unfold _root_.ProbabilityTheory.mgf at h
  have hm := pinned_curved_local_exponential_moment hα j hβ huV huP n V hV P b hpin S
  refine h.trans ((mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq ?_)
  rw [←Real.exp_add]
  congr 1
  dsimp only [a]
  ring

end CurvedRetention

open SU2WilsonCoordinates (Vector expChart expChart_zero measurePreserving_pi_expChart logHaar)
open WilsonCurrentScoreNormalForm (Complement complementL complementL_apply fiberRawCost law_fiberRawCost)
open SU2WilsonAveragedRelativeEntropy (freeMarginalFiberLaw freeMarginalFiberCost
  integral_freeMarginalFiberLaw freeMarginalFactor_eq_logHaar joinSelectedLinear freeCoordinateCost)

/-- At the identity retained field, prescribed logarithmic values and
their group images define the same complementary integral, with exactly
the same Wilson history weight and partition. -/
theorem integral_fiber_group (n j : ℕ) (β α : ℝ) (P : Finset (NoiseIndex n j))
    (a : P→Vector) (F : NoiseConfig n j→ℝ) (hF : Measurable F) :
    let b : NoiseConfig n j := fun i=>expChart (joinSelectedLinear P (a,0) i)
    (∫B : Complement n j P→Vector,F (fun i=>expChart (joinSelectedLinear P (a,B) i))
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) P a)=
        ∫w,F w ∂pinnedLaw n j β α 1 P b := by
  let b : NoiseConfig n j := fun i=>expChart (joinSelectedLinear P (a,0) i)
  let W:=fixedWeight n j β α 1
  let fill := WilsonPinnedIntegral.fill P b
  have hjoin (B : Complement n j P→Vector) (i : NoiseIndex n j) :
      joinSelectedLinear P (a,B) i=(if h : i∈P then a ⟨i,h⟩ else B ⟨i,h⟩) := rfl
  let E (B : Complement n j P→Vector) (i : Complement n j P) := expChart (B i)
  have hfill : Continuous fill := by
    apply continuous_pi
    intro i
    by_cases hi : i∈P
    · simpa only [fill,WilsonPinnedIntegral.fill,dite_eq_left hi] using
        (continuous_const : Continuous (fun _ : Complement n j P→SU2=> b i))
    · simpa only [fill,WilsonPinnedIntegral.fill,dite_eq_right hi] using continuous_apply (⟨i,hi⟩ : Complement n j P)
  have he (B : Complement n j P→Vector) : (fun i=>expChart (joinSelectedLinear P (a,B) i))=fill (E B) := by
    funext i
    by_cases hi : i∈P <;> simp [fill,E,b,WilsonPinnedIntegral.fill,hjoin,hi]
  have hW (B : Complement n j P→Vector) :
      Real.exp (-freeMarginalFiberCost n j β α 1 (fun _=>1) P (a,B))=W (fill (E B)) := by
    rw [←he]
    unfold freeMarginalFiberCost freeCoordinateCost
    rw [WilsonCurrentWard.freeHistory_one_eq_fixedRootMap]
    rfl
  have hmp : MeasurePreserving E (Measure.pi (fun _ : Complement n j P=>logHaar))
      (volume : Measure (Complement n j P→SU2)) := measurePreserving_pi_expChart _
  have hint (G : (Complement n j P→SU2)→ℝ) (hG : Measurable G) :
      (∫B,G (E B) ∂Measure.pi (fun _ : Complement n j P=>logHaar))=
        ∫u,G u ∂Measure.pi (fun _ : Complement n j P=>volume) := by
    rw [←MeasureTheory.volume_pi,←hmp.map_eq,integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
  change _=∫w,F w ∂pinnedLaw n j β α 1 P b
  rw [integral_freeMarginalFiberLaw,freeMarginalFactor_eq_logHaar,integral_pinnedLaw n j β α 1 P b F hF]
  change (∫B : Complement n j P→Vector,Real.exp (-freeMarginalFiberCost n j β α 1 (fun _=>1) P (a,B))*
      F (fun i=>expChart (joinSelectedLinear P (a,B) i)) ∂Measure.pi (fun _=>logHaar)) /
    (∫B : Complement n j P→Vector,Real.exp (-freeMarginalFiberCost n j β α 1 (fun _=>1) P (a,B))
      ∂Measure.pi (fun _=>logHaar)) = _
  simp_rw [hW,he]
  rw [hint (fun u=>W (fill u)*F (fill u)) ((W.continuous.measurable.comp hfill.measurable).mul
    (hF.comp hfill.measurable)),hint (fun u=>W (fill u)) (W.continuous.measurable.comp hfill.measurable)]

/-- The same coordinate identification for aligned pins. -/
theorem integral_zero_fiber_group (n j : ℕ) (β α : ℝ) (P : Finset (NoiseIndex n j))
    (F : NoiseConfig n j→ℝ) (hF : Measurable F) :
    (∫B : Complement n j P→Vector,F (fun i=>expChart (complementL P B i))
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) P 0)=
        ∫w,F w ∂pinnedLaw n j β α 1 P 1 := by
  have hzero : (fun i=>expChart (joinSelectedLinear P (0,0) i))=(1 : NoiseConfig n j) := by
    have h : (0,0)=(0 : (P→Vector) × (Complement n j P→Vector)) := rfl
    rw [h,map_zero]
    funext i
    exact expChart_zero
  have h := integral_fiber_group n j β α P 0 F hF
  dsimp only at h
  rw [hzero] at h
  exact h

open WilsonHaarCompensation (law)
open WilsonHaarCorrectionMoments (law_root_bound integrable_continuous)
open WilsonCurrentSourceGeometry (norm_sq_le_potential)
open WilsonCurrentHessianRemainder (regularFactors badProfile badProfile_integrable)
open WilsonCurrentScoreEnergy (activeProjection active_norm_coordinate selectedDirection_mass)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass)
open WilsonCurrentScoreForcing (mask mask_square sum_mask_square)

def selectedLogMass {n j : ℕ} (P D : Finset (NoiseIndex n j))
    (B : Complement n j P→Vector) : ℝ := ∑i∈D,‖complementL P B i‖^2

private lemma continuous_selectedLogMass {n j : ℕ} (P D : Finset (NoiseIndex n j)) :
    Continuous (selectedLogMass P D) := by
  unfold selectedLogMass
  fun_prop

def logSourceRate (α : ℝ) (j : ℕ) : ℝ := noiseSourceRate α j/8

lemma logSourceRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<logSourceRate α j :=
  div_pos (noiseSourceRate_pos hα j) (by norm_num)

/-- A source on principal logarithms under the full complementary law
used for current-coordinate differentiation. -/
theorem zero_fiber_log_mass_source {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (P D : Finset (NoiseIndex n j)) :
    (∫B,Real.exp (logSourceRate α j*β*selectedLogMass P D B)
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) P 0)≤
        Real.exp (noiseSourceEntropy α j*D.card) := by
  let H:=fiberRawCost n j β α P
  let σ:=logSourceRate α j
  let a:=noiseSourceRate α j
  let F (w : NoiseConfig n j):=Real.exp (β*a*selectedPotential D w)
  have hF : Continuous F := by unfold F;fun_prop
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have ht : 0≤σ*β := mul_nonneg (logSourceRate_pos hα j).le hβ'.le
  have hpoint : ∀ᵐB ∂law H,Real.exp (σ*β*selectedLogMass P D B)≤
      F (fun i=>expChart (complementL P B i)) := by
    filter_upwards [law_root_bound H] with B hB
    have hp (i : NoiseIndex n j) : ‖complementL P B i‖≤Real.pi := by
      rw [complementL_apply]
      split_ifs with hi
      · simpa only [norm_zero] using Real.pi_pos.le
      · exact hB ⟨i,hi⟩
    have hM : selectedLogMass P D B≤8*selectedPotential D (fun i=>expChart (complementL P B i)) := by
      rw [selectedLogMass,selectedPotential,mul_sum]
      exact sum_le_sum (fun i _=>norm_sq_le_potential (hp i))
    have h:=mul_le_mul_of_nonneg_left hM ht
    apply Real.exp_le_exp.mpr
    change (a/8)*β*selectedLogMass P D B≤_
    change (a/8)*β*selectedLogMass P D B≤
      (a/8)*β*(8*selectedPotential D (fun i=>expChart (complementL P B i))) at h
    linarith only [h]
  have hiL : Integrable (fun B=>Real.exp (σ*β*selectedLogMass P D B)) (law H) :=
    integrable_continuous H _ ((continuous_const.mul (continuous_selectedLogMass P D)).rexp)
  have hiF : Integrable (fun B=>F (fun i=>expChart (complementL P B i))) (law H) := by
    apply integrable_continuous H _ (hF.comp _)
    exact continuous_pi (fun i=>SU2WilsonCoordinates.continuous_expChart.comp
      ((continuous_apply i).comp (complementL P).continuous))
  have hh:=integral_mono_ae hiL hiF hpoint
  rw [show law H=freeMarginalFiberLaw n j β α 1 (fun _=>1) P 0 from law_fiberRawCost n j β α P,
    integral_zero_fiber_group n j β α P F hF.measurable] at hh
  apply hh.trans
  simpa only [F,a,pinnedShellBudget_zero,noiseSourceEntropy] using
    pinned_flat_local_exponential_moment hα j hβ n 1
      (WilsonCurrentSourceGeometry.constantField_flat n 1) P 1 (le_refl (0:ℝ))
      (fun i _=>by simp [potential_one]) D

/-- This pays the bad-factor score profile on the genuine zero-selected
complement. Only the support size and the finite incidence bound enter. -/
theorem mean_badProfile_zero_fiber {α β r : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (hr : 0≤r)
    (n : ℕ) (P : Finset (NoiseIndex n j)) (A : P→Vector) :
    β*(∫B,badProfile n j P A r B ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) P 0)≤
      (134/logSourceRate α j)*
        Real.exp (33*noiseSourceEntropy α j-logSourceRate α j*β*r^2/2)*mass A := by
  let H:=fiberRawCost n j β α P
  let μ:=law H
  let σ:=logSourceRate α j
  let t:=σ*β
  let K:=(2/t)*Real.exp (-(t*r^2)/2)
  let h:=33*noiseSourceEntropy α j
  let X (B : Complement n j P→Vector):=complementL P B
  let Y:=joinSelectedLinear P (A,0)
  let w (f : FactorIndex n j):=‖mask (factorSupport n j f) Y‖^2
  let E (f : FactorIndex n j) (B : Complement n j P→Vector):=
    Real.exp (t*selectedLogMass P (factorSupport n j f) B)
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have hσ := logSourceRate_pos hα j
  have ht : 0<t := mul_pos hσ hβ'
  have hK : 0≤K := by dsimp only [K];positivity
  have hpoint (B : Complement n j P→Vector) : badProfile n j P A r B≤K*∑f,w f*E f B := by
    have hf (f : FactorIndex n j) (hf : f∈univ \ regularFactors n j r (X B)) :
        ‖mask (factorSupport n j f) (activeProjection n j (X B))‖^2≤K*E f B := by
      let D:=factorSupport n j f
      have hnot : ¬∀i∈D,‖X B i‖≤r := by
        simpa only [D,regularFactors,mem_filter,mem_univ,true_and] using (mem_sdiff.mp hf).2
      push Not at hnot
      obtain ⟨i,hi,hbig⟩:=hnot
      have hsq : r^2≤‖X B i‖^2:=pow_le_pow_left₀ hr hbig.le 2
      have hmass : r^2≤selectedLogMass P D B := hsq.trans
        (single_le_sum (fun k _=>sq_nonneg ‖X B k‖) hi)
      apply (mask_square D (activeProjection n j (X B))).trans
      have hh : (∑k∈D,‖activeProjection n j (X B) k‖^2)≤selectedLogMass P D B :=
        sum_le_sum (fun k _=>pow_le_pow_left₀ (norm_nonneg _) (active_norm_coordinate n j (X B) k) 2)
      exact hh.trans (Mettapedia.Analysis.ExponentialMoments.le_exponential_source_above ht hmass)
    calc
      _≤∑f∈univ \ regularFactors n j r (X B),w f*(K*E f B) :=
        sum_le_sum (fun f hf'=>mul_le_mul_of_nonneg_left (hf f hf') (sq_nonneg _))
      _≤∑f : FactorIndex n j,w f*(K*E f B) := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun f _ _=>mul_nonneg (sq_nonneg _) (mul_nonneg hK (Real.exp_pos _).le))
      _=_ := by rw [mul_sum]; apply sum_congr rfl; intro f _;ring
  have hE (f : FactorIndex n j) : Integrable (E f) μ :=
    integrable_continuous H _ ((continuous_const.mul (continuous_selectedLogMass P _)).rexp)
  have hIe (f : FactorIndex n j) : (∫B,E f B ∂μ)≤Real.exp h := by
    rw [show μ=freeMarginalFiberLaw n j β α 1 (fun _=>1) P 0 from law_fiberRawCost n j β α P]
    apply (zero_fiber_log_mass_source hα j hβ n P (factorSupport n j f)).trans
    apply Real.exp_le_exp.mpr
    have hcard : ((factorSupport n j f).card:ℝ)≤33 := by exact_mod_cast card_factorSupport_le n j f
    have hh : 0≤noiseSourceEntropy α j := by
      unfold noiseSourceEntropy
      linarith only [shellBudget_ge_one hα j]
    exact (mul_le_mul_of_nonneg_left hcard hh).trans_eq (mul_comm _ _)
  have hsum : Integrable (fun B=>∑f,w f*E f B) μ :=
    integrable_finsetSum _ (fun f _=>(hE f).const_mul (w f))
  have hi : Integrable (badProfile n j P A r) μ := by
    rw [show μ=freeMarginalFiberLaw n j β α 1 (fun _=>1) P 0 from law_fiberRawCost n j β α P]
    exact badProfile_integrable n j β α r P A
  have hb:=integral_mono (μ:=μ) hi (hsum.const_mul K) hpoint
  rw [integral_const_mul,integral_finsetSum _ (fun f _=>(hE f).const_mul (w f))] at hb
  simp only [integral_const_mul] at hb
  have hs : (∑f,w f*(∫B,E f B ∂μ))≤67*Real.exp h*mass A := by
    calc
      _≤∑f,w f*Real.exp h := sum_le_sum (fun f _=>mul_le_mul_of_nonneg_left (hIe f) (sq_nonneg _))
      _≤_ := by
        rw [←sum_mul]
        have hh:=sum_mask_square n j Y
        rw [show Y=joinSelectedLinear P (A,0) from rfl,selectedDirection_mass] at hh
        exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos h).le).trans_eq (by ring)
  have hh:=mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hs hK)) hβ'.le
  rw [show μ=freeMarginalFiberLaw n j β α 1 (fun _=>1) P 0 from law_fiberRawCost n j β α P] at hh
  refine hh.trans_eq ?_
  dsimp only [K,t,h,σ]
  rw [sub_eq_add_neg,Real.exp_add,show -(logSourceRate α j*β*r^2/2)=-(logSourceRate α j*β*r^2)/2 by ring]
  field_simp [hσ.ne',hβ'.ne']
  ring

/-- At thermal width `p / √b`, the selected bad-factor contribution is
exponential in `p²`, uniformly before the volume and selection. -/
theorem mean_badProfile_zero_fiber_thermal {α β b p : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (hb : 0<b) (hbβ : b≤β) (hp : 0≤p)
    (n : ℕ) (P : Finset (NoiseIndex n j)) (A : P→Vector) :
    β*(∫B,badProfile n j P A (p/Real.sqrt b) B
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) P 0)≤
      (134/logSourceRate α j)*
        Real.exp (33*noiseSourceEntropy α j-logSourceRate α j*p^2/2)*mass A := by
  apply (mean_badProfile_zero_fiber hα j hβ (div_nonneg hp (Real.sqrt_nonneg b)) n P A).trans
  have hσ := logSourceRate_pos hα j
  have he : p^2≤β*(p/Real.sqrt b)^2 := by
    rw [div_pow,Real.sq_sqrt hb.le]
    have h:=(mul_le_mul_of_nonneg_right hbβ (div_nonneg (sq_nonneg p) hb.le))
    rwa [show b*(p^2/b)=p^2 by field_simp] at h
  have he' := mul_le_mul_of_nonneg_left he hσ.le
  have ht := Real.exp_le_exp.mpr (show
      33*noiseSourceEntropy α j-logSourceRate α j*β*(p/Real.sqrt b)^2/2≤
        33*noiseSourceEntropy α j-logSourceRate α j*p^2/2 by linarith only [he'])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
    (sum_nonneg (fun _ _=>sq_nonneg _))

lemma coarsestIndex_injective (n : ℕ) : ∀j,Function.Injective (coarsestIndex n j) := by
  intro j
  induction j with
  | zero=>exact fun _ _ h=>h
  | succ j ih=>exact fun _ _ h=>ih (Sum.inl.inj h)

lemma coarsest_fixedRootMap (n : ℕ) : ∀j (V : Field n) (w : NoiseConfig n j),
    coarsestField n j (fixedRootMap n j V w)=rootedSection n V (fun i=>w (coarsestIndex n j i)) := by
  intro j
  induction j with
  | zero=>intro V w;rfl
  | succ j ih=>intro V w;exact ih V (fun i=>w (.inl i))

private def plaquetteRootSet (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Finset (RootIndex n) :=
  T.biUnion (fun p=>(support p).biUnion (rootSupport n))

private lemma plaquetteRootSet_card (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (plaquetteRootSet n T).card≤4*T.card := by
  apply card_biUnion_le.trans
  calc
    _≤∑_p∈T,4 := sum_le_sum (fun p _=>by
      have h:=card_biUnion_le_card_mul (support p) (rootSupport n) 1
        (fun e _=>card_rootSupport_le n e)
      simpa only [mul_one] using h.trans (by simpa only [mul_one] using card_support_le p))
    _=_ := by simp [mul_comm]

private lemma coarsest_plaquette_le_selected (n j : ℕ)
    (V : Field n) (hV : totalAction n V=0) (T : Finset (Plaquette 4 (doubleIndex n)))
    (w : NoiseConfig n j) :
    (∑p∈T,plaquetteAction p (coarsestField n j (fixedRootMap n j V w)))≤
      512*selectedPotential ((plaquetteRootSet n T).image (coarsestIndex n j)) w := by
  let S:=plaquetteRootSet n T
  let u : RootConfig n:=fun i=>w (coarsestIndex n j i)
  let v : RootConfig n:=fun i=>if i∈S then u i else 1
  have he (p : Plaquette 4 (doubleIndex n)) (hp : p∈T) :
      plaquetteAction p (rootedSection n V u)=plaquetteAction p (rootedSection n V v) := by
    simp only [plaquetteAction_apply]
    apply congrArg SU2WilsonBlockIntegration.potential
    apply congrArg holonomy
    funext i
    apply rootedSection_depends n V (linkAt p i)
    intro k hk
    have hki : k∈S:=mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨linkAt p i,by simp [support],hk⟩⟩
    simp [v,hki]
  have hb : (∑p∈T,plaquetteAction p (rootedSection n V v))≤totalAction (doubleIndex n) (rootedSection n V v) := by
    unfold totalAction
    simp only [ContinuousMap.sum_apply]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _=>by
      rw [plaquetteAction_apply]
      exact (potential_bounds _).1)
  have hc:=action_le_rootedDistance V (rootedSection n V v)
  rw [hV,mul_zero,add_zero,rootedDistance_rootedSection] at hc
  have hm : (∑i : RootIndex n,potential (v i))=
      selectedPotential (S.image (coarsestIndex n j)) w := by
    unfold selectedPotential
    rw [sum_image (fun a _ b _ h=>coarsestIndex_injective n j h)]
    have h (i : RootIndex n) : potential (v i)=if i∈S then potential (u i) else 0 := by
      by_cases hi : i∈S <;> simp [v,hi,potential_one]
    simp_rw [h]
    simp only [Finset.sum_ite_mem,univ_inter,u]
  rw [coarsest_fixedRootMap]
  change (∑p∈T,plaquetteAction p (rootedSection n V u))≤_
  rw [sum_congr rfl he]
  exact hb.trans (hc.trans_eq (by rw [hm]))

open WilsonHistoryNormalizerBudget (curvatureRate curvatureRate_pos rebaseHistory rebaseHistory_action)
open SU2WilsonAveragedStability (localHistoryCoercivity historyAction_extensive_lower)

private lemma rebase_coarsest (n : ℕ) : ∀j (h : History n (j+1)),
    (rebaseHistory n j h).1=coarsestField n (j+1) h := by
  intro j
  induction j with
  | zero=>intro h;rfl
  | succ j ih=>intro h;exact ih h.2

private lemma coarsest_curvature_paid {α β : ℝ} (hα : 0<α) (hβ : 0≤β)
    (n j : ℕ) (V : Field n) (w : NoiseConfig n j) :
    β*curvatureRate α*totalAction (doubleIndex n) (coarsestField n j (fixedRootMap n j V w))≤
      fixedCost n j β α V w := by
  let h:=fixedRootMap n j V w
  have hb := (historyCost_bounds n hβ hα.le j V h).1
  change β*historyAction n j α (V,h)≤fixedCost n j β α V w at hb
  apply le_trans _ hb
  have ha : curvatureRate α*totalAction (doubleIndex n) (coarsestField n j h)≤
      historyAction n j α (V,h) := by
    cases j with
    | zero=>
      have hs := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) h
      have ht := mul_le_mul_of_nonneg_right (min_le_left 1 (localHistoryCoercivity α)) hs
      change curvatureRate α*totalAction (doubleIndex n) h≤_
      change _≤totalAction (doubleIndex n) h+α*softPenalty V h
      simpa only [one_mul,curvatureRate] using ht.trans (le_add_of_nonneg_right (mul_nonneg hα.le (softPenalty_nonneg V h)))
    | succ j=>
      rw [rebaseHistory_action,←rebase_coarsest]
      have ht:=mul_le_mul_of_nonneg_right (min_le_right 1 (localHistoryCoercivity α))
        (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ (rebaseHistory n j h).1)
      exact (ht.trans (historyAction_extensive_lower hα (doubleIndex n) j (rebaseHistory n j h))).trans
        (le_add_of_nonneg_right (mul_nonneg hα.le (softPenalty_nonneg V _)))
  convert mul_le_mul_of_nonneg_left ha hβ using 1
  ring

def plaquetteSourceRate (α : ℝ) : ℝ := curvatureRate α/4

def plaquetteSourceEntropy (α : ℝ) (j : ℕ) : ℝ :=
  4*(8*(512*plaquetteSourceRate α)*shellBudget α j/fixedNoiseRate α j+1)

def pinnedPlaquetteSourceEntropy (α : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  4*(8*(512*plaquetteSourceRate α)*pinnedShellBudget α j u/fixedNoiseRate α j+1)

@[simp] lemma pinnedPlaquetteSourceEntropy_zero (α : ℝ) (j : ℕ) :
    pinnedPlaquetteSourceEntropy α j 0=plaquetteSourceEntropy α j := by
  simp only [pinnedPlaquetteSourceEntropy,pinnedShellBudget_zero,plaquetteSourceEntropy]

private lemma pinnedShellBudget_ge_one {α u : ℝ} (hα : 0<α) (j : ℕ) (hu : 0≤u) :
    1≤pinnedShellBudget α j u :=
  budgetWithEntropy_ge_one hα j (add_nonneg (shellEntropy_nonneg hα j)
    (mul_nonneg (upperCoefficient_pos hα).le hu))

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity

private lemma plaquetteSourceRate_pos {α : ℝ} (hα : 0<α) : 0<plaquetteSourceRate α :=
  div_pos (curvatureRate_pos hα) (by norm_num)

private lemma pinnedPlaquetteSourceEntropy_nonneg {α u : ℝ} (hα : 0<α) (j : ℕ) (hu : 0≤u) :
    0≤pinnedPlaquetteSourceEntropy α j u := by
  unfold pinnedPlaquetteSourceEntropy
  positivity [plaquetteSourceRate_pos hα, (pinnedShellBudget_ge_one hα j hu).trans' (by norm_num : (0:ℝ)≤1),
    fixedNoiseRate_pos hα j]

private lemma plaquetteSourceEntropy_nonneg {α : ℝ} (hα : 0<α) (j : ℕ) :
    0≤plaquetteSourceEntropy α j := by
  simpa only [pinnedPlaquetteSourceEntropy_zero] using pinnedPlaquetteSourceEntropy_nonneg hα j (le_refl (0:ℝ))

/-- The full conditional source has a rate independent of depth; the
entropy constant and the inverse-coupling threshold depend on depth. -/
theorem pinned_flat_plaquette_source {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : totalAction n V=0)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (hu : 0≤u)
    (hpin : ∀i∈P,β*potential (b i)≤u) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫w,Real.exp (plaquetteSourceRate α*β*
      (∑p∈T,plaquetteAction p (coarsestField n j (fixedRootMap n j V w)))) ∂pinnedLaw n j β α V P b)≤
      Real.exp (pinnedPlaquetteSourceEntropy α j u*T.card) := by
  let S := (plaquetteRootSet n T).image (coarsestIndex n j)
  let U (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j V w)
  have hU : Continuous U:=(continuous_coarsestField n j).comp (continuous_fixedRootMap n V j)
  let F : C(NoiseConfig n j,ℝ) :=
    ⟨fun w=>plaquetteSourceRate α*β*(∑p∈T,plaquetteAction p (U w)),by fun_prop⟩
  have hF : WilsonLocalResponse.DependsOn S F := by
    intro w z h
    change plaquetteSourceRate α*β*(∑p∈T,plaquetteAction p (U w))=
      plaquetteSourceRate α*β*(∑p∈T,plaquetteAction p (U z))
    apply congrArg (fun y : ℝ=>plaquetteSourceRate α*β*y)
    apply sum_congr rfl
    intro p hp
    dsimp only [U]
    rw [coarsest_fixedRootMap,coarsest_fixedRootMap,plaquetteAction_apply,plaquetteAction_apply]
    apply congrArg SU2WilsonBlockIntegration.potential
    apply congrArg holonomy
    funext i
    apply rootedSection_depends n V (linkAt p i)
    intro a ha
    exact h _ (mem_image_of_mem _ (mem_biUnion.mpr
      ⟨p,hp,mem_biUnion.mpr ⟨linkAt p i,by simp [support],ha⟩⟩))
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have hρ := plaquetteSourceRate_pos hα
  have ha : 0≤512*plaquetteSourceRate α := by positivity
  have hS : (S.card:ℝ)≤4*T.card := by
    exact_mod_cast card_image_le.trans (plaquetteRootSet_card n T)
  have hM (w : NoiseConfig n j) : F w≤β*(512*plaquetteSourceRate α)*selectedPotential S w := by
    have hh:=mul_le_mul_of_nonneg_left (coarsest_plaquette_le_selected n j V hV T w)
      (mul_nonneg hρ.le hβ'.le)
    exact hh.trans_eq (by ring)
  have hC (w : NoiseConfig n j) : F w≤fixedCost n j β α V w/4 := by
    have h1 : (∑p∈T,plaquetteAction p (U w))≤totalAction (doubleIndex n) (U w) := by
      unfold totalAction
      simp only [ContinuousMap.sum_apply]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _=>by
        rw [plaquetteAction_apply]
        exact (potential_bounds _).1)
    have hh := mul_le_mul_of_nonneg_left h1 (mul_nonneg hρ.le hβ'.le)
    have hc := coarsest_curvature_paid hα hβ'.le n j V w
    change plaquetteSourceRate α*β*(∑p∈T,plaquetteAction p (U w))≤_
    unfold plaquetteSourceRate at *
    linarith only [hh,hc]
  apply (pinned_flat_supported_source hα j hβ n V hV P b hu hpin S F hF ha hM hC).trans
  apply Real.exp_le_exp.mpr
  unfold pinnedPlaquetteSourceEntropy
  have hB : 0≤pinnedShellBudget α j u := (by norm_num : (0:ℝ)≤1).trans (pinnedShellBudget_ge_one hα j hu)
  have he : 0≤8*(512*plaquetteSourceRate α)*pinnedShellBudget α j u/fixedNoiseRate α j+1 := by
    positivity [fixedNoiseRate_pos hα j]
  nlinarith only [mul_le_mul_of_nonneg_left hS he]

/-- The full conditional source has a rate independent of depth; the
entropy constant and the inverse-coupling threshold depend on depth. -/
theorem flat_current_plaquette_source {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : totalAction n V=0) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫w,Real.exp (plaquetteSourceRate α*β*
      (∑p∈T,plaquetteAction p (coarsestField n j (fixedRootMap n j V w)))) ∂fixedLaw n j β α V)≤
      Real.exp (plaquetteSourceEntropy α j*T.card) := by
  simpa only [pinnedLaw_empty,pinnedPlaquetteSourceEntropy_zero] using
    pinned_flat_plaquette_source hα j hβ n V hV ∅ 1 (le_refl (0:ℝ))
      (fun _ hi=>False.elim (notMem_empty _ hi)) T

open WilsonKineticResponse (sourceRate sourceRate_pos energyUpper energyUpper_pos)
open WilsonKineticWinding (integerEnergy continuous_integerEnergy)

/-- The curvature-to-reference source conversion keeps the full winding
sum at a rate chosen before nonlinear history depth. -/
def windingSourceRate (α : ℝ) : ℝ := plaquetteSourceRate α/energyUpper

theorem pinned_flat_winding_source {α β u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n k : ℕ) (V : Field n)
    (hV : totalAction n V=0)
    (P : Finset (NoiseIndex n j)) (b₀ : NoiseConfig n j) (hu : 0≤u)
    (hpin : ∀i∈P,β*potential (b₀ i)≤u) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫w,Real.exp (windingSourceRate α*β*
      integerEnergy k T (coarsestField n j (fixedRootMap n j V w))) ∂pinnedLaw n j β α V P b₀)≤
      Real.exp (pinnedPlaquetteSourceEntropy α j u*T.card) := by
  let μ:=pinnedLaw n j β α V P b₀
  let U (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j V w)
  let ν:=μ.map U
  let b:=windingSourceRate α*β/sourceRate
  have hU : Continuous U:=(continuous_coarsestField n j).comp (continuous_fixedRootMap n V j)
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hU.measurable.aemeasurable).mpr inferInstance
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have hρ := plaquetteSourceRate_pos hα
  have hb : 0≤b := by dsimp only [b,windingSourceRate]; positivity [sourceRate_pos,energyUpper_pos]
  have hH := pinnedPlaquetteSourceEntropy_nonneg hα j hu
  have hsource (A : Finset (Plaquette 4 (doubleIndex n))) :
      (∫V',Real.exp ((sourceRate*energyUpper)*b*(∑p∈A,plaquetteAction p V')) ∂ν)≤
        Real.exp (pinnedPlaquetteSourceEntropy α j u*A.card) := by
    have he : sourceRate*energyUpper*b=plaquetteSourceRate α*β := by
      dsimp only [b,windingSourceRate]
      field_simp [sourceRate_pos.ne',energyUpper_pos.ne']
    rw [he,integral_map hU.measurable.aemeasurable (by
      apply Continuous.aestronglyMeasurable
      fun_prop)]
    exact pinned_flat_plaquette_source hα j hβ n V hV P b₀ hu hpin A
  have h := WilsonKineticWindingSources.reference_source_of_wilson_sources
    (doubleIndex n) k ν hb hH le_rfl hsource T
  rw [integral_map hU.measurable.aemeasurable (by
    apply Continuous.aestronglyMeasurable
    fun_prop)] at h
  have he : sourceRate*b=windingSourceRate α*β := by dsimp only [b]; field_simp [sourceRate_pos.ne']
  rwa [he] at h

theorem flat_current_winding_source {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n k : ℕ) (V : Field n)
    (hV : totalAction n V=0) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫w,Real.exp (windingSourceRate α*β*
      integerEnergy k T (coarsestField n j (fixedRootMap n j V w))) ∂fixedLaw n j β α V)≤
      Real.exp (plaquetteSourceEntropy α j*T.card) := by
  simpa only [pinnedLaw_empty,pinnedPlaquetteSourceEntropy_zero] using
    pinned_flat_winding_source hα j hβ n k V hV ∅ 1 (le_refl (0:ℝ))
      (fun _ hi=>False.elim (notMem_empty _ hi)) T

open WilsonRegionalMinimum (currentWeight)

/-- At the first generated prior the coarsest marked history integral is
the exact integral against the generated current weight. The cancellation
uses only the common constant aligned vacuum. -/
theorem coarsest_mark_two_steps (n : ℕ) (β α : ℝ) (V : Field n)
    (F : C(Field (doubleIndex n),ℝ)) :
    let s := α*β
    let W := currentWeight n s (SU2WilsonAveragedBlock.wilsonDensity (doubleIndex n) β) V
    (∫w,F (coarsestField n 1 (fixedRootMap n 1 V w)) ∂fixedLaw n 1 β α V) =
      (∫u : RootConfig n,W u*F (rootedSection n V u))/(∫u : RootConfig n,W u) := by
  let s:=α*β
  let A:=SU2WilsonAveragedBlock.wilsonDensity (doubleIndex n) β
  let W:=currentWeight n s A V
  let k:=(SU2WilsonAveragedKernel.rho s (1:ℍ) 1)^linkCount n 1
  let U (u : RootConfig n) := rootedSection n V u
  let X (v : RootConfig (doubleIndex n)) := rootedSection (doubleIndex n) (referenceLift V) v
  have hA : ∀g Y,A (gaugeAct g Y)=A Y := fun g Y=>
    SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g Y
  have hk : 0<k := pow_pos (SU2WilsonAveragedKernel.rho_pos _ _ _) _
  have hi (G : C(Field (doubleIndex n),ℝ)) :
      (∫w : NoiseConfig n 1,fixedWeight n 1 β α V w*G (coarsestField n 1 (fixedRootMap n 1 V w)))=
        (∫u : RootConfig n,W u*G (U u))/k := by
    let P : C(RootConfig n×RootConfig (doubleIndex n),ℝ):=
      ⟨fun p=>A (X p.2)*
        (SU2WilsonAveragedBlock.density (doubleIndex n) s (U p.1,X p.2)*
          SU2WilsonAveragedBlock.density n s (V,U p.1))*G (U p.1)/k,by
        have hu : Continuous U:=continuous_rootedSection n V
        have hx : Continuous X:=continuous_rootedSection (doubleIndex n) (referenceLift V)
        fun_prop⟩
    have he (w : NoiseConfig n 1) :
        fixedWeight n 1 β α V w*G (coarsestField n 1 (fixedRootMap n 1 V w))=
          P ((fun i=>w (.inl i)),(fun i=>w (.inr i))) := by
      dsimp only [fixedWeight,ContinuousMap.coe_mk,fixedCost,ContinuousMap.comp_apply]
      rw [exp_neg_historyCost]
      change A (X (fun i=>w (.inr i)))*
        (SU2WilsonAveragedBlock.density (doubleIndex n) s (U (fun i=>w (.inl i)),X (fun i=>w (.inr i)))*
          SU2WilsonAveragedBlock.density n s (V,U (fun i=>w (.inl i))))/k*
        G (U (fun i=>w (.inl i)))=_
      dsimp only [P,ContinuousMap.coe_mk]
      ring
    simp_rw [he]
    have hs := integral_noise_succ n 0 P
    change (∫w : NoiseConfig n 1,P ((fun i=>w (.inl i)),(fun i=>w (.inr i))))=
      ∫u : RootConfig n,∫v : RootConfig (doubleIndex n),P (u,v) at hs
    rw [hs,←integral_div]
    apply integral_congr_ae
    filter_upwards [] with u
    have h := coarseDensity_eq_noise_reference (doubleIndex n) s A hA (U u) (referenceLift V)
    change coarseDensity (doubleIndex n) s A (U u)=∫v,A (X v)*
      SU2WilsonAveragedBlock.density (doubleIndex n) s (U u,X v) at h
    change (∫v : RootConfig (doubleIndex n),P (u,v))=(coarseDensity (doubleIndex n) s A (U u)*
      SU2WilsonAveragedBlock.density n s (V,U u))*G (U u)/k
    rw [h,←integral_mul_const,←integral_mul_const,←integral_div]
    apply integral_congr_ae
    filter_upwards [] with v
    dsimp only [P,ContinuousMap.coe_mk]
    ring
  let G : C(NoiseConfig n 1,ℝ) :=
    F.comp ⟨fun w=>coarsestField n 1 (fixedRootMap n 1 V w),
      (continuous_coarsestField n 1).comp (continuous_fixedRootMap n V 1)⟩
  change (∫w,G w ∂fixedLaw n 1 β α V)=_
  rw [fixedLaw,integral_normalizedLaw _ _ (fixedWeight_pos n 1 β α V) G]
  change (∫w : NoiseConfig n 1,fixedWeight n 1 β α V w*F (coarsestField n 1 (fixedRootMap n 1 V w)))/
      (∫w : NoiseConfig n 1,fixedWeight n 1 β α V w)=_
  rw [hi F,show (∫w : NoiseConfig n 1,fixedWeight n 1 β α V w)=
      (∫u : RootConfig n,W u)/k from by simpa only [ContinuousMap.one_apply,mul_one] using hi 1]
  exact div_div_div_cancel_right₀ hk.ne' _ _

open WilsonFieldPartition (badMask continuous_cellGood)
open WilsonKineticReference (wilsonReserve)
open WilsonKineticWinding (integerEnergy_nonneg integerEnergy_mono)

private lemma continuous_badMask {n : ℕ} (θ : ℝ) (B : Finset (Site 4 n)) :
    Continuous (badMask θ B) := by
  unfold badMask
  apply continuous_finsetProd
  intro x _
  exact continuous_const.sub (continuous_cellGood θ x)

lemma windingSourceRate_pos {α : ℝ} (hα : 0<α) : 0<windingSourceRate α :=
  div_pos (plaquetteSourceRate_pos hα) energyUpper_pos

theorem frozen_winding_source_rate : sourceRate≤windingSourceRate 4 := by
  have hC : localHistoryCoercivity 4≤1 :=
    WilsonKineticWindingSources.localHistoryCoercivity_four_le_radius.trans
      (by norm_num [SU2WilsonAveragedStability.localHistoryRadius])
  have hκ := SU2WilsonAveragedStability.localHistoryCoercivity_pos (by norm_num : (0:ℝ)<4)
  unfold windingSourceRate plaquetteSourceRate curvatureRate
  rw [min_eq_right hC]
  apply (le_div_iff₀ energyUpper_pos).mpr
  exact WilsonKineticResponse.sourceRate_mul_upper.trans (by linarith only [hκ])

/-- With no further pinned roots the flat reference attains the zero
minimum for both the unsourced and the locally sourced history costs. -/
theorem flat_current_tilted_cost_minimum {α β t : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (ht : 0≤t) (hrate : t≤windingSourceRate α)
    (n k : ℕ) (V : Field n) (hV : totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    let G (w : NoiseConfig n j) := fixedCost n j β α V w-
      t*β*integerEnergy k T (coarsestField n j (fixedRootMap n j V w))
    G 1=0 ∧ IsMinOn G Set.univ 1 := by
  let U (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j V w)
  let G (w : NoiseConfig n j) := fixedCost n j β α V w-t*β*integerEnergy k T (U w)
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have hE (w : NoiseConfig n j) : integerEnergy k T (U w)≤energyUpper*totalAction (doubleIndex n) (U w) :=
    (integerEnergy_mono k (subset_univ T) (U w)).trans
      ((WilsonKineticWinding.integerEnergy_upper k (U w)).trans
        (mul_le_mul_of_nonneg_right WilsonKineticWindingSources.integerEnergyUpper_le
          (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ (U w))))
  have h0 (w : NoiseConfig n j) : 0≤fixedCost n j β α V w := by
    exact historyCost_nonneg n j hβ'.le hα.le _
  have hF : fixedCost n j β α V 1=0 := by
    have h:=fixedCost_flat_potential_upper hα j hβ n V hV 1
    simp only [noisePotential,Pi.one_apply,potential_one,sum_const_zero,mul_zero] at h
    exact le_antisymm h (h0 1)
  have hV' : totalAction (doubleIndex n) (U 1)=0 := by
    change totalAction (doubleIndex n) (coarsestField n j (fixedRootMap n j V 1))=0
    rw [coarsest_fixedRootMap]
    change totalAction (doubleIndex n) (rootedSection n V 1)=0
    rw [rootedSection_one]
    exact referenceFamily_flat n V hV 1
  have hE' : integerEnergy k T (U 1)=0 := by
    have h:=hE 1
    rw [hV',mul_zero] at h
    exact le_antisymm h (integerEnergy_nonneg k T _)
  have hG : G 1=0 := by simp only [G,hF,hE',mul_zero,sub_zero]
  change G 1=0 ∧ IsMinOn G Set.univ 1
  refine ⟨hG,?_⟩
  intro w _
  rw [hG]
  have hs := mul_le_mul_of_nonneg_left (hE w) (mul_nonneg ht hβ'.le)
  have hC := coarsest_curvature_paid hα hβ'.le n j V w
  have hr : t*energyUpper≤curvatureRate α/4 :=
    (le_div_iff₀ energyUpper_pos).mp hrate
  have hf := mul_le_mul_of_nonneg_right hr
    (mul_nonneg hβ'.le (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ (U w)))
  change 0≤fixedCost n j β α V w-t*β*integerEnergy k T (U w)
  change β*curvatureRate α*totalAction (doubleIndex n) (U w)≤_ at hC
  nlinarith only [hs,hC,hf,h0 w]

/-- A physical selected bad pattern with the complete winding source,
under the actual normalized posterior at a flat retained field. -/
theorem pinned_flat_bad_source {α β t q θ u : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (ht : 0≤t) (hq : 0≤q)
    (hrate : t+q≤windingSourceRate α) (hθ : 0<θ)
    (n k : ℕ) (V : Field n) (hV : totalAction n V=0)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (hu : 0≤u)
    (hpin : ∀i∈P,β*potential (b i)≤u) (T : Finset (Plaquette 4 (doubleIndex n))) (B : Finset (Site 4 (doubleIndex n))) :
    let U (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j V w)
    let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
    (∫w,badMask θ B (U w)*Real.exp (t*β*integerEnergy k T (U w)) ∂pinnedLaw n j β α V P b)≤
      Real.exp (pinnedPlaquetteSourceEntropy α j u*T'.card-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)) := by
  let U (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j V w)
  let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
  let d:= -(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)
  let μ:=pinnedLaw n j β α V P b
  have hU : Continuous U:=(continuous_coarsestField n j).comp (continuous_fixedRootMap n V j)
  have hβ' := (historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  have hpt (w : NoiseConfig n j) :
      badMask θ B (U w)*Real.exp (t*β*integerEnergy k T (U w))≤
        Real.exp d*Real.exp (windingSourceRate α*β*integerEnergy k T' (U w)) := by
    apply (WilsonKernelSourcedCore.bad_mask_source_spending k hβ'.le ht hq hθ B T (U w)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hβ'.le)
      (integerEnergy_nonneg k T' _)
  have h1 := integral_mono (μ:=μ)
    (ci μ (((continuous_badMask θ B).comp hU).mul
      (continuous_const.mul ((continuous_integerEnergy k T).comp hU)).rexp))
    (ci μ (continuous_const.mul
      (continuous_const.mul ((continuous_integerEnergy k T').comp hU)).rexp)) hpt
  change (∫w,badMask θ B (U w)*Real.exp (t*β*integerEnergy k T (U w)) ∂μ)≤
    ∫w,Real.exp d*Real.exp (windingSourceRate α*β*integerEnergy k T' (U w)) ∂μ at h1
  change (∫w,badMask θ B (U w)*Real.exp (t*β*integerEnergy k T (U w)) ∂μ)≤_
  rw [integral_const_mul] at h1
  apply h1.trans
  rw [show pinnedPlaquetteSourceEntropy α j u*T'.card-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)=
      d+pinnedPlaquetteSourceEntropy α j u*T'.card by dsimp only [d]; ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (pinned_flat_winding_source hα j hβ n k V hV P b hu hpin T')
    (Real.exp_pos _).le

/-- A physical selected bad pattern with the complete winding source,
under the actual normalized posterior at a flat retained field. -/
theorem flat_current_bad_source {α β t q θ : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (ht : 0≤t) (hq : 0≤q)
    (hrate : t+q≤windingSourceRate α) (hθ : 0<θ)
    (n k : ℕ) (V : Field n) (hV : totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Finset (Site 4 (doubleIndex n))) :
    let U (w : NoiseConfig n j) := coarsestField n j (fixedRootMap n j V w)
    let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
    (∫w,badMask θ B (U w)*Real.exp (t*β*integerEnergy k T (U w)) ∂fixedLaw n j β α V)≤
      Real.exp (plaquetteSourceEntropy α j*T'.card-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)) := by
  simpa only [pinnedLaw_empty,pinnedPlaquetteSourceEntropy_zero] using
    pinned_flat_bad_source hα j hβ ht hq hrate hθ n k V hV ∅ 1 (le_refl (0:ℝ))
      (fun _ hi=>False.elim (notMem_empty _ hi)) T B

/-- The physical bad-source estimate for the literal first generated Wilson
weight and the next normalized kernel, at the calibrated widths 4 beta. -/
theorem first_generated_flat_bad_source {β t q θ : ℝ}
    (hβ : normalizerThreshold 4 1 1≤β) (ht : 0≤t) (hq : 0≤q)
    (hrate : t+q≤sourceRate) (hθ : 0<θ)
    (n k : ℕ) (V : Field n) (hV : totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Finset (Site 4 (doubleIndex n))) :
    let A := WilsonRegionalMinimum.wilsonPrefix n 0 β
    let W := currentWeight n (4*β) A V
    let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
    let U := rootedSection n V
    (∫u : RootConfig n,W u*badMask θ B (U u)*Real.exp (t*β*integerEnergy k T (U u)))/
      (∫u : RootConfig n,W u)≤
      Real.exp (plaquetteSourceEntropy 4 1*T'.card-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)) := by
  let F : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U=>badMask θ B U*Real.exp (t*β*integerEnergy k T U),
      (continuous_badMask θ B).mul (continuous_const.mul (continuous_integerEnergy k T)).rexp⟩
  have h := flat_current_bad_source (by norm_num : (0:ℝ)<4) 1 hβ ht hq (hrate.trans frozen_winding_source_rate) hθ n k V hV T B
  have he := coarsest_mark_two_steps n β 4 V F
  simp only [F,ContinuousMap.coe_mk,←mul_assoc] at he
  change (∫u : RootConfig n,
    currentWeight n (4*β) (SU2WilsonAveragedBlock.wilsonDensity (doubleIndex n) β) V u*
      badMask θ B (rootedSection n V u)*Real.exp (t*β*integerEnergy k T (rootedSection n V u)))/
    (∫u : RootConfig n,currentWeight n (4*β) (SU2WilsonAveragedBlock.wilsonDensity (doubleIndex n) β) V u)≤_
  rw [←he]
  exact h

end Mettapedia.QuantumTheory.YangMills.WilsonHistoryCollarConcentration
