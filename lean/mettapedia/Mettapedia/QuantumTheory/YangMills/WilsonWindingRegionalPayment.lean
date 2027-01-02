/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWindingHaarIncrement
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalLocalCost

/-!
# Complete winding sources in actual local Wilson Haar integrals

The literal source rate satisfies `sourceRate * referenceHessianBudget <= 10^-9`.
For a theta-regular base and a changed independent root set S, this bounds
its complete integer-path source increment by

  (8/10^9) * sum_{i in S} potential(u_i) + theta^2 * card(S)/(2*10^9).

Every root value is allowed, including antipodes, and source anchors T are
independent of S. The actual local Wilson witness cost absorbs the first
term with at most one quarter of its reserve. Haar integration then gives,
for beta>0, 4<=alpha<=8, retained chords<=q/sqrt(beta), p>0 and q>=0,

  E[exp(sigma*beta*(E_T(U)-E_T(referenceLift V))) * badMask_{p/sqrt(beta)}(B)]
    <= exp(2*beta*retainedAction + H*card(S)
           + q^2*card(S)/(2*10^9) - p^2*card(B)/16).

Here the root exterior equals its canonical reference value and the law is
the actual normalized primitive Wilson/kernel conditional. The exact local
and full conditional expectations agree. H is the existing localEntropy,
`8*log(4*514*25231360) <= 208`; it precedes all volume, reference-index,
field, source and root data.

The roots influencing the six plaquettes of B form an explicit patch of
cardinality at most 24*card(B). At every flat retained field, including
nontrivial holonomy, the reference source and retainedAction vanish. If
p^2>=768*H (in particular p>=400), the full source-marked bad insertion on
that patch is at most exp(-p^2*card(B)/32).

For a completed background rootedSection(V,xi) whose fine plaquettes are
physically regular, a second theorem retains both its local root-potential
debit and its exact exterior/reference partition ratio. This is not a bound
from regular boundary data alone. The remaining debit is explicit even
when physically regular backgrounds have large root coordinates.

A separate comparison tempers only the positive interior/kernel cost,
retaining boundaryAction at its original coefficient. This positive cost
vanishes at referenceLift(V) for every retained V; the extensive background
is no longer tempered. Its partition ratio is still an obligation.

These are primitive Haar-integral estimates. They do not identify the
actual generated prior with the completed reference, match a source-induced
minimum shift, pay nonflat boundary debits, localize the complete source's
exterior dependence, construct connected activities, or bound their four
interface/cutoff derivatives. The reference index is not integration depth.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Finset MeasureTheory Set
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonWindingRegionalPayment
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRegional
open SU2WilsonAveragedPaths SU2WilsonAveragedKernel SU2WilsonAveragedClassical
open SU2WilsonAveragedNormalizer WilsonConditionalKinetic WilsonKineticWinding
open WilsonKineticReference WilsonKineticResponse WilsonConditionalReference
open SU2WilsonAveragedGaussianAnalytic SU2WilsonAveragedStability
open Mettapedia.Analysis

/-- A rational bound for the unchanged frozen source rate and the existing response budget. -/
lemma frozen_rate_hessian_nanobudget : sourceRate*referenceHessianBudget ≤ (1:ℝ)/1000000000 := by
  have hd := WilsonKineticCalibration.factorDecayRate_lower
  have hd0 := factorDecayRate_pos
  have hσ := sourceRate_pos.le
  have hCE : kernelBudget^2 ≤ energyUpper := by
    unfold energyUpper
    linarith only [wilsonReserve_pos]
  have hCW : wilsonReserve ≤ energyUpper := le_add_of_nonneg_right (sq_nonneg _)
  have hsk := (mul_le_mul_of_nonneg_left hCE hσ).trans sourceRate_mul_upper
  have hsw := (mul_le_mul_of_nonneg_left hCW hσ).trans sourceRate_mul_upper
  have he : Real.exp (factorDecayRate/4) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith only [WilsonKineticCalibration.factorDecayRate_le_one])).trans Real.exp_one_lt_three.le
  have hinv : 1/factorDecayRate ≤ (10:ℝ)^38 := by
    apply (div_le_iff₀ hd0).mpr
    nlinarith only [hd]
  have hpoly : (32/factorDecayRate)^3 ≤ (32*(10:ℝ)^38)^3 :=
    pow_le_pow_left₀ (div_nonneg (by norm_num) hd0.le)
      (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 32)) 3
  have hpair : pairResponseBudget 3=12*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3*kernelBudget^2 := by
    unfold pairResponseBudget responseOrder kernelBudget
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hd0.ne']
    ring
  have hcoef : (54*12:ℝ)*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3 ≤
      (54*12:ℝ)*3*(32*(10:ℝ)^38)^3 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hpoly
      (by positivity) (by norm_num)
  have hh := mul_le_mul hcoef hsk (mul_nonneg hσ (sq_nonneg _)) (by norm_num)
  have hh' : sourceRate*(54*pairResponseBudget 3) ≤
      ((54*12:ℝ)*3*(32*(10:ℝ)^38)^3)*(localHistoryCoercivity 4/16) := by
    refine le_trans (le_of_eq ?_) hh
    rw [hpair]
    ring
  have hw := mul_le_mul_of_nonneg_left hsw (by norm_num : (0:ℝ) ≤ 9648)
  have hK := mul_le_mul_of_nonneg_left WilsonKineticCalibration.localHistoryCoercivity_upper
    (by norm_num : (0:ℝ) ≤ (9648+(54*12:ℝ)*3*(32*(10:ℝ)^38)^3)/16)
  unfold referenceHessianBudget
  nlinarith only [hh',hw,hK]


/-- Positive interior Wilson and original normalized-kernel cost; the retained boundary action is separate. -/
def interiorCost (n : ℕ) (β s : ℝ) (V : Field n) (u : RootConfig n) : ℝ :=
  β*interiorAction (rootedSection n V u)+
    ∑l : Link 4 n,relativeKernelCost s (mean (rootedSection n V u) l) (V l)

lemma interiorCost_split (n : ℕ) (β s : ℝ) (V : Field n) (u : RootConfig n) :
    WilsonRegionalNormalization.cost β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V u=
      interiorCost n β s V u+β*boundaryAction (rootedSection n V u) := by
  have hh:=classicalAction_split 0 V (rootedSection n V u)
  simp only [classicalAction,positiveAction,zero_mul,add_zero] at hh
  unfold WilsonRegionalNormalization.cost interiorCost
  rw [hh]
  ring

lemma relativeKernelCost_aligned (s : ℝ) (v : SU2) :
    relativeKernelCost s (quaternion v) v=0 := by
  rw [relativeKernelCost_eq,norm_quaternion]
  simp only [pairing,real_inner_self_eq_norm_sq,norm_quaternion,one_pow,sub_self,mul_zero,
    radialRemainder,sub_self,mul_one,add_zero]

/-- The fluctuation cost vanishes at every retained reference lift. -/
lemma interiorCost_reference (n : ℕ) (β s : ℝ) (V : Field n) : interiorCost n β s V 1=0 := by
  simp only [interiorCost,rootedSection_one,interiorAction_reference,mul_zero,
    mean_referenceLift,relativeKernelCost_aligned,sum_const_zero,add_zero]

lemma interiorCost_lower (n : ℕ) {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤s)
    (V : Field n) (u : RootConfig n) :
    (β/65544)*SU2HaarLaplace.coordinatePotential u≤ interiorCost n β s V u := by
  let U:=rootedSection n V u
  have hP:=softPenalty_nonneg V U
  have hk:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    relativeKernelCost_ge (show 0≤s by linarith) (norm_mean_le U l) (V l))
  simp only [←mul_sum] at hk
  change s*softPenalty V U≤_ at hk
  have hd:=rootedDistance_le_positiveAction (by norm_num : (0:ℝ)<4) V U
  norm_num only [show (32:ℝ)/4=8 by norm_num,show (65536:ℝ)+8=65544 by norm_num] at hd
  rw [rootedDistance_rootedSection] at hd
  have hd':=mul_le_mul_of_nonneg_left hd hβ
  have hm:=mul_le_mul_of_nonneg_right hs hP
  change _≤β*interiorAction U+_
  unfold positiveAction at hd'
  dsimp only [SU2HaarLaplace.coordinatePotential]
  nlinarith only [hd',hk,hm]

lemma supported_source_increment (n j : ℕ) (U : Field (doubleIndex n)) {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (A : SU2WilsonAveragedRooted.Tangent n) (hA : ∀i∉S,A i=0) (hπ : ∀i∈S,‖A i‖≤Real.pi) :
    sourceRate*|integerEnergy j T (WilsonWindingHaarIncrement.field n U A)-integerEnergy j T U|≤
      (8/1000000000:ℝ)*(∑i∈S,potential (expChart (A i)))+
        (1/2000000000:ℝ)*θ^2*(S.card:ℝ) := by
  have hm0 : 0≤Mettapedia.ProbabilityTheory.LocalConvexity.mass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hmass : Mettapedia.ProbabilityTheory.LocalConvexity.mass A≤8*(∑i∈S,potential (expChart (A i))) := by
    have he : Mettapedia.ProbabilityTheory.LocalConvexity.mass A=∑i∈S,‖A i‖^2 := by
      apply (sum_subset (subset_univ S) (fun i _ hi=>by simp only [hA i hi,norm_zero,zero_pow (by decide : (2:ℕ)≠0)])).symm
    rw [he,mul_sum]
    apply sum_le_sum
    intro i hi
    have hh:=SU2HaarLaplace.potential_expChart_lower (hπ i hi)
    have hπ2 : Real.pi^2≤16:=by nlinarith only [Real.pi_le_four,Real.pi_pos]
    have hp0:=(potential_bounds (expChart (A i))).1
    have hh':=mul_le_mul_of_nonneg_left hh (sq_nonneg Real.pi)
    have heq : Real.pi^2*(2/Real.pi^2*‖A i‖^2)=2*‖A i‖^2 := by field_simp
    rw [heq] at hh'
    nlinarith only [hh',hπ2,hp0]
  have hI:=mul_le_mul_of_nonneg_left
    (WilsonWindingHaarIncrement.energy_increment_supported n j U hθ hU T S A hA) sourceRate_pos.le
  have hB:=mul_le_mul_of_nonneg_right frozen_rate_hessian_nanobudget
    (show 0≤Mettapedia.ProbabilityTheory.LocalConvexity.mass A+(θ^2/2)*(S.card:ℝ) by positivity [hm0])
  have hI' : sourceRate*|integerEnergy j T (WilsonWindingHaarIncrement.field n U A)-integerEnergy j T U|≤
      (1/1000000000:ℝ)*(Mettapedia.ProbabilityTheory.LocalConvexity.mass A+(θ^2/2)*(S.card:ℝ)) :=
    hI.trans (by simpa only [mul_assoc] using hB)
  nlinarith only [hI',hmass]

lemma root_source_increment (n j : ℕ) (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (u : RootConfig n) (hu : ∀i∉S,u i=1) :
    sourceRate*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V)|≤
      (8/1000000000:ℝ)*(∑i∈S,potential (u i))+(1/2000000000:ℝ)*θ^2*(S.card:ℝ) := by
  obtain ⟨A,hA,hπ,he⟩:=WilsonWindingHaarIncrement.exists_root_log n S u hu
  have hh:=supported_source_increment n j (referenceLift V) hθ (fine_reference_chord V hθ hV)
    T S A hA (fun i _=>hπ i)
  have hfield : WilsonWindingHaarIncrement.field n (referenceLift V) A=rootedSection n V u := by
    rw [←rootedSection_one n V,WilsonWindingHaarIncrement.field_eq_rootedSection]
    congr 1
    funext i
    simp only [WilsonWindingHaarIncrement.rotateRoot,he,Pi.one_apply,mul_one]
  simpa only [hfield,he] using hh

/-- The complete source costs at most one quarter of the actual local Wilson witness cost. -/
lemma local_source_debit (n j : ℕ) {β α θ : ℝ} (hβ : 0≤β) (hα : 4≤α) (hθ : 0≤θ)
    (V : Field n) (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) (u : RootConfig n) (hu : ∀i∉S,u i=1) :
    sourceRate*β*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V)|≤
      (1/4:ℝ)*WilsonRegionalLocalCost.localCost β α V S B u+
        (β/2000000000)*θ^2*(S.card:ℝ) := by
  have hs:=mul_le_mul_of_nonneg_left (root_source_increment n j V hθ hV T S u hu) hβ
  have hc:=WilsonRegionalLocalCost.localCost_coercive hβ hα V S B u
  have hc0:=WilsonRegionalLocalCost.localCost_nonneg hβ (show 0≤α by linarith) V S B u
  nlinarith only [hs,hc,hc0]



lemma local_sourced_bad_cost (n j : ℕ) {β α θv θb : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (hθv : 0≤θv) (hθb : 0<θb)
    (V : Field n) (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θv)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) (u : RootConfig n) (hu : ∀i∉S,u i=1)
    (hbad : WilsonFieldPartition.badMask θb B (rootedSection n V u)≠0) :
    (β/(4*25231360))*(∑i∈S,potential (u i))+(β/16)*θb^2*(B.card:ℝ)≤
      WilsonRegionalLocalCost.localCost β α V S B u-
        sourceRate*β*(integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V))+
        (β/2000000000)*θv^2*(S.card:ℝ) := by
  have hsrc:=local_source_debit n j hβ hα hθv V hV T S B u hu
  have hc:=WilsonRegionalLocalCost.localCost_coercive hβ hα V S B u
  have ha:=WilsonRegionalLocalCost.localCost_action hβ (show 0≤α by linarith) V S B u
  have hw:=mul_le_mul_of_nonneg_left
    (WilsonRegionalLocalCost.badMask_localAction hθb S B (rootedSection n V u) hbad) hβ
  have hσβ : 0≤sourceRate*β:=mul_nonneg sourceRate_pos.le hβ
  have hsign:=mul_le_mul_of_nonneg_left
    (le_abs_self (integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V))) hσβ
  nlinarith only [hsrc,hc,ha,hw,hsign]

private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ℝ} (hf : Continuous f) :
    Integrable f μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

open WilsonRegionalLocalCost
open WilsonRegionalBoundaryPayment (boundaryBadMask)



/-- A complete source-marked local Haar integral with the exact reference denominator. -/
lemma local_source_bad (n j : ℕ) {β α θv θb : ℝ} (hβ : 0<β) (hα : 4≤α) (hα8 : α≤8)
    (hθv : 0≤θv) (hθb : 0<θb)
    (V : Field n) (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θv)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) :
    (∫u : S→SU2,Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset (1 : RootConfig n) S u))-
          integerEnergy j T (referenceLift V)))*
        boundaryBadMask θb B V S 1 u*localWeight β α V S B 1 u)/localPartition β α V S B 1≤
      Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+
        (β/2000000000)*θv^2*(S.card:ℝ)-(β/16)*θb^2*(B.card:ℝ)) := by
  let F : C(S→SU2,ℝ):=⟨fun u=>sourceRate*β*
    (integerEnergy j T (rootedSection n V (Function.updateFinset (1 : RootConfig n) S u))-
      integerEnergy j T (referenceLift V)),by
        have hup:=WilsonPinnedIntegral.continuous_updateFinset (1 : RootConfig n) S
        fun_prop⟩
  apply local_bad_of_debit hβ hα hα8 V S B 1 F
    ((β/2000000000)*θv^2*(S.card:ℝ)) ((β/16)*θb^2*(B.card:ℝ))
  intro u hbad
  have hu : ∀i∉S,Function.updateFinset (1 : RootConfig n) S u i=1 := by
    intro i hi
    simp only [Function.updateFinset,dite_eq_right hi,Pi.one_apply]
  have hh:=local_sourced_bad_cost n j hβ.le hα hθv hθb V hV T S B _ hu hbad
  rw [selected_mass_update] at hh
  exact hh


lemma thermal_local_source_bad (n j : ℕ) {β α p q : ℝ} (hβ : 0<β) (hα : 4≤α) (hα8 : α≤8)
    (hp : 0<p) (hq : 0≤q)
    (V : Field n) (hV : ∀a : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt a i)))-1‖≤q/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) :
    (∫u : S→SU2,Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset (1 : RootConfig n) S u))-
          integerEnergy j T (referenceLift V)))*
        boundaryBadMask (p/Real.sqrt β) B V S 1 u*localWeight β α V S B 1 u)/localPartition β α V S B 1≤
      Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+
        (q^2/2000000000)*(S.card:ℝ)-(p^2/16)*(B.card:ℝ)) := by
  have hh:=local_source_bad n j hβ hα hα8 (div_nonneg hq (Real.sqrt_nonneg β))
    (div_pos hp (Real.sqrt_pos.mpr hβ)) V hV T S B
  have hq' : (β/2000000000)*(q/Real.sqrt β)^2=q^2/2000000000 := by
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  have hp' : (β/16)*(p/Real.sqrt β)^2=p^2/16 := by
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  rwa [hq',hp'] at hh

/-- Exact local-factor cancellation gives the actual normalized primitive conditional estimate. -/
lemma actual_thermal_source_bad (n j : ℕ) {β α p q : ℝ} (hβ : 0<β) (hα : 4≤α) (hα8 : α≤8)
    (hp : 0<p) (hq : 0≤q)
    (V : Field n) (hV : ∀a : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt a i)))-1‖≤q/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) :
    (∫u : S→SU2,Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset (1 : RootConfig n) S u))-
          integerEnergy j T (referenceLift V)))*boundaryBadMask (p/Real.sqrt β) B V S 1 u*
        WilsonRegionalBoundaryPayment.boundaryWeight β (α*β)
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S 1 u)/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β)
        (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S 1≤
      Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+
        (q^2/2000000000)*(S.card:ℝ)-(p^2/16)*(B.card:ℝ)) := by
  rw [←local_expectation_eq_actual β α V S B 1
    (fun u : S→SU2=>Real.exp (sourceRate*β*
      (integerEnergy j T (rootedSection n V (Function.updateFinset (1 : RootConfig n) S u))-
        integerEnergy j T (referenceLift V)))*boundaryBadMask (p/Real.sqrt β) B V S 1 u)]
  exact thermal_local_source_bad n j hβ hα hα8 hp hq V hV T S B

lemma flat_thermal_source_bad (n j : ℕ) {β α p : ℝ} (hβ : 0<β) (hα : 4≤α) (hα8 : α≤8)
    (hp : 0<p) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) :
    (∫u : S→SU2,Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset (1 : RootConfig n) S u))-
          integerEnergy j T (referenceLift V)))*
        boundaryBadMask (p/Real.sqrt β) B V S 1 u*localWeight β α V S B 1 u)/localPartition β α V S B 1≤
      Real.exp (localEntropy*(S.card:ℝ)-(p^2/16)*(B.card:ℝ)) := by
  have hv (a : Plaquette 4 n) : ‖quaternion (holonomy (fun i=>V (linkAt a i)))-1‖≤(0:ℝ)/Real.sqrt β := by
    have hh : potential (holonomy (fun i=>V (linkAt a i)))=0 :=
      le_antisymm ((SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction n V a).trans_eq hV) (potential_bounds _).1
    have hn:=norm_quaternion_sub_one_sq (holonomy (fun i=>V (linkAt a i)))
    rw [hh,mul_zero] at hn
    have hz : ‖quaternion (holonomy (fun i=>V (linkAt a i)))-1‖=0 := by nlinarith only [hn,norm_nonneg (quaternion (holonomy (fun i=>V (linkAt a i)))-1)]
    simp only [hz,zero_div,le_refl]
  simpa only [retainedAction_flat V hV S B,mul_zero,zero_add,zero_pow (by decide : (2:ℕ)≠0),zero_div,zero_mul,add_zero] using
    thermal_local_source_bad n j hβ hα hα8 hp (le_rfl : (0:ℝ)≤0) V hv T S B



@[fun_prop] lemma continuous_interiorCost (n : ℕ) (β s : ℝ) (V : Field n) :
    Continuous (interiorCost n β s V) := by
  unfold interiorCost
  apply Continuous.add
  · refine Continuous.const_mul ?_ β
    apply continuous_finsetSum
    intro p _
    by_cases hp : IsInterior p
    · simp only [ite_eq_left hp]
      simpa only [Function.comp_def,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using
        (SU2WilsonAssembly.ScaleTwo.plaquetteAction p).continuous.comp (continuous_rootedSection n V)
    · simp only [ite_eq_right hp]
      exact continuous_const
  · apply continuous_finsetSum
    intro l _
    unfold relativeKernelCost
    have hp : Continuous (fun u : RootConfig n => ((s,mean (rootedSection n V u) l),V l)) := by fun_prop
    have h := continuous_rho.comp hp
    have hc : Continuous (fun u : RootConfig n=>rho s (mean (rootedSection n V u) l) (V l)) := h
    exact (hc.log (fun u=>(rho_pos _ _ _).ne')).neg.add continuous_const

lemma interior_source_debit (n j : ℕ) {β s θ : ℝ} (hβ : 0≤β) (hs : 4*β≤s) (hθ : 0≤θ)
    (V : Field n) (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (u : RootConfig n) (hu : ∀i∉S,u i=1) :
    sourceRate*β*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V)|≤
      (1/8:ℝ)*interiorCost n β s V u+(β/2000000000)*θ^2*(S.card:ℝ) := by
  have hs':=mul_le_mul_of_nonneg_left (root_source_increment n j V hθ hV T S u hu) hβ
  have he : (∑i∈S,potential (u i))=SU2HaarLaplace.coordinatePotential u := by
    apply sum_subset (subset_univ S)
    intro i _ hi
    simp only [hu i hi,SU2WilsonAssembly.Periodic.potential_one]
  rw [he] at hs'
  have hc:=interiorCost_lower n hβ hs V u
  have hd : 0≤SU2HaarLaplace.coordinatePotential u := sum_nonneg (fun _ _=>(potential_bounds _).1)
  have hc0 : 0≤ interiorCost n β s V u := (mul_nonneg (by positivity) hd).trans hc
  nlinarith only [hs',hc,hc0]

lemma source_cost_split_lower (n j : ℕ) {β s θ : ℝ} (hβ : 0≤β) (hs : 4*β≤s) (hθ : 0≤θ)
    (V : Field n) (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (u : RootConfig n) (hu : ∀i∉S,u i=1) :
    (7/8:ℝ)*interiorCost n β s V u+β*boundaryAction (rootedSection n V u)-
        (β/2000000000)*θ^2*(S.card:ℝ)≤
      WilsonRegionalNormalization.cost β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V u-
        sourceRate*β*(integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V)) := by
  have hh:=interior_source_debit n j hβ hs hθ V hV T S u hu
  have hsign:=mul_le_mul_of_nonneg_left
    (le_abs_self (integerEnergy j T (rootedSection n V u)-integerEnergy j T (referenceLift V)))
    (mul_nonneg sourceRate_pos.le hβ)
  rw [interiorCost_split]
  linarith only [hh,hsign]

/-- Temper only the fluctuation cost and preserve the retained boundary action. -/
lemma regional_source_ratio_preserving_boundary (n j : ℕ) {β s θ : ℝ} (hβ : 0≤β)
    (hs : 4*β≤s) (hθ : 0≤θ)
    (V : Field n) (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n)) :
    (∫u : S→SU2,Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (WilsonRegionalNormalization.patch S u))-
          integerEnergy j T (referenceLift V)))*
        WilsonRegionalNormalization.regionWeight β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S u)/
      WilsonRegionalNormalization.regionPartition β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S≤
    Real.exp ((β/2000000000)*θ^2*(S.card:ℝ))*
        (∫u : S→SU2,Real.exp (-(7/8:ℝ)*interiorCost n β s V (WilsonRegionalNormalization.patch S u)-
          β*boundaryAction (rootedSection n V (WilsonRegionalNormalization.patch S u))))/
      WilsonRegionalNormalization.regionPartition β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S := by
  have hboundary : Continuous (fun u : RootConfig n=>boundaryAction (rootedSection n V u)) := by
    unfold boundaryAction
    apply continuous_finsetSum
    intro p _
    by_cases hp : IsInterior p
    · simp only [ite_eq_left hp]
      exact continuous_const
    · simp only [ite_eq_right hp]
      simpa only [Function.comp_def,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using
        (SU2WilsonAssembly.ScaleTwo.plaquetteAction p).continuous.comp (continuous_rootedSection n V)
  have hboundary' : Continuous (fun u : S→SU2=>boundaryAction (rootedSection n V (WilsonRegionalNormalization.patch S u))) :=
    hboundary.comp (WilsonRegionalNormalization.continuous_patch S)
  have hi := integral_mono
    (ci volume (by fun_prop) : Integrable (fun u : S→SU2=>Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (WilsonRegionalNormalization.patch S u))-
          integerEnergy j T (referenceLift V)))*
        WilsonRegionalNormalization.regionWeight β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S u) volume)
    (ci volume (by fun_prop) : Integrable (fun u : S→SU2=>
      Real.exp ((β/2000000000)*θ^2*(S.card:ℝ))*
        Real.exp (-(7/8:ℝ)*interiorCost n β s V (WilsonRegionalNormalization.patch S u)-
          β*boundaryAction (rootedSection n V (WilsonRegionalNormalization.patch S u)))) volume)
    (fun u=>by
      have hu : ∀i∉S,WilsonRegionalNormalization.patch S u i=1 := by
        intro i hi
        simp only [WilsonRegionalNormalization.patch,Function.updateFinset,dite_eq_right hi,Pi.one_apply]
      have hh:=source_cost_split_lower n j hβ hs hθ V hV T S _ hu
      change Real.exp _*Real.exp _≤Real.exp _*Real.exp _
      rw [←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hh])
  rw [integral_const_mul] at hi
  exact div_le_div_of_nonneg_right hi (WilsonRegionalNormalization.regionPartition_pos β s
    (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S).le



lemma potential_relative_le (u v : SU2) : potential (u*v⁻¹)≤2*(potential u+potential v) := by
  have he:=WilsonKineticCompletion.inner_chord u v
  have hh:=(abs_le.mp (WilsonKineticCompletion.abs_inner_chord_le u v)).1
  linarith only [he,hh]

lemma background_source_increment (n j : ℕ) (V : Field n) (ξ : RootConfig n) {θ : ℝ} (hθ : 0≤θ)
    (hξ : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>rootedSection n V ξ (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (u : RootConfig n) (hu : ∀i∉S,u i=ξ i) :
    sourceRate*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V ξ)|≤
      (16/1000000000:ℝ)*(∑i∈S,potential (u i))+
      (16/1000000000:ℝ)*(∑i∈S,potential (ξ i))+(1/2000000000:ℝ)*θ^2*(S.card:ℝ) := by
  let v : RootConfig n:=fun i=>u i*(ξ i)⁻¹
  have hv : ∀i∉S,v i=1 := by intro i hi;dsimp only [v];rw [hu i hi,mul_inv_cancel]
  obtain ⟨A,hA,hπ,he⟩:=WilsonWindingHaarIncrement.exists_root_log n S v hv
  have hh:=supported_source_increment n j (rootedSection n V ξ) hθ hξ T S A hA (fun i _=>hπ i)
  have hfield : WilsonWindingHaarIncrement.field n (rootedSection n V ξ) A=rootedSection n V u := by
    rw [WilsonWindingHaarIncrement.field_eq_rootedSection]
    congr 1
    funext i
    simp only [WilsonWindingHaarIncrement.rotateRoot,he,v,mul_assoc,inv_mul_cancel,mul_one]
  rw [hfield] at hh
  have hsum : (∑i∈S,potential (expChart (A i)))≤2*(∑i∈S,potential (u i))+2*(∑i∈S,potential (ξ i)) := by
    simp_rw [he]
    exact (sum_le_sum (fun i _=>potential_relative_le (u i) (ξ i))).trans_eq (by
      simp only [mul_add,sum_add_distrib,←mul_sum])
  nlinarith only [hh,hsum]

lemma background_local_source_debit (n j : ℕ) {β α θ : ℝ} (hβ : 0≤β) (hα : 4≤α) (hθ : 0≤θ)
    (V : Field n) (ξ : RootConfig n)
    (hξ : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>rootedSection n V ξ (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) (u : RootConfig n) (hu : ∀i∉S,u i=ξ i) :
    sourceRate*β*|integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V ξ)|≤
      (1/2:ℝ)*localCost β α V S B u+
        (16*β/1000000000)*(∑i∈S,potential (ξ i))+(β/2000000000)*θ^2*(S.card:ℝ) := by
  have hs:=mul_le_mul_of_nonneg_left (background_source_increment n j V ξ hθ hξ T S u hu) hβ
  have hc:=localCost_coercive hβ hα V S B u
  have hc0:=localCost_nonneg hβ (show 0≤α by linarith) V S B u
  nlinarith only [hs,hc,hc0]

lemma background_sourced_bad_cost (n j : ℕ) {β α θ θb : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (hθ : 0≤θ) (hθb : 0<θb)
    (V : Field n) (ξ : RootConfig n)
    (hξ : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>rootedSection n V ξ (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) (u : RootConfig n) (hu : ∀i∉S,u i=ξ i)
    (hbad : WilsonFieldPartition.badMask θb B (rootedSection n V u)≠0) :
    (β/(4*25231360))*(∑i∈S,potential (u i))+(β/32)*θb^2*(B.card:ℝ)≤
      localCost β α V S B u-
        sourceRate*β*(integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V ξ))+
        (16*β/1000000000)*(∑i∈S,potential (ξ i))+(β/2000000000)*θ^2*(S.card:ℝ) := by
  have hsrc:=background_local_source_debit n j hβ hα hθ V ξ hξ T S B u hu
  have hc:=localCost_coercive hβ hα V S B u
  have ha:=localCost_action hβ (show 0≤α by linarith) V S B u
  have hw:=mul_le_mul_of_nonneg_left (badMask_localAction hθb S B (rootedSection n V u) hbad) hβ
  have hsign:=mul_le_mul_of_nonneg_left
    (le_abs_self (integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V ξ)))
    (mul_nonneg sourceRate_pos.le hβ)
  nlinarith only [hsrc,hc,ha,hw,hsign]

/-- A regular physical background retains its root displacement debit and reference normalization. -/
lemma background_local_source_bad (n j : ℕ) {β α θ θb : ℝ} (hβ : 0<β)
    (hα : 4≤α) (hα8 : α≤8) (hθ : 0≤θ) (hθb : 0<θb)
    (V : Field n) (ξ : RootConfig n)
    (hξ : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>rootedSection n V ξ (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) :
    (∫u : S→SU2,Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
          integerEnergy j T (rootedSection n V ξ)))*boundaryBadMask θb B V S ξ u*localWeight β α V S B ξ u)/
      localPartition β α V S B 1≤
    Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+
      ((16*β/1000000000)*(∑i∈S,potential (ξ i))+(β/2000000000)*θ^2*(S.card:ℝ))-
        (β/32)*θb^2*(B.card:ℝ)) := by
  let F : C(S→SU2,ℝ):=⟨fun u=>sourceRate*β*
    (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
      integerEnergy j T (rootedSection n V ξ)),by
        have hup:=WilsonPinnedIntegral.continuous_updateFinset ξ S
        fun_prop⟩
  apply local_bad_of_debit hβ hα hα8 V S B ξ F
    ((16*β/1000000000)*(∑i∈S,potential (ξ i))+(β/2000000000)*θ^2*(S.card:ℝ))
    ((β/32)*θb^2*(B.card:ℝ))
  intro u hbad
  have hu : ∀i∉S,Function.updateFinset ξ S u i=ξ i := by
    intro i hi
    simp only [Function.updateFinset,dite_eq_right hi]
  have hh:=background_sourced_bad_cost n j hβ.le hα hθ hθb V ξ hξ T S B _ hu hbad
  rw [selected_mass_update] at hh
  simpa only [F,ContinuousMap.coe_mk,add_assoc] using hh



/-- The actual exterior conditional retains its exact local/reference partition ratio. -/
lemma actual_background_source_bad (n j : ℕ) {β α θ θb : ℝ} (hβ : 0<β)
    (hα : 4≤α) (hα8 : α≤8) (hθ : 0≤θ) (hθb : 0<θb)
    (V : Field n) (ξ : RootConfig n)
    (hξ : ∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy (fun i=>rootedSection n V ξ (linkAt p i)))-1‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) :
    (localPartition β α V S B ξ/localPartition β α V S B 1)*
      ((∫u : S→SU2,Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
          integerEnergy j T (rootedSection n V ξ)))*boundaryBadMask θb B V S ξ u*
        WilsonRegionalBoundaryPayment.boundaryWeight β (α*β)
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u)/
        WilsonRegionalBoundaryPayment.boundaryPartition β (α*β)
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ)≤
    Real.exp (2*β*retainedAction V S B+localEntropy*(S.card:ℝ)+
      ((16*β/1000000000)*(∑i∈S,potential (ξ i))+(β/2000000000)*θ^2*(S.card:ℝ))-
        (β/32)*θb^2*(B.card:ℝ)) := by
  rw [local_ratio_actual β α V S B ξ
    (fun u : S→SU2=>Real.exp (sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
          integerEnergy j T (rootedSection n V ξ)))*boundaryBadMask θb B V S ξ u)]
  exact background_local_source_bad n j hβ hα hα8 hθ hθb V ξ hξ T S B


/-- All independent roots influencing the six positive plaquettes based in B. -/
def badRootPatch (n : ℕ) (B : Finset (Site 4 (doubleIndex n))) : Finset (RootIndex n) :=
  (B×ˢ(univ : Finset (Plane 4))).biUnion (fun p=>(support p).biUnion (rootSupport n))

lemma badRootPatch_contains (n : ℕ) (B : Finset (Site 4 (doubleIndex n)))
    (x : Site 4 (doubleIndex n)) (hx : x∈B) (a : Plane 4) (e : Link 4 (doubleIndex n))
    (he : e∈support (x,a)) (i : RootIndex n) (hi : i∈rootSupport n e) : i∈badRootPatch n B := by
  apply mem_biUnion.mpr
  exact ⟨(x,a),mem_product.mpr ⟨hx,mem_univ _⟩,mem_biUnion.mpr ⟨e,he,hi⟩⟩

lemma badRootPatch_card (n : ℕ) (B : Finset (Site 4 (doubleIndex n))) :
    (badRootPatch n B).card≤24*B.card := by
  apply card_biUnion_le.trans
  have hp (p : Plaquette 4 (doubleIndex n)) : ((support p).biUnion (rootSupport n)).card≤4 := by
    apply card_biUnion_le.trans
    have hh : (∑e∈support p,(rootSupport n e).card)≤∑_e∈support p,1 :=
      sum_le_sum (fun e _=>card_rootSupport_le n e)
    simpa only [sum_const,smul_eq_mul,mul_one] using hh.trans (by simpa using card_support_le p)
  apply (sum_le_sum (fun p _=>hp p)).trans_eq
  have hplane : (univ : Finset (Plane 4)).card=6 := by decide
  simp only [sum_const,card_product,hplane,smul_eq_mul]
  omega

lemma reference_source_flat (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) : integerEnergy j T (referenceLift V)=0 := by
  have hh:=integerEnergy_upper j (referenceLift V)
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hV,mul_zero,mul_zero] at hh
  have hm:=integerEnergy_mono j (subset_univ T) (referenceLift V)
  exact le_antisymm (hm.trans hh) (integerEnergy_nonneg j T (referenceLift V))

lemma flat_local_source_price (n j : ℕ) {β α p : ℝ} (hβ : 0<β) (hα : 4≤α) (hα8 : α≤8)
    (hp : 0<p) (hp2 : 768*localEntropy≤p^2)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Finset (Site 4 (doubleIndex n))) :
    (∫u : badRootPatch n B→SU2,Real.exp (sourceRate*β*
        integerEnergy j T (rootedSection n V (Function.updateFinset (1 : RootConfig n) (badRootPatch n B) u)))*
        boundaryBadMask (p/Real.sqrt β) B V (badRootPatch n B) 1 u*
        localWeight β α V (badRootPatch n B) B 1 u)/localPartition β α V (badRootPatch n B) B 1≤
      Real.exp (-(p^2/32)*(B.card:ℝ)) := by
  have hh:=flat_thermal_source_bad n j hβ hα hα8 hp V hV T (badRootPatch n B) B
  rw [reference_source_flat n j V hV T] at hh
  simp only [sub_zero] at hh
  apply hh.trans
  apply Real.exp_le_exp.mpr
  have hc : ((badRootPatch n B).card:ℝ)≤24*(B.card:ℝ) := by exact_mod_cast badRootPatch_card n B
  have hhc:=mul_le_mul_of_nonneg_left hc localEntropy_pos.le
  have hp':=mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg B.card : (0:ℝ)≤(B.card:ℝ))
  nlinarith only [hhc,hp']



/-- A full Haar source-marked bad-pattern price at any flat retained holonomy. -/
lemma flat_actual_source_price (n j : ℕ) {β α p : ℝ} (hβ : 0<β) (hα : 4≤α) (hα8 : α≤8)
    (hp : 0<p) (hp2 : 768*localEntropy≤p^2)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Finset (Site 4 (doubleIndex n))) :
    (∫u : badRootPatch n B→SU2,Real.exp (sourceRate*β*
        integerEnergy j T (rootedSection n V (Function.updateFinset (1 : RootConfig n) (badRootPatch n B) u)))*
        boundaryBadMask (p/Real.sqrt β) B V (badRootPatch n B) 1 u*
        WilsonRegionalBoundaryPayment.boundaryWeight β (α*β)
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V (badRootPatch n B) 1 u)/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β)
        (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V (badRootPatch n B) 1≤
      Real.exp (-(p^2/32)*(B.card:ℝ)) := by
  rw [←local_expectation_eq_actual β α V (badRootPatch n B) B 1
    (fun u : badRootPatch n B→SU2=>Real.exp (sourceRate*β*
        integerEnergy j T (rootedSection n V (Function.updateFinset (1 : RootConfig n) (badRootPatch n B) u)))*
      boundaryBadMask (p/Real.sqrt β) B V (badRootPatch n B) 1 u)]
  exact flat_local_source_price n j hβ hα hα8 hp hp2 V hV T B



lemma localEntropy_le : localEntropy≤208 := by
  have he : (8/3:ℝ)≤Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hh:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) he 26
  have hex : (8/3:ℝ)^26≤Real.exp 26 := by
    simpa [←Real.exp_nat_mul] using hh
  have hc : (4*514*25231360:ℝ)≤(8/3:ℝ)^26 := by norm_num
  have hl:=Real.log_le_log (by norm_num : (0:ℝ)<4*514*25231360) (hc.trans hex)
  rw [Real.log_exp] at hl
  unfold localEntropy
  linarith only [hl]

/-- The explicit choice p >= 400 pays the geometric local entropy threshold. -/
lemma thermal_source_threshold {p : ℝ} (hp : 400≤p) : 0<p ∧ 768*localEntropy≤p^2 := by
  constructor
  · linarith only [hp]
  · nlinarith only [hp,localEntropy_le]

end Mettapedia.QuantumTheory.YangMills.WilsonWindingRegionalPayment
