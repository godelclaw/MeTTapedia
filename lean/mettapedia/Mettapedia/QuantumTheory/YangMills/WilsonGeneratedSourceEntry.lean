/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingSources
import Mettapedia.QuantumTheory.YangMills.WilsonAveragedSmallLarge
import Mettapedia.QuantumTheory.YangMills.WilsonRootNoiseBirth

/-!
# Full-Haar source entry and marked births after the first Wilson integration

The prior is the actual full first stochastic marginal of the Wilson law.
Every group field is integrated with probability Haar measure; no chart,
flat-background, exterior or Gaussian hypothesis is imposed. The source
rate is the existing WilsonKineticResponse.sourceRate, denoted sigma.

Put H=1028*partitionCost+32. A single use of the exact source-transport
estimate has enough slack to give, for every reference index j,

  E_first exp(2*sigma*beta*energy(j,T)) <= exp(H*card(T)).

The same estimate holds for the complete integer-path winding reference.
The input comparison is sigma*energyUpper <= wilsonRate/2, proved from
the already fixed classical calibration. The auxiliary factor two belongs
only to the exponential source; it changes neither the physical Wilson
coupling nor either normalized kernel. The explicit partition version
retains the actual generated density in both Haar integrals.

This slack prices physical plaquette defects while retaining another
reference source at rate sigma. It also prices rooted-noise defects in
the actual next joint law. Set

  r = min(sigma*wilsonReserve/25231360, 1/32),
  A = 264*H+256*r, P = 16*A/r, c = r/16 > 0.

For p^2>=P, both marked pattern integrals are at most

  exp(-c*p^2*card(bad)+H*card(source)).

The potential threshold is p^2/(8*beta). For p>=0 this is the onset of
the physical chord cutoff p/(2*sqrt(beta)); the same potential threshold
is used for the rooted noise. Bad and source sets may overlap. The first
and next kernel widths may differ and are each at least 4*beta. All
constants precede beta, volume, widths, reference index and selected sets.

Transport is used once for entry. These are bulk integrals under the
full first generated law and its next joint law, not uniform conditional
bounds at a fixed retained field or boundary. The reference index does
not count nonlinear integrations. No arbitrary-depth source induction,
regional reference-normalizer bound, four differentiated activity bound,
connected reconstruction or signed conditional curvature reserve follows.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset Set MeasureTheory
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedSourceEntry
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open WilsonKineticReference WilsonKineticResponse SU2WilsonBlockIntegration
open WilsonBlockElimination

/-- The first full-Haar generated prior, on the input side of the next step. -/
def density (n : ℕ) (β s : ℝ) : C(Field (doubleIndex n),ℝ) :=
  coarseDensity (doubleIndex n) s (wilsonDensity (doubleIndex n) β)

lemma density_pos (n : ℕ) (β s : ℝ) (U : Field (doubleIndex n)) : 0<density n β s U :=
  coarseDensity_pos _ _ _ (wilsonDensity_pos _ _) U

def entropy : ℝ :=1028*SU2WilsonAssembly.Periodic.partitionCost+32
lemma entropy_pos : 0<entropy := by unfold entropy;positivity [SU2WilsonAssembly.Periodic.partitionCost_pos]

def wilsonRate : ℝ := SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale/
  WilsonAveragedSmallLarge.energyWitnessCost

lemma doubled_rate_budget : sourceRate*energyUpper≤wilsonRate/2 := by
  apply sourceRate_mul_upper.trans
  apply le_trans (div_le_div_of_nonneg_right
    WilsonKineticWindingSources.localHistoryCoercivity_four_le_radius (by norm_num : (0:ℝ)≤16))
  norm_num [wilsonRate,SU2WilsonAveragedStability.localHistoryRadius,
    WilsonAveragedSmallLarge.energyWitnessCost,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]

lemma wilson_source (n : ℕ) {β s : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp ((wilsonRate/2)*(2*β)*(∑p∈T,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U))
      ∂fineLaw n (density n β s))≤Real.exp (entropy*(T.card:ℝ)) := by
  have h:=WilsonAveragedSmallLarge.wilson_coarse_energy_source_le (doubleIndex n) hβ hs T
  have he : (wilsonRate/2)*(2*β)=wilsonRate*β:=by ring
  simp only [he,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  exact h

lemma short_source (n j : ℕ) {β s : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp ((2*sourceRate)*β*energy j T U)
      ∂fineLaw n (density n β s))≤Real.exp (entropy*(T.card:ℝ)) := by
  let : IsProbabilityMeasure (fineLaw n (density n β s)):=
    isProbabilityMeasure_normalizedLaw volume (density n β s) (density_pos n β s)
  have h:=WilsonKineticSources.reference_source_of_wilson_sources (doubleIndex n) j
    (fineLaw n (density n β s)) (by positivity : 0≤2*β) entropy_pos.le doubled_rate_budget
      (wilson_source n hβ hs) T
  have he : sourceRate*(2*β)=(2*sourceRate)*β:=by ring
  simpa only [he] using h

lemma integer_source (n j : ℕ) {β s : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp ((2*sourceRate)*β*WilsonKineticWinding.integerEnergy j T U)
      ∂fineLaw n (density n β s))≤Real.exp (entropy*(T.card:ℝ)) := by
  let : IsProbabilityMeasure (fineLaw n (density n β s)):=
    isProbabilityMeasure_normalizedLaw volume (density n β s) (density_pos n β s)
  have h:=WilsonKineticWindingSources.reference_source_of_wilson_sources (doubleIndex n) j
    (fineLaw n (density n β s)) (by positivity : 0≤2*β) entropy_pos.le doubled_rate_budget
      (wilson_source n hβ hs) T
  have he : sourceRate*(2*β)=(2*sourceRate)*β:=by ring
  simpa only [he] using h


lemma short_partition (n j : ℕ) {β s : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    Real.log (∫U,density n β s U*Real.exp ((2*sourceRate)*β*energy j T U))-
      Real.log (∫U,density n β s U)≤entropy*(T.card:ℝ) := by
  let W:=density n β s
  let F : C(Field (doubleIndex n),ℝ):=⟨fun U=>Real.exp ((2*sourceRate)*β*energy j T U),by fun_prop⟩
  have hm:=short_source n j hβ hs T
  have he:=integral_normalizedLaw volume W (density_pos n β s) F
  change (∫U,Real.exp ((2*sourceRate)*β*energy j T U) ∂fineLaw n W)=_ at he
  rw [he] at hm
  have hD:=partition_pos volume W (density_pos n β s)
  have hN : 0<∫U,W U*F U:=partition_pos volume (W*F)
    (fun U=>mul_pos (density_pos n β s U) (Real.exp_pos _))
  have hl:=(Real.log_le_iff_le_exp (div_pos hN hD)).mpr hm
  rwa [Real.log_div hN.ne' hD.ne'] at hl


attribute [local irreducible] sourceRate

def noiseRate : ℝ := WilsonRootNoiseBirth.sourceRate (sourceRate*wilsonReserve)
lemma noiseRate_pos : 0<noiseRate := WilsonRootNoiseBirth.sourceRate_pos
  (mul_pos sourceRate_pos wilsonReserve_pos)

lemma marked_noise (n j : ℕ) {β s u δ : ℝ} (hβ : 0<β) (hs : 4*β≤s) (hu : 4*β≤u)
    (S : Finset (Link 4 (doubleIndex n))) (Q : Finset (Plaquette 4 (doubleIndex n))) :
    (∫x in {x | ∀e∈S,δ≤WilsonRootNoiseBirth.noiseEnergy x.1 x.2 e},
      Real.exp (sourceRate*β*energy j Q x.2) ∂jointLaw n u (density n β s))≤
      Real.exp ((264*entropy+256*noiseRate-noiseRate*β*δ)*(S.card:ℝ)+entropy*(Q.card:ℝ)) := by
  have h:=WilsonRootNoiseBirth.current_reference_marked_bad_pattern_le n j
    (mul_pos (by norm_num : (0:ℝ)<2) sourceRate_pos) entropy_pos.le hβ hu
    (by linarith : sourceRate≤(2*sourceRate)/2) (density n β s) (density_pos n β s)
    (short_source n j hβ hs) S Q (δ:=δ)
  have he : (2*sourceRate)*wilsonReserve/2=sourceRate*wilsonReserve:=by ring
  simpa only [he,noiseRate] using h

lemma marked_physical_bad (n j : ℕ) {β s δ : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (B Q : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U in {U | ∀p∈B,δ≤SU2WilsonAssembly.ScaleTwo.plaquetteAction p U},
      Real.exp (sourceRate*β*energy j Q U) ∂fineLaw n (density n β s))≤
      Real.exp ((entropy-sourceRate*β*wilsonReserve*δ)*(B.card:ℝ)+entropy*(Q.card:ℝ)) := by
  let μ:=fineLaw n (density n β s)
  let : IsProbabilityMeasure μ:=
    isProbabilityMeasure_normalizedLaw volume (density n β s) (density_pos n β s)
  let A : Set (Field (doubleIndex n)):=
    {U | ∀p∈B,δ≤SU2WilsonAssembly.ScaleTwo.plaquetteAction p U}
  let F:=fun U : Field (doubleIndex n)=>Real.exp (sourceRate*β*energy j Q U)
  let Y:=fun U : Field (doubleIndex n)=>Real.exp ((2*sourceRate)*β*energy j (B∪Q) U)
  let c:=Real.exp (-(sourceRate*β*wilsonReserve*δ*(B.card:ℝ)))
  have hA : MeasurableSet A:=by
    have he : A=⋂p∈B,{U : Field (doubleIndex n) | δ≤SU2WilsonAssembly.ScaleTwo.plaquetteAction p U}:=by
      ext U;simp only [A,Set.mem_ofPred_eq,Set.mem_iInter]
    rw [he]
    exact B.measurableSet_biInter (f:=fun p=>
      {U : Field (doubleIndex n) | δ≤SU2WilsonAssembly.ScaleTwo.plaquetteAction p U})
      (fun p _=>measurableSet_le measurable_const (by fun_prop))
  have hF : Integrable F μ:=CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hY : Integrable Y μ:=CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hpoint (U : Field (doubleIndex n)) (hU : U∈A) : F U≤c*Y U:=by
    have hb : δ*(B.card:ℝ)≤∑p∈B,SU2WilsonAssembly.ScaleTwo.plaquetteAction p U:=by
      simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum hU
    have he:=energy_lower j B U
    simp only [←SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] at he
    have hBU : energy j B U≤energy j (B∪Q) U:=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _=>energyTerm_nonneg j U p)
    have hQU : energy j Q U≤energy j (B∪Q) U:=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun p _ _=>energyTerm_nonneg j U p)
    have hbad:=mul_le_mul_of_nonneg_left hb wilsonReserve_pos.le
    dsimp only [F,Y,c]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (hbad.trans he) (mul_pos sourceRate_pos hβ).le,
      mul_le_mul_of_nonneg_left hBU (mul_pos sourceRate_pos hβ).le,
      mul_le_mul_of_nonneg_left hQU (mul_pos sourceRate_pos hβ).le]
  calc
    _≤∫U in A,c*Y U ∂μ:=setIntegral_mono_on hF.integrableOn (hY.const_mul c).integrableOn hA hpoint
    _=c*(∫U in A,Y U ∂μ):=integral_const_mul c _
    _≤c*(∫U,Y U ∂μ):=mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hY (ae_of_all _ (fun U=>(Real.exp_pos _).le))) (Real.exp_pos _).le
    _≤c*Real.exp (entropy*((B∪Q).card:ℝ)):=mul_le_mul_of_nonneg_left (short_source n j hβ hs _) (Real.exp_pos _).le
    _≤_:=by
      dsimp only [c]
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc : ((B∪Q).card:ℝ)≤(B.card:ℝ)+(Q.card:ℝ):=by exact_mod_cast card_union_le B Q
      nlinarith [mul_le_mul_of_nonneg_left hc entropy_pos.le]


lemma noiseRate_le : noiseRate≤sourceRate*wilsonReserve := by
  have h:=WilsonRootNoiseBirth.sourceRate_curvature_le (sourceRate*wilsonReserve)
  change noiseRate*25231360≤sourceRate*wilsonReserve at h
  linarith [noiseRate_pos]

def noiseEntropy : ℝ:=264*entropy+256*noiseRate
lemma noiseEntropy_pos : 0<noiseEntropy:=by unfold noiseEntropy;positivity [entropy_pos,noiseRate_pos]
lemma entropy_le_noiseEntropy : entropy≤noiseEntropy:=by
  unfold noiseEntropy
  linarith [entropy_pos,noiseRate_pos]

def birthThreshold : ℝ:=16*noiseEntropy/noiseRate
lemma birthThreshold_pos : 0<birthThreshold:=by unfold birthThreshold;positivity [noiseEntropy_pos,noiseRate_pos]
def birthRate : ℝ:=noiseRate/16
lemma birthRate_pos : 0<birthRate:=div_pos noiseRate_pos (by norm_num)

lemma thermal_noise (n j : ℕ) {β s u p : ℝ} (hβ : 0<β) (hs : 4*β≤s) (hu : 4*β≤u)
    (hp : birthThreshold≤p^2)
    (S : Finset (Link 4 (doubleIndex n))) (Q : Finset (Plaquette 4 (doubleIndex n))) :
    (∫x in {x | ∀e∈S,p^2/(8*β)≤WilsonRootNoiseBirth.noiseEnergy x.1 x.2 e},
      Real.exp (sourceRate*β*energy j Q x.2) ∂jointLaw n u (density n β s))≤
      Real.exp (-birthRate*p^2*(S.card:ℝ)+entropy*(Q.card:ℝ)) := by
  apply (marked_noise n j hβ hs hu S Q (δ:=p^2/(8*β))).trans
  apply Real.exp_le_exp.mpr
  have hb : 16*noiseEntropy≤p^2*noiseRate:=(div_le_iff₀ noiseRate_pos).mp hp
  have he : noiseRate*β*(p^2/(8*β))=noiseRate*p^2/8:=by field_simp
  rw [he]
  unfold birthRate noiseEntropy at *
  nlinarith [mul_nonneg (show 0≤noiseRate*p^2/16-(264*entropy+256*noiseRate) by linarith) (Nat.cast_nonneg S.card)]

lemma thermal_physical_bad (n j : ℕ) {β s p : ℝ} (hβ : 0<β) (hs : 4*β≤s)
    (hp : birthThreshold≤p^2)
    (B Q : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U in {U | ∀q∈B,p^2/(8*β)≤SU2WilsonAssembly.ScaleTwo.plaquetteAction q U},
      Real.exp (sourceRate*β*energy j Q U) ∂fineLaw n (density n β s))≤
      Real.exp (-birthRate*p^2*(B.card:ℝ)+entropy*(Q.card:ℝ)) := by
  apply (marked_physical_bad n j hβ hs B Q (δ:=p^2/(8*β))).trans
  apply Real.exp_le_exp.mpr
  have hb : 16*noiseEntropy≤p^2*noiseRate:=(div_le_iff₀ noiseRate_pos).mp hp
  have he : sourceRate*β*wilsonReserve*(p^2/(8*β))=sourceRate*wilsonReserve*p^2/8:=by field_simp
  rw [he]
  have hrate:=mul_le_mul_of_nonneg_right noiseRate_le (sq_nonneg p)
  have hE:=entropy_le_noiseEntropy
  unfold birthRate
  nlinarith [mul_nonneg (show 0≤sourceRate*wilsonReserve*p^2/8-entropy-noiseRate*p^2/16 by linarith)
    (Nat.cast_nonneg B.card)]

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedSourceEntry
