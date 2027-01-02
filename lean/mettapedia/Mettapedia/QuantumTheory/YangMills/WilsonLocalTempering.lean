import Mettapedia.QuantumTheory.YangMills.WilsonRegionalSourceErasure
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussianNoise

/-!
# Local cost tempering compatible with the generated kinetic reference

An exact first-step Gaussian calibration rules out spending half the
primitive Wilson cost in the remaining comparison integral. On a charged
flat Cartan mode, the fine phase is `I`, the generated phase is `-1`, and
the actual sixteen-alias propagator is `17/64`. The transverse mode
`(1,-1,0,0)` has generated energy `128/17`, bare energy `32`, and negative
half-cost difference `-144/17`. The next full averaged linear block kills
that same nonzero-curvature mode. This concerns a Gaussian comparison
method, not failure of the frozen nonlinear integration target or of the
valid half-cost inequality itself. No finite-temperature Haar asymptotic
or divergence claim is made.

Use instead `spend = wilsonReserve/64`, at the unchanged source rate. The
local Haar comparison retains `1-2*spend` of the declared local cost and
the bad-cell price `exp(-spend*beta*theta^2*card(B)/8)`, with arbitrary
retained fields, exteriors and generated prefixes. Remote vacuum, exact
kernel normalizers, the raw source baseline and the same uncut reference
denominator remain explicit through the existing source-erasure calculus.

The complete path load plus the local tempering debit is at most `1/16`
of the completed reference cost, on the whole group, uniformly in volume,
source/reference indices and fields. This supplies a pointwise reference
tilt reserve; it does not bound the normalized generated-law comparison,
replace a local partition estimate by whole-volume tempering, or infer
nonflat Hessian bounds by differentiating a value inequality. Generated
interaction control, minimum/reference matching, connected cutoff/interface
responses and the signed reserve remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Finset MeasureTheory
open scoped Classical Matrix ComplexOrder Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonLocalTempering
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias SU2WilsonAveragedGaugeCoordinates
open SU2WilsonAveragedGaugePropagator SU2WilsonAveragedHarmonicReference
open SU2WilsonAveragedGaussianNoise SU2WilsonAveragedPropagatorChain

lemma binary_I (b : Fin 2) : binaryWeight Complex.I b=2 := by
  fin_cases b <;> norm_num [binaryWeight,binaryPhase,Complex.star_def]

lemma aliasPhase_I (n : ℕ) : aliasPhase n 0 (fun _=>Complex.I)=fun _=>Complex.I := by
  funext μ
  simp only [aliasPhase,aliasBasePhase_zero,mul_one]

lemma rawSymbol_I_sq (n : ℕ) (ε : Cell.Corner) (μ : Fin 4) :
    rawSymbol (fun _=>Complex.I) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)) μ*
      star (rawSymbol (fun _=>Complex.I) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)) μ)=1/8 := by
  rw [rawSymbol_alias_binary,aliasPhase_I,binaryRaw_sq]
  · simp only [binary_I,prod_const,card_univ,Fintype.card_fin]
    norm_num
  · intro ν
    norm_num [Complex.star_def]

lemma gradient_alias_I (n : ℕ) (ε : Cell.Corner) (μ : Fin 4) :
    modeGradient (fun _=>Complex.I) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)) μ=
      binaryPhase Complex.I (ε μ)-1 := by
  rw [modeGradient,aliasMomentum_step]
  simp only [Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,zero_div,mul_zero,Circle.exp_zero,Circle.coe_one,one_mul]
  rfl

lemma alias_I_laplacian (n : ℕ) (ε : Cell.Corner) :
    modeLaplacian (fun _=>Complex.I) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε))=8 := by
  have hb (b : Fin 2) : star (binaryPhase Complex.I b-1)*(binaryPhase Complex.I b-1)=(2:ℂ) := by
    fin_cases b <;> norm_num [binaryPhase,Complex.star_def] <;> ring_nf <;> norm_num
  simp only [modeLaplacian,gradient_alias_I,hb,sum_const,card_univ,Fintype.card_fin]
  norm_num

lemma raw_variance_I (n : ℕ) (μ : Fin 4) :
    rawAliasVariance n 0 (fun _=>Complex.I) (fun _=>(1/8:ℂ)) μ=1/64 := by
  have he (ε : Cell.Corner) :
      rawSymbol (fun _=>Complex.I) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)) μ*(1/8:ℂ)*
        star (rawSymbol (fun _=>Complex.I) (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)) μ)=1/64 := by
    have h:=rawSymbol_I_sq n ε μ
    linear_combination (1/8:ℂ)*h
  simp only [rawAliasVariance,he,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin]
  norm_num

lemma coarseGradient_I (n : ℕ) : coarseGradient (momentumChar n 0) (fun _=>Complex.I)=fun _=>(-2:ℂ) := by
  funext μ
  norm_num [coarseGradient,momentumChar_zero]

lemma actual_corner (n : ℕ) :
    generatedSymbol (n:=n) 4 (fun _=>Complex.I) (maxwellSymbol (fun _=>Complex.I)) (momentumChar n 0)=
      modePrecision (fun _=>(-2:ℂ)) (fun _=>(64/17:ℂ)) := by
  let K:=fun χ : AddChar (Site 4 (doubleIndex n)) ℂ=>modePrecision
    (modeGradient (fun _=>Complex.I) χ) (fun _=>(8:ℂ))
  have he : aliasMatrix (momentumChar n 0) K=
      aliasMatrix (momentumChar n 0) (maxwellSymbol (fun _=>Complex.I)) := by
    ext e f
    rw [aliasMatrix_momentum,aliasMatrix_momentum]
    apply congrArg (fun x : ℂ=>(1/16:ℂ)*x)
    apply sum_congr rfl
    intro ε _
    have hg : modeGradient (fun _=>Complex.I)
        (momentumChar (doubleIndex n) (aliasMomentum n 0 ε))≠0 := by
      intro hz
      have hh:=alias_I_laplacian n ε
      simp only [modeLaplacian,hz,Pi.zero_apply,star_zero,mul_zero,sum_const_zero] at hh
      norm_num at hh
    have hk:=modePrecision_maxwell (fun _=>Complex.I)
      (momentumChar (doubleIndex n) (aliasMomentum n 0 ε)) hg
    rw [alias_I_laplacian] at hk
    simp only [K,hk]
  have hsame : generatedSymbol (n:=n) 4 (fun _=>Complex.I) K (momentumChar n 0)=
      generatedSymbol (n:=n) 4 (fun _=>Complex.I) (maxwellSymbol (fun _=>Complex.I)) (momentumChar n 0) := by
    unfold generatedSymbol cellConditional
    rw [he]
  have hd : coarseGradient (momentumChar n 0) (fun _=>Complex.I)≠0 := by
    rw [coarseGradient_I]
    intro hz
    have hh:=congrFun hz 0
    norm_num at hh
  have h:=actual_generated_precision n 0 (fun _=>Complex.I) (by intro μ;exact Complex.norm_I)
    (fun _ _=>(8:ℂ)) (by intro χ μ;norm_num [Complex.le_def]) hd (α:=4) (by norm_num)
  dsimp only at h
  have hv (μ : Fin 4) : (4:ℂ)⁻¹+rawAliasVariance n 0 (fun _=>Complex.I) (fun _=>(8:ℂ)⁻¹) μ=17/64 := by
    rw [show (8:ℂ)⁻¹=1/8 by norm_num]
    rw [raw_variance_I]
    norm_num
  rw [←hsame]
  rw [coarseGradient_I] at h
  apply h.trans
  refine congrArg (modePrecision (fun _ => (-2:ℂ))) ?_
  funext μ
  rw [show ((4:ℝ):ℂ)=(4:ℂ) by norm_num,hv]
  norm_num



def transverse : Fin 4→ℂ:=![1,-1,0,0]

lemma generated_corner_energy (n : ℕ) :
    (star transverse ⬝ᵥ (generatedSymbol (n:=n) 4 (fun _=>Complex.I)
      (maxwellSymbol (fun _=>Complex.I)) (momentumChar n 0)*ᵥtransverse)).re=128/17 := by
  rw [actual_corner]
  norm_num [modePrecision,transverse,dotProduct,Matrix.mulVec,Fin.sum_univ_four,
    Matrix.diagonal_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def]

lemma bare_corner_energy (n : ℕ) :
    (star transverse ⬝ᵥ (maxwellSymbol (fun _=>(-1:ℂ)) (momentumChar n 0)*ᵥtransverse)).re=32 := by
  rw [maxwellSymbol_hodge]
  norm_num [modeLaplacian,modeGradient,momentumChar_zero,transverse,dotProduct,Matrix.mulVec,
    Fin.sum_univ_four,Matrix.diagonal_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def]

/-- A physical curvature mode. The next full sixteen-path linear block kills it. -/
lemma next_block_zero (n : ℕ) :
    MaxwellAveragedBackground.block (fun _=>(-1:ℂ))
      (fun e : Link 4 (doubleIndex n)=>transverse e.2)=0 := by
  ext l
  simp [MaxwellAveragedBackground.block]

lemma current_curvature_nonzero (n : ℕ) (x : Site 4 n) :
    MaxwellAveragedBackground.curlAt (fun _=>(-1:ℂ))
      (fun e : Link 4 n=>transverse e.2) x 0 1=4 := by
  norm_num [MaxwellAveragedBackground.curlAt,transverse]

/-- The half-primitive-cost Gaussian comparator is negative in an eliminated physical mode. -/
lemma half_primitive_negative (n : ℕ) :
    (star transverse ⬝ᵥ ((generatedSymbol (n:=n) 4 (fun _=>Complex.I)
      (maxwellSymbol (fun _=>Complex.I)) (momentumChar n 0)-
        (1/2:ℂ) • maxwellSymbol (fun _=>(-1:ℂ)) (momentumChar n 0))*ᵥtransverse)).re= -144/17 := by
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,Complex.sub_re]
  norm_num only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
  rw [generated_corner_energy,bare_corner_energy]
  norm_num

/-- The same nonzero-curvature mode is eliminated by the next block on every admissible even side. -/
theorem half_spending_witness (n : ℕ) :
    MaxwellAveragedBackground.block (fun _=>(-1:ℂ))
      (fun e : Link 4 (doubleIndex n)=>transverse e.2)=0 ∧
    MaxwellAveragedBackground.curlAt (fun _=>(-1:ℂ))
      (fun e : Link 4 (doubleIndex n)=>transverse e.2) 0 0 1=4 ∧
    (star transverse ⬝ᵥ ((generatedSymbol (n:=doubleIndex n) 4 (fun _=>Complex.I)
      (maxwellSymbol (fun _=>Complex.I)) (momentumChar (doubleIndex n) 0)-
        (1/2:ℂ) • maxwellSymbol (fun _=>(-1:ℂ)) (momentumChar (doubleIndex n) 0))*ᵥtransverse)).re<0 := by
  refine ⟨next_block_zero n,current_curvature_nonzero (doubleIndex n) 0,?_⟩
  rw [half_primitive_negative]
  norm_num

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRegional
open WilsonKineticReference WilsonKineticWinding WilsonWindingEnergyAllocation
open WilsonRegionalSourceErasure WilsonRegionalNormalization

def spend : ℝ:=wilsonReserve/64
lemma spend_pos : 0<spend:=div_pos wilsonReserve_pos (by norm_num)
lemma source_fraction_le_spend : (1/1000000000:ℝ)≤spend := by norm_num [spend,wilsonReserve]
lemma spend_lt_one_half : spend<1/2 := by norm_num [spend,wilsonReserve]

/-- Spend a reserve-sized local fraction, without tempering the remote vacuum. -/
lemma local_bad_exponent {n : ℕ} {β α θ : ℝ} (hβ : 0≤β) (hα : 4≤α) (hθ : 0<θ)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (u : S→SU2)
    (hbad : WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u≠0) :
    sourceExponent β j T V S ξ u-WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)≤
      sourceLoad β j T V S ξ u-spend*β*θ^2*(B.card:ℝ)/8-
        (1-2*spend)*WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u) := by
  have h:=local_source_exponent hβ hα j T V S B ξ u
  have hc:=WilsonRegionalLocalCost.localCost_nonneg hβ (show 0≤α by linarith only [hα])
    V S B (Function.updateFinset ξ S u)
  have he:=mul_le_mul_of_nonneg_right source_fraction_le_spend hc
  have ha:=WilsonRegionalLocalCost.localCost_action hβ (show 0≤α by linarith only [hα])
    V S B (Function.updateFinset ξ S u)
  have hb:=mul_le_mul_of_nonneg_left (WilsonRegionalLocalCost.badMask_localAction hθ S B
    (rootedSection n V (Function.updateFinset ξ S u)) hbad) hβ
  have hs:=mul_le_mul_of_nonneg_left (hb.trans ha) spend_pos.le
  nlinarith only [h,he,hs]

/-- The local tempering fraction is dominated by the complete matched reference, on the whole group.
This is a pointwise budget, not a selected-cardinality normalized entropy bound. -/
lemma local_tilt_reference_budget {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (j k : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (u : S→SU2) :
    sourceLoad β j T V S ξ u+
        2*spend*WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)≤
      cost β (α*β) (completedReference k) V (Function.updateFinset ξ S u)/16 := by
  let U:=rootedSection n V (Function.updateFinset ξ S u)
  have hs : 0≤α*β:=mul_nonneg (by linarith only [hα]) hβ
  have he:=reserve_primitive_le_cost n hβ hs (completedReference k)
    (fun X=>(completedReference_bounds k X).1) V (Function.updateFinset ξ S u)
  have hl:=WilsonRegionalLocalCost.localCost_le_full hβ (show 0≤α by linarith only [hα])
    V S B (Function.updateFinset ξ S u)
  rw [SU2WilsonAveragedRegional.fixedCost_eq_factors] at hl
  change WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)≤
    primitiveCost n β (α*β) V (Function.updateFinset ξ S u) at hl
  have hdis : ((univ : Finset Unit) : Set Unit).PairwiseDisjoint (fun _=>S.image (rootLink n)) := by
    intro i _ k _ hne
    exact (hne (Subsingleton.elim _ _)).elim
  have hh:=regional_load_nanobudget (univ : Finset Unit) (fun _=>S.image (rootLink n)) hdis
    j (fun _=>T) U
  simp only [sum_const,card_univ,Fintype.card_unique,one_smul] at hh
  have hsource:=mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ)≤3) hβ)
  have ha:=primitiveCost_action_lower n (β:=β) hs V (Function.updateFinset ξ S u)
  have hm:=mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num : (0:ℝ)≤2) spend_pos.le)
  have hc:=primitiveCost_nonneg n hβ hs V (Function.updateFinset ξ S u)
  have hr : (3/1000000000:ℝ)+2*spend≤wilsonReserve/16 := by norm_num [spend,wilsonReserve]
  have hp:=mul_le_mul_of_nonneg_right hr hc
  change 3*WilsonKineticResponse.sourceRate*β*regionalEnergy j T (S.image (rootLink n)) U+_≤_
  nlinarith only [he,hsource,ha,hm,hp]



lemma reference_tilt_reserve {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (j k : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (u : S→SU2) :
    (15/16:ℝ)*cost β (α*β) (completedReference k) V (Function.updateFinset ξ S u)≤
      cost β (α*β) (completedReference k) V (Function.updateFinset ξ S u)-
        sourceLoad β j T V S ξ u-
        2*spend*WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u) := by
  have h:=local_tilt_reference_budget hβ hα j k T V S B ξ u
  linarith only [h]

private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ℝ} (hf : Continuous f) :
    Integrable f μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

lemma local_bad_weight {n : ℕ} {β α θ : ℝ} (hβ : 0≤β) (hα : 4≤α) (hθ : 0<θ)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (u : S→SU2) :
    Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
      WilsonRegionalLocalCost.localWeight β α V S B ξ u≤
    Real.exp (-spend*β*θ^2*(B.card:ℝ)/8)*Real.exp (sourceLoad β j T V S ξ u-
      (1-2*spend)*WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)) := by
  by_cases hz : WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u=0
  · rw [hz,mul_zero,zero_mul]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  · have hb:=(WilsonRegionalBoundaryPayment.badMask_bounds θ B (patchedField V S ξ u)).2
    have hc:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
      (Real.exp_pos (sourceExponent β j T V S ξ u)).le)
      (show 0≤WilsonRegionalLocalCost.localWeight β α V S B ξ u from (Real.exp_pos _).le)
    simp only [mul_one] at hc
    apply hc.trans
    change Real.exp _*Real.exp (-WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u))≤_
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh:=local_bad_exponent hβ hα hθ j T V S B ξ u hz
    nlinarith only [hh]

/-- Local tempering matched to the kinetic reserve. The comparison integral is retained exactly. -/
theorem haar_local_comparison {n : ℕ} {β α θ : ℝ}
    (hβ : 0≤β) (hα : 4≤α) (hθ : 0<θ)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n)
    (E : C(Field (doubleIndex n),ℝ)) (R : C(S→SU2,ℝ)) (hR : ∀u,0≤R u) :
    (∫u,Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
        R u*WilsonRegionalBoundaryPayment.boundaryWeight β (α*β)
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u)/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β) E V S ξ≤
    (Real.exp (-spend*β*θ^2*(B.card:ℝ)/8)*Real.exp (-WilsonRegionalLocalCost.remoteCost β α V S B ξ))*
      (∫u,R u*Real.exp (sourceLoad β j T V S ξ u-
        (1-2*spend)*WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)))/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β) E V S ξ := by
  have hu:=WilsonPinnedIntegral.continuous_updateFinset ξ S
  have hc:=WilsonRegionalLocalCost.continuous_localCost β α V S B
  apply div_le_div_of_nonneg_right _
    (WilsonRegionalBoundaryPayment.boundaryPartition_pos β (α*β) E V S ξ).le
  rw [←integral_const_mul]
  apply integral_mono (ci volume (by fun_prop)) (ci volume (by fun_prop))
  intro u
  dsimp only []
  rw [WilsonRegionalLocalCost.actualWeight_split β α V S B ξ]
  have h:=mul_le_mul_of_nonneg_right (local_bad_weight hβ hα hθ j T V S B ξ u)
    (mul_nonneg (hR u) (Real.exp_pos (-WilsonRegionalLocalCost.remoteCost β α V S B ξ)).le)
  convert h using 1 <;> ring

/-- Exact actual generated prior and next kernel; no norm bound on the correction is assumed or inferred. -/
theorem haar_generated_comparison {n : ℕ} {β α θ : ℝ}
    (hβ : 0≤β) (hα : 4≤α) (hθ : 0<θ)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n)
    (E : C(Field (doubleIndex n),ℝ)) (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U) :
    (∫u,Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
        WilsonRegionalMinimum.currentWeight n (α*β) A V (Function.updateFinset ξ S u))/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β) E V S ξ≤
    (Real.exp (-spend*β*θ^2*(B.card:ℝ)/8)*Real.exp (-WilsonRegionalLocalCost.remoteCost β α V S B ξ))*
      (∫u,generatedRemainder n β (α*β) A V (Function.updateFinset ξ S u)*
        Real.exp (sourceLoad β j T V S ξ u-
          (1-2*spend)*WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)))/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β) E V S ξ := by
  let R : C(S→SU2,ℝ):=(generatedRemainder n β (α*β) A V).comp
    ⟨Function.updateFinset ξ S,WilsonPinnedIntegral.continuous_updateFinset ξ S⟩
  have hh:=haar_local_comparison hβ hα hθ j T V S B ξ E R
    (fun u=>(generatedRemainder_pos n β (α*β) A hA V _).le)
  have he (u : S→SU2) :
      Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
          R u*WilsonRegionalBoundaryPayment.boundaryWeight β (α*β)
            (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u=
        Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
          WilsonRegionalMinimum.currentWeight n (α*β) A V (Function.updateFinset ξ S u) := by
    rw [mul_assoc]
    exact congrArg (fun x=>Real.exp (sourceExponent β j T V S ξ u)*
      WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*x)
      (generatedRemainder_weight n β (α*β) A V S ξ u)
  simp_rw [he] at hh
  simpa only [R,ContinuousMap.comp_apply,ContinuousMap.coe_mk] using hh

end Mettapedia.QuantumTheory.YangMills.WilsonLocalTempering
