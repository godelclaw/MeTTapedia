/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticBounds
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingProducts
/-!
# Exact coarse lifts with curvature-sized sources

Place the coarse tangent on odd direction links of the rooted reference
lift and zero on even links. Its actual averaged block derivative is the
identity. Its fine covariant curl is the coarse curl on odd-odd corners
and zero elsewhere, so fine curl energy is exactly four times coarse
curl energy. These identities hold at every retained background.

Translating the eliminated row range rewrites the one-step Schur cost
with a pure curvature source, of squared norm four times coarse curl
energy. For the complete current Gaussian model, the same translation
removes the soft mismatch exactly and retains the full generated prior.
With `C = wilsonReserve + 2*coefficientBudget^2`, at every flat retained
background and prior penalty four that source has squared norm at most
`4*C*fieldEnergy`, uniformly in volume and prior depth. It vanishes on
zero-curl tangents. These are quadratic reference results; the nonlinear
Hessian's action contacts and current-law variance are separate terms.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceTangentLift
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock WilsonFlatKineticComparison SU2WilsonAveragedPaths
open MaxwellAveragedBlock WilsonMaxwellBlock SU2WilsonBlockIntegration

def referenceJet {n : ℕ} (A : Link 4 n→ℍ[ℝ]) : Link 4 (doubleIndex n)→ℍ[ℝ] :=
  fun e=>if parity e.1 e.2=1 then A (lowerSite e.1,e.2) else 0

lemma fieldCurl_referenceJet {n : ℕ} (U : Field n) (A : Link 4 n→ℍ[ℝ])
    (p : Plaquette 4 (doubleIndex n)) :
    fieldCurl (referenceLift U) (referenceJet A) p=
      if parity p.1 p.2.1.1=1 ∧ parity p.1 p.2.1.2=1 then
        fieldCurl U A (lowerSite p.1,p.2) else 0 := by
  have hμν : p.2.1.1≠p.2.1.2 := ne_of_lt p.2.2
  have hνμ := hμν.symm
  simp only [fieldCurl,linkAt,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,
    Matrix.cons_val_succ,referenceLift,referenceJet,parity_add_step_of_ne p.1 _ _ hνμ,
    parity_add_step_of_ne p.1 _ _ hμν,lowerSite_add_step]
  split_ifs <;> simp_all [adjointAction,quaternion_one]

lemma sum_corner_pair (μ ν : Fin 4) (h : μ≠ν) (a : ℝ) :
    (∑b : WilsonMaxwellBlock.Cell.Corner,if b μ=1 ∧ b ν=1 then a else 0)=4*a := by
  have hc : (univ.filter (fun b : WilsonMaxwellBlock.Cell.Corner=>b μ=1 ∧ b ν=1)).card=4 := by
    fin_cases μ <;> fin_cases ν
    all_goals first | exact False.elim (h rfl) | decide
  rw [←sum_filter]
  simp only [sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat]

lemma fieldEnergy_referenceJet {n : ℕ} (U : Field n) (A : Link 4 n→ℍ[ℝ]) :
    fieldEnergy (referenceLift U) (referenceJet A)=4*fieldEnergy U A := by
  rw [fieldEnergy,Fintype.sum_prod_type,←Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type,siteEquiv,Equiv.coe_fn_mk,
    fieldCurl_referenceJet,embed_corner_lowerSite,embed_corner_parity,apply_ite,norm_zero,ite_pow,zero_pow (by decide : 2≠0)]
  rw [fieldEnergy,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (fun pl _=>sum_corner_pair pl.1.1 pl.1.2 (ne_of_lt pl.2) _)


lemma connector_reference {n : ℕ} (U : Field n) (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    connector (referenceLift U) x ε=1 := by
  rw [SU2WilsonAveragedLinearization.connector_eq_coordinateGauge,
    coordinateGauge_eq_one _ (referenceLift_tree U)]
  rfl

lemma canonicalBlock_referenceJet {n : ℕ} (U : Field n) (A : Link 4 n→ℍ[ℝ]) :
    canonicalBlock (referenceLift U) (referenceJet A)=A := by
  funext l
  have hterm (ε : MaxwellAveragedBlock.Cell 4) :
      adjointAction (connector (referenceLift U) l.1 ε)
        (referenceJet A (cellPoint l.1 ε,l.2)+
          adjointAction (referenceLift U (cellPoint l.1 ε,l.2))
            (referenceJet A (cellPoint l.1 ε+step l.2,l.2)))=A l := by
    rw [connector_reference,adjointAction_one]
    simp only [referenceJet,referenceLift,SU2WilsonAveragedFourier.parity_add_step,
      SU2WilsonAveragedFourier.flip,Function.update_self,lowerSite_add_step,
      SU2WilsonAveragedFourier.lowerSite_cellPoint,SU2WilsonAveragedFourier.parity_cellPoint]
    generalize he : ε l.2=e
    fin_cases e <;> simp [adjointAction,quaternion_one]
  simp only [canonicalBlock,hterm,sum_const,card_univ]
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num [Fintype.card_pi,Fintype.card_fin]


open SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames WilsonFlatKineticElimination
open WilsonConditionalCoercivity WilsonFlatKineticBounds

lemma rootedExtension_restrict {E : Type*} [Zero E] (n : ℕ)
    (A : Link 4 (doubleIndex n)→E) (hA : ∀e,IsTree e→A e=0) :
    rootedExtension n (fun i=>A (freeEdge n i))=A := by
  funext e
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|i
  all_goals simp only [rootedExtension,Equiv.symm_apply_apply]
  · exact (hA _ (by simpa only [blockIndexEquiv_first] using isTree_first l)).symm
  · simp only [freeEdge,blockIndexEquiv_second]
  · split_ifs with hi
    · exact (hA _ (by simpa only [blockIndexEquiv_unused] using hi)).symm
    · simp only [freeEdge,blockIndexEquiv_unused]

lemma referenceJet_tree {n : ℕ} (A : Link 4 n→ℍ[ℝ])
    (e : Link 4 (doubleIndex n)) (he : IsTree e) : referenceJet A e=0 := by
  simp only [referenceJet,he.1,show (0:Fin 2)≠1 by decide,ite_false]

def referenceRoot (n : ℕ) (A : Link 4 n→Vector) : Tangent n :=
  fun i=>if parity (freeEdge n i).1 (freeEdge n i).2=1 then
    A (lowerSite (freeEdge n i).1,(freeEdge n i).2) else 0

lemma rootJet_referenceRoot (n : ℕ) (A : Link 4 n→Vector) :
    rootJet n (referenceRoot n A)=referenceJet (fun e=>imaginary (A e)) := by
  have he : (fun i=>imaginary (referenceRoot n A i))=
      (fun i=>referenceJet (fun e=>imaginary (A e)) (freeEdge n i)) := by
    funext i
    by_cases h : parity (freeEdge n i).1 (freeEdge n i).2=1 <;> simp [referenceRoot,referenceJet,h]
  rw [rootJet,he]
  exact rootedExtension_restrict n _ (referenceJet_tree _)

lemma rootBlock_referenceRoot (n : ℕ) (U : Field n) (A : Link 4 n→Vector) :
    rootBlockL n U (referenceRoot n A)=(fun e=>imaginary (A e)) := by
  rw [rootBlockL_eq_canonicalBlock,rootJet_referenceRoot,canonicalBlock_referenceJet]

open Mettapedia.Analysis.HilbertQuadraticElimination

lemma residual_add_range {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗ[ℝ] F) (b : F) (a : E) : residual L (L a+b)=residual L b := by
  have hp : L.range.starProjection (L a)=L a :=
    (Submodule.starProjection_eq_self_iff.mpr ⟨a,rfl⟩)
  simp only [Mettapedia.Analysis.HilbertQuadraticElimination.residual,map_add,hp]
  abel

lemma eliminated_add_range {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗ[ℝ] F) (b : F) (a : E) : eliminated L (L a+b)=eliminated L b := by
  rw [eliminated,residual_add_range,eliminated]

/-- The retained source expressed solely through the lifted coarse curvature. -/
def curvatureRows (n : ℕ) (U : Field n) (A : Link 4 n→Vector) : Rows n 0 :=
  WithLp.toLp 2 (Sum.elim
    (fun p=>fieldCurl (referenceLift U) (referenceJet (fun l=>imaginary (A l))) p)
    (fun _=>0))

lemma rowL_referenceRoot (n : ℕ) (α : ℝ) (U : Field n) (A : Link 4 n→Vector) :
    rowL n 0 α U (A,referenceRoot n A)=curvatureRows n U A := by
  apply (WithLp.equiv 2 _).injective
  funext r
  rcases r with p|l
  · change fieldCurl (referenceLift U) (rootJet n (referenceRoot n A)) p=_
    rw [rootJet_referenceRoot]
    rfl
  · change Real.sqrt α • (imaginary (A l)-rootBlockL n U (referenceRoot n A) l)=0
    rw [rootBlock_referenceRoot]
    simp

lemma curvatureRows_norm_sq (n : ℕ) (U : Field n) (A : Link 4 n→Vector) :
    ‖curvatureRows n U A‖^2=4*fieldEnergy U (fun l=>imaginary (A l)) := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  simp only [curvatureRows,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,norm_zero,
    zero_pow (by decide : 2≠0),sum_const_zero,add_zero]
  exact fieldEnergy_referenceJet U _

/-- Exact one-step elimination has a curvature source at every retained background. -/
lemma generatedQuadratic_curvature (n : ℕ) (α : ℝ) (U : Field n) (A : Link 4 n→Vector) :
    generatedQuadratic n 0 α U A=eliminated (noiseRows n 0 α U) (curvatureRows n U A)/2 := by
  rw [←rowL_referenceRoot n α U A,rowL_split,eliminated_add_range]
  rfl

lemma generatedQuadratic_le_curvature (n : ℕ) (α : ℝ) (U : Field n) (A : Link 4 n→Vector) :
    generatedQuadratic n 0 α U A≤2*fieldEnergy U (fun l=>imaginary (A l)) := by
  have h := eliminated_le (noiseRows n 0 α U) (curvatureRows n U A) 0
  simp only [map_zero,zero_add,curvatureRows_norm_sq] at h
  rw [generatedQuadratic_curvature]
  linarith

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceTangentLift
namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceTangentLift
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock WilsonFlatKineticComparison SU2WilsonAveragedPaths
open MaxwellAveragedBlock WilsonMaxwellBlock SU2WilsonBlockIntegration
open SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames WilsonFlatKineticElimination
open WilsonConditionalCoercivity WilsonFlatKineticBounds WilsonFlatGaussianSources
open WilsonKineticWindingOperators WilsonKineticWinding WilsonKineticReference
open WilsonCovariantCommutator WilsonCovariantFourierProduct
open Mettapedia.Analysis.HilbertQuadraticElimination

lemma wilson_integerFilter_energy_upper {n : ℕ} (U : Field n) (j : ℕ) (μ ν : Fin 4)
    (b : Bool) (f : WilsonCovariantEnergy.Field n) :
    WilsonCovariantEnergy.energy (integerFilter U (realCoefficient j μ ν b) f)≤
      coefficientBudget^2*WilsonCovariantEnergy.energy f := by
  have hη : (0:ℝ)≤factorDecayRate/16 := by positivity [factorDecayRate_pos]
  have h0 := summable_wilson_moment j μ ν b 0 hη 0
  have ha := summable_realCoefficient_abs j μ ν b
  have hb := wilson_coefficientMoment_le j μ ν b 0 hη 0
  simp only [Nat.factorial_zero,Nat.cast_one,pow_zero,div_one,one_mul] at hb
  have hh := integerFilter_weighted U (realCoefficient j μ ν b) ha 0 le_rfl h0 0 f
  simp only [weightedNorm_zero] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_right hb (countingNorm_nonneg f))
  have hs := pow_le_pow_left₀ (countingNorm_nonneg _) hu 2
  simpa only [mul_pow,countingNorm_sq] using hs

def curvatureUpper : ℝ := wilsonReserve+2*coefficientBudget^2

lemma integerQuadratic_upper_curvature {n : ℕ} (U : Field n) (j : ℕ)
    (A : Link 4 n→Vector) :
    integerQuadratic j U A≤curvatureUpper*fieldEnergy U (fun l=>imaginary (A l)) := by
  rw [integerQuadratic_filter_energy]
  have he : fieldEnergy U (fun l=>imaginary (A l))=
      ∑p : Plane 4,WilsonCovariantEnergy.energy (fun x=>fieldCurl U (fun l=>imaginary (A l)) (x,p)) := by
    unfold fieldEnergy WilsonCovariantEnergy.energy
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  rw [he,mul_sum]
  apply sum_le_sum
  intro p _
  have h0 := wilson_integerFilter_energy_upper U j p.1.1 p.1.2 false
    (fun x=>fieldCurl U (fun l=>imaginary (A l)) (x,p))
  have h1 := wilson_integerFilter_energy_upper U j p.1.1 p.1.2 true
    (fun x=>fieldCurl U (fun l=>imaginary (A l)) (x,p))
  dsimp only
  dsimp only [curvatureUpper]
  linarith

lemma generatedQuadratic_upper_curvature {n : ℕ} (U : Field n)
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction n U=0) (j : ℕ) (A : Link 4 n→Vector) :
    2*generatedQuadratic n j 4 U A≤curvatureUpper*fieldEnergy U (fun l=>imaginary (A l)) := by
  rw [←integerQuadratic_eq_generated j U hU]
  exact integerQuadratic_upper_curvature U j A

/-- The complete current prior evaluated on the exact block lift, with zero soft mismatch. -/
def currentCurvatureRows (n j : ℕ) (α : ℝ) (U : Field n) (A : Link 4 n→Vector) :
    CurrentRows n j := WithLp.toLp 2 (priorRows n j α U (referenceRoot n A),0)

lemma currentRows_referenceRoot (n j : ℕ) (α δ : ℝ) (U : Field n) (A : Link 4 n→Vector) :
    currentRows n j α δ U (referenceRoot n A)+parentRows n j δ A=currentCurvatureRows n j α U A := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change priorRows n j α U (referenceRoot n A)+0=_
    exact add_zero _
  · change Real.sqrt δ • meanRows n U (referenceRoot n A)+ -(Real.sqrt δ • boundaryRows n A)=0
    have hm : meanRows n U (referenceRoot n A)=boundaryRows n A := by
      apply (WithLp.equiv 2 _).injective
      exact rootBlock_referenceRoot n U A
    rw [hm,add_neg_cancel]

lemma currentGeneratedQuadratic_curvature (n j : ℕ) (α δ : ℝ) (U : Field n) (A : Link 4 n→Vector) :
    currentGeneratedQuadratic n j α δ U A=
      eliminated (currentRows n j α δ U) (currentCurvatureRows n j α U A)/2 := by
  rw [←currentRows_referenceRoot n j α δ U A,eliminated_add_range]
  rfl

lemma currentCurvatureRows_norm_sq (n j : ℕ) (U : Field n)
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction n U=0) (A : Link 4 n→Vector) :
    ‖currentCurvatureRows n j 4 U A‖^2≤4*curvatureUpper*fieldEnergy U (fun l=>imaginary (A l)) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖priorRows n j 4 U (referenceRoot n A)‖^2+‖(0 : MeanRows n)‖^2≤_
  simp only [norm_zero,zero_pow (by decide : 2≠0),add_zero]
  have hp : ‖priorRows n j 4 U (referenceRoot n A)‖^2=
      2*generatedQuadratic (doubleIndex n) j 4 (referenceLift U) (rootVectorL n (referenceRoot n A)) := by
    unfold generatedQuadratic
    change _=2*(‖priorRows n j 4 U (referenceRoot n A)‖^2/2)
    ring
  rw [hp]
  have hf : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift U)=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hU,mul_zero]
  have h := generatedQuadratic_upper_curvature (referenceLift U) hf j (rootVectorL n (referenceRoot n A))
  change _≤curvatureUpper*fieldEnergy (referenceLift U) (fun l=>imaginary (vectorL (rootJet n (referenceRoot n A) l))) at h
  rw [imaginary_rootJet,rootJet_referenceRoot,fieldEnergy_referenceJet] at h
  nlinarith only [h]


lemma currentGeneratedQuadratic_le_curvature (n j : ℕ) (δ : ℝ) (U : Field n)
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction n U=0) (A : Link 4 n→Vector) :
    currentGeneratedQuadratic n j 4 δ U A≤2*curvatureUpper*fieldEnergy U (fun l=>imaginary (A l)) := by
  have h := eliminated_le (currentRows n j 4 δ U) (currentCurvatureRows n j 4 U A) 0
  simp only [map_zero,zero_add] at h
  have hc := currentCurvatureRows_norm_sq n j U hU A
  rw [currentGeneratedQuadratic_curvature]
  linarith

lemma currentCurvatureRows_eq_zero (n j : ℕ) (U : Field n)
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction n U=0) (A : Link 4 n→Vector)
    (hA : fieldEnergy U (fun l=>imaginary (A l))=0) : currentCurvatureRows n j 4 U A=0 := by
  have h := currentCurvatureRows_norm_sq n j U hU A
  rw [hA,mul_zero] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (currentCurvatureRows n j 4 U A)])

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceTangentLift
