/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
import Mettapedia.QuantumTheory.YangMills.WilsonHaarSchurResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegionalResponse
/-!
# Colour Ward identities for exact current Haar marginals

At the identity retained field, simultaneous SU(2) conjugation preserves
an arbitrary selected marginal of the actual Wilson history. All complementary
root variables and every finer history keep their full Haar integration.
The first selected jet vanishes; mixed Hessian entries between distinct
colour axes vanish. These statements hold for all real beta and alpha,
before volume, finite depth and the selected set.

Left translation of complementary group variables preserves the selected
partition exactly. Any such compensating Lie shift therefore has zero mean
score at the identity. The genuine selected action Hessian is the mean
translated contact minus the score second moment, under one unchanged
normalized complementary law. The three physical colours and all kernel
normalizers remain explicit. The selected logarithmic Haar coordinates add
exactly two thirds of the squared tangent mass. Their potential is identified
with the actual normalized selected density, up to its constant partition.

The history index j represents j+1 primitive eliminations. Selecting current
roots gives the current conditional marginal; the identities also allow any
other selected subset. No small-chart conditioning, Gaussian substitution,
positive finite-beta reserve or running-coupling estimate is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentWard
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedLaplace SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedRelativeEntropy WilsonCycleResponse

lemma freeHistory_one_eq_fixedRootMap (n : ℕ) : ∀j (u : NoiseConfig n j),
    freeHistory n (fun _=>1) j u=fixedRootMap n j 1 u := by
  intro j
  induction j with
  | zero=>intro u;simp [freeHistory,fixedRootMap,rootedSection_eq_extendNoise,WilsonBlockGauge.referenceLift_one]
  | succ j ih=>
    intro u
    simp only [freeHistory,fixedRootMap,SU2WilsonAveragedPressure.referenceFamily_one,
      rootedSection_eq_extendNoise,WilsonBlockGauge.referenceLift_one,Pi.one_apply,mul_one,ih]


lemma groupCost_conjugate (n j : ℕ) (β α : ℝ) (g : SU2) (u : NoiseConfig n j) :
    historyCost n j β α (1,freeHistory n (fun _=>1) j (fun i=>g*u i*g⁻¹))=
      historyCost n j β α (1,freeHistory n (fun _=>1) j u) := by
  rw [freeHistory_one_eq_fixedRootMap,freeHistory_one_eq_fixedRootMap]
  have h:=SU2WilsonAveragedRegionalResponse.Conjugation.historyCost_conjugate n j β α g⁻¹ 1 u
  simpa only [inv_inv,SU2WilsonAveragedRegionalResponse.Conjugation.gaugeAct_constant_one] using h

lemma freeSplitGroupWeight_conjugate (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (g : SU2)
    (u : S→SU2) (b : {i : NoiseIndex n j // i∉S}→SU2) :
    freeSplitGroupWeight n j β α 1 (fun _=>1) S
      ((fun i=>g*u i*g⁻¹),(fun i=>g*b i*g⁻¹))=
      freeSplitGroupWeight n j β α 1 (fun _=>1) S (u,b) := by
  unfold freeSplitGroupWeight
  change Real.exp (-historyCost n j β α (1,freeHistory n (fun _=>1) j _))=_
  have he : ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NoiseIndex n j=>SU2)
      (fun i=>i∈S)).symm ((fun i=>g*u i*g⁻¹),(fun i=>g*b i*g⁻¹)))=
      fun i=>g*((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NoiseIndex n j=>SU2)
        (fun i=>i∈S)).symm (u,b)) i*g⁻¹ := by
    funext i
    change (if h : i∈S then g*u ⟨i,h⟩*g⁻¹ else g*b ⟨i,h⟩*g⁻¹)=
      g*(if h : i∈S then u ⟨i,h⟩ else b ⟨i,h⟩)*g⁻¹
    split_ifs <;> rfl
  rw [he,groupCost_conjugate]
  rfl

/-- Global colour conjugation preserves the full complementary Haar marginal. -/
lemma freeMarginalGroupWeight_conjugate (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (g : SU2) (u : S→SU2) :
    freeMarginalGroupWeight n j β α 1 (fun _=>1) S (fun i=>g*u i*g⁻¹)=
      freeMarginalGroupWeight n j β α 1 (fun _=>1) S u := by
  change (∫b,freeSplitGroupWeight n j β α 1 (fun _=>1) S ((fun i=>g*u i*g⁻¹),b))=
    ∫b,freeSplitGroupWeight n j β α 1 (fun _=>1) S (u,b)
  have h:=integral_conjugatePi (fun _ : {i : NoiseIndex n j // i∉S}=>g⁻¹)
    (fun b=>freeSplitGroupWeight n j β α 1 (fun _=>1) S ((fun i=>g*u i*g⁻¹),b))
  simp only [inv_inv] at h
  rw [←h]
  apply integral_congr_ae
  exact ae_of_all _ (fun b=>freeSplitGroupWeight_conjugate n j β α S g u b)

lemma freeMarginalFactor_halfTurn (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (i : Fin 3) (a : S→Vector) :
    freeMarginalFactor n j β α 1 (fun _=>1) S (piHalfTurn i a)=
      freeMarginalFactor n j β α 1 (fun _=>1) S a := by
  simp only [freeMarginalFactor_eq_group,piHalfTurn_apply,expChart_halfTurn]
  exact freeMarginalGroupWeight_conjugate n j β α S (axisGroup i) _

lemma freeMarginalCost_halfTurn (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (i : Fin 3) (a : S→Vector) :
    freeMarginalCost n j β α 1 (fun _=>1) S (piHalfTurn i a)=
      freeMarginalCost n j β α 1 (fun _=>1) S a := by
  unfold freeMarginalCost
  rw [freeMarginalFactor_halfTurn]


section HalfTurnCalculus
variable {ι : Type*} [Fintype ι]

lemma hessian_halfTurn (f : (ι→Vector)→ℝ) (hf : ContDiff ℝ 2 f)
    (hinv : ∀i a,f (piHalfTurn i a)=f a) (i : Fin 3) (A B : ι→Vector) :
    fderiv ℝ (fderiv ℝ f) 0 (piHalfTurn i A) (piHalfTurn i B)=
      fderiv ℝ (fderiv ℝ f) 0 A B := by
  have hh:=Mettapedia.ProbabilityTheory.LogConcave.hessian_comp_linear_apply
    f hf (piHalfTurn (ι:=ι) i).toContinuousLinearMap 0 A B
  have he : (fun a=>f (piHalfTurn i a))=f :=funext (hinv i)
  change fderiv ℝ (fderiv ℝ (fun a=>f (piHalfTurn i a))) 0 A B=
    fderiv ℝ (fderiv ℝ f) (piHalfTurn i 0) (piHalfTurn i A) (piHalfTurn i B) at hh
  rw [he,map_zero] at hh
  exact hh.symm

lemma hessian_orthogonal_axes (f : (ι→Vector)→ℝ) (hf : ContDiff ℝ 2 f)
    (hinv : ∀i a,f (piHalfTurn i a)=f a) (i k : Fin 3) (hik : i≠k)
    (a b : ι→ℝ) :
    fderiv ℝ (fderiv ℝ f) 0
      (fun l=>a l • EuclideanSpace.basisFun (Fin 3) ℝ i)
      (fun l=>b l • EuclideanSpace.basisFun (Fin 3) ℝ k)=0 := by
  let A : ι→Vector:=fun l=>a l • EuclideanSpace.basisFun (Fin 3) ℝ i
  let B : ι→Vector:=fun l=>b l • EuclideanSpace.basisFun (Fin 3) ℝ k
  have hA : piHalfTurn i A=A := by
    ext l r
    simp [A,halfTurn_apply,axisSign,EuclideanSpace.basisFun_apply]
    split_ifs <;> simp_all
  have hB : piHalfTurn i B=-B := by
    ext l r
    simp [B,halfTurn_apply,axisSign,EuclideanSpace.basisFun_apply]
    split_ifs <;> simp_all
  have hh:=hessian_halfTurn f hf hinv i A B
  rw [hA,hB,map_neg] at hh
  change fderiv ℝ (fderiv ℝ f) 0 A B=0
  linarith
end HalfTurnCalculus

lemma contDiff_identity_freeMarginalCost (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) :
    ContDiff ℝ 2 (freeMarginalCost n j β α 1 (fun _=>1) S) := by
  apply contDiff_freeMarginalCost
  · intro k
    have hp : SU2WilsonBlockIntegration.potential (1 : SU2)=0 := by
      change 1-(Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re/(Fintype.card (Fin 2):ℝ)=0
      norm_num
    simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,hp]
  · intro k
    funext e
    simp [blockField]

/-- The actual selected action has no first jet at the identity field. -/
lemma freeMarginalCost_first_jet_zero (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) :
    fderiv ℝ (freeMarginalCost n j β α 1 (fun _=>1) S) 0=0 := by
  let f : (S→SU2)→ℝ:=fun u=> -Real.log (freeMarginalGroupWeight n j β α 1 (fun _=>1) S u)
  have he : pullback f 1=freeMarginalCost n j β α 1 (fun _=>1) S :=by
    funext a
    simp only [pullback,Pi.one_apply,mul_one,f,freeMarginalCost,freeMarginalFactor_eq_group]
  rw [←he]
  apply first_cycle_jet_zero f
  · intro g U
    simp only [f,freeMarginalGroupWeight_conjugate]
  · rw [he]
    exact (contDiff_identity_freeMarginalCost n j β α S).differentiable (by norm_num) 0

/-- Different colour axes have zero mixed action Hessian at the identity. -/
lemma freeMarginalCost_hessian_orthogonal_axes (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (i k : Fin 3) (hik : i≠k) (a b : S→ℝ) :
    fderiv ℝ (fderiv ℝ (freeMarginalCost n j β α 1 (fun _=>1) S)) 0
      (fun l=>a l • EuclideanSpace.basisFun (Fin 3) ℝ i)
      (fun l=>b l • EuclideanSpace.basisFun (Fin 3) ℝ k)=0 :=
  hessian_orthogonal_axes _ (contDiff_identity_freeMarginalCost n j β α S)
    (freeMarginalCost_halfTurn n j β α S) i k hik a b

private lemma compact_score_first {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasureSpace T] [BorelSpace T]
    [SecondCountableTopology T] [IsLocallyFiniteMeasure (volume : Measure T)]
    (H : E×T→ℝ) (hH : ContDiff ℝ 2 H) {s : Set T} (hs : IsCompact s)
    (hpos : ∀x,0<∫b in s,Real.exp (-H (x,b))) (x A : E) :
    fderiv ℝ (fun x=>-Real.log (∫b in s,Real.exp (-H (x,b)))) x A=
      ∫b,fderiv ℝ H (x,b) (A,0) ∂(volume.restrict s).tilted (fun b=>-H (x,b)) := by
  let Z : E→ℝ:=fun x=>∫b in s,Real.exp (-H (x,b))
  have hZ : ContDiff ℝ 2 Z:=Mettapedia.ProbabilityTheory.LogConcave.contDiff_two_integral_compact _ hH.neg.exp hs
  have hd : fderiv ℝ Z x A= -(∫b in s,fderiv ℝ H (x,b) (A,0)*Real.exp (-H (x,b))) := by
    rw [show fderiv ℝ Z x A=∫b in s,fderiv ℝ (fun p=>Real.exp (-H p)) (x,b) (A,0) from
      Mettapedia.ProbabilityTheory.LogConcave.fderiv_integral_compact_apply _
        (hH.neg.exp.of_le (by norm_num)) x A hs]
    simp_rw [fderiv_exp (f:=fun p=>-H p) (hH.differentiable (by norm_num) _).neg,
      fderiv_fun_neg,smul_apply,neg_apply,smul_eq_mul]
    rw [←integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ (fun b=>by ring)
  change fderiv ℝ (fun x=>-Real.log (Z x)) x A=_
  rw [fderiv_fun_neg,fderiv.log (hZ.differentiable (by norm_num) x) (hpos x).ne']
  simp only [neg_apply,smul_apply,smul_eq_mul]
  rw [hd,Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
  dsimp only [Z]
  ring

/-- Differentiation uses the same normalized complementary law and its full score. -/
lemma freeMarginalCost_derivative (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) (a A : S→Vector) :
    fderiv ℝ (freeMarginalCost n j β α V B S) a A=
      ∫b,fderiv ℝ (freeMarginalFiberCost n j β α V B S) (a,b) (A,0)
        ∂freeMarginalFiberLaw n j β α V B S a := by
  let ν:=Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar)
  let : MeasureSpace ({i : NoiseIndex n j // i∉S}→Vector):=
    {toMeasurableSpace:=inferInstance,volume:=ν}
  let : IsFiniteMeasure (volume : Measure ({i : NoiseIndex n j // i∉S}→Vector)):=by
    change IsFiniteMeasure ν;infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure ({i : NoiseIndex n j // i∉S}→Vector)) :=
    IsFiniteMeasure.toIsLocallyFiniteMeasure _
  let H:=freeMarginalFiberCost n j β α V B S
  let K:=Metric.closedBall (0 : {i : NoiseIndex n j // i∉S}→Vector) Real.pi
  have hre : ν.restrict K=ν:=Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  have hratio (x : S→Vector) : (∫b,Real.exp (-H (x,b)) ∂ν)=freeMarginalFactor n j β α V B S x :=
    (freeMarginalFactor_eq_logHaar n j β α V B S x).symm
  have hpos (x : S→Vector) : 0<∫b in K,Real.exp (-H (x,b)) :=by
    change 0<∫b,Real.exp (-H (x,b)) ∂ν.restrict K
    rw [hre,hratio]
    exact freeMarginalFactor_pos n j β α V B S x
  have he : (fun x : S→Vector=>-Real.log (∫b in K,Real.exp (-H (x,b)) ))=
      freeMarginalCost n j β α V B S :=by
    funext x
    change -Real.log (∫b,Real.exp (-H (x,b)) ∂ν.restrict K)=_
    rw [hre,hratio]
    rfl
  have hc:=compact_score_first H (contDiff_freeMarginalFiberCost n j β α V B hflat hblock S)
    (isCompact_closedBall _ _) hpos a A
  rw [he] at hc
  change _=(∫b,fderiv ℝ H (a,b) (A,0) ∂(ν.restrict K).tilted (fun b=>-H (a,b))) at hc
  rw [hre] at hc
  exact hc

private lemma identity_totalAction_zero (n : ℕ) : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0 := by
  have hp : SU2WilsonBlockIntegration.potential (1 : SU2)=0 := by
    change 1-(Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re/(Fintype.card (Fin 2):ℝ)=0
    norm_num
  simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,hp]
private lemma identity_block (n : ℕ) : blockField (1 : Field (doubleIndex n))=(1 : Field n) := by
  funext e;simp [blockField]

lemma freeMarginalFiber_score_mean_zero (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (∫b,fderiv ℝ (freeMarginalFiberCost n j β α 1 (fun _=>1) S) (0,b) (A,0)
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 := by
  rw [←freeMarginalCost_derivative n j β α 1 (fun _=>1)
    (fun k=>identity_totalAction_zero _) (fun k=>identity_block _) S 0 A,
    freeMarginalCost_first_jet_zero]
  rfl

lemma freeMarginalFiber_mixed_ward (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (i k : Fin 3) (hik : i≠k) (a b : S→ℝ) :
    (∫z,fderiv ℝ (fderiv ℝ (freeMarginalFiberCost n j β α 1 (fun _=>1) S)) (0,z)
      ((fun l=>a l • EuclideanSpace.basisFun (Fin 3) ℝ i),0)
      ((fun l=>b l • EuclideanSpace.basisFun (Fin 3) ℝ k),0)
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=
    _root_.ProbabilityTheory.covariance
      (fun z=>fderiv ℝ (freeMarginalFiberCost n j β α 1 (fun _=>1) S) (0,z)
        ((fun l=>a l • EuclideanSpace.basisFun (Fin 3) ℝ i),0))
      (fun z=>fderiv ℝ (freeMarginalFiberCost n j β α 1 (fun _=>1) S) (0,z)
        ((fun l=>b l • EuclideanSpace.basisFun (Fin 3) ℝ k),0))
      (freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) := by
  have hh:=freeMarginalCost_hessian n j β α 1 (fun _=>1)
    (fun k=>identity_totalAction_zero _) (fun k=>identity_block _) S 0
    (fun l=>a l • EuclideanSpace.basisFun (Fin 3) ℝ i)
    (fun l=>b l • EuclideanSpace.basisFun (Fin 3) ℝ k)
  rw [freeMarginalCost_hessian_orthogonal_axes n j β α S i k hik a b] at hh
  linarith only [hh]


/-- Selected exponential sources with arbitrary complementary left translations. -/
def compensatedCost (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : {i : NoiseIndex n j // i∉S}→Vector)
    (p : ℝ × ({i : NoiseIndex n j // i∉S}→Vector)) : ℝ:=
  historyCost n j β α (1,freeHistory n (fun _=>1) j
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NoiseIndex n j=>SU2) (fun i=>i∈S)).symm
      ((fun i=>expChart (p.1 • A i)),(fun i=>expChart (p.1 • m i)*expChart (p.2 i)))))

lemma contDiff_compensatedCost (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : {i : NoiseIndex n j // i∉S}→Vector) :
    ContDiff ℝ 2 (compensatedCost n j β α S A m) := by
  unfold compensatedCost
  simp_rw [freeHistory_one_eq_fixedRootMap]
  apply contDiff_fixedReferenceCost n β α 1 j
  · intro e;exact contDiff_const
  intro i
  by_cases hi : i∈S
  · change ContDiff ℝ ω (fun p : ℝ × ({i : NoiseIndex n j // i∉S}→Vector)=>
      quaternion (if h : i∈S then expChart (p.1 • A ⟨i,h⟩) else expChart (p.1 • m ⟨i,h⟩)*expChart (p.2 ⟨i,h⟩)))
    simp only [dite_eq_left hi]
    exact contDiff_quaternion_expChart.comp (by fun_prop)
  · change ContDiff ℝ ω (fun p : ℝ × ({i : NoiseIndex n j // i∉S}→Vector)=>
      quaternion (if h : i∈S then expChart (p.1 • A ⟨i,h⟩) else expChart (p.1 • m ⟨i,h⟩)*expChart (p.2 ⟨i,h⟩)))
    simp only [dite_eq_right hi,quaternion_mul]
    exact (contDiff_quaternion_expChart.comp (by fun_prop)).mul
      (contDiff_quaternion_expChart.comp (by fun_prop))

lemma compensatedCost_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : {i : NoiseIndex n j // i∉S}→Vector)
    (b : {i : NoiseIndex n j // i∉S}→Vector) :
    compensatedCost n j β α S A m (0,b)=freeMarginalFiberCost n j β α 1 (fun _=>1) S (0,b) := by
  unfold compensatedCost freeMarginalFiberCost freeCoordinateCost
  simp only [zero_smul,expChart_zero,one_mul]
  congr 3
  funext i
  change (if h : i∈S then 1 else expChart (b ⟨i,h⟩))=
    expChart (if h : i∈S then 0 else b ⟨i,h⟩)
  split_ifs <;> simp

/-- Complementary translation preserves the actual selected partition at every source value. -/
lemma compensated_partition (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : {i : NoiseIndex n j // i∉S}→Vector) (t : ℝ) :
    (∫b,Real.exp (-compensatedCost n j β α S A m (t,b))
      ∂Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar))=
      freeMarginalFactor n j β α 1 (fun _=>1) S (t • A) := by
  let f : ({i : NoiseIndex n j // i∉S}→SU2)→ℝ:=fun b=>
    freeSplitGroupWeight n j β α 1 (fun _=>1) S
      ((fun i=>expChart (t • A i)),(fun i=>expChart (t • m i)*b i))
  have hf : Continuous f :=by dsimp [f];fun_prop
  change (∫b,f (fun i=>expChart (b i)) ∂Measure.pi (fun _=>logHaar))=_
  rw [integral_pi_logHaar,←SU2HaarLaplace.integral_chart f hf.aestronglyMeasurable]
  have ht:=integral_mul_left_eq_self (μ:=(volume : Measure ({i : NoiseIndex n j // i∉S}→SU2)))
    (fun b : {i : NoiseIndex n j // i∉S}→SU2=>freeSplitGroupWeight n j β α 1 (fun _=>1) S
      ((fun i=>expChart (t • A i)),b)) (fun i=>expChart (t • m i))
  change (∫b,f b)=_ at ht
  rw [ht,freeMarginalFactor_eq_group]
  rfl

def compensatedScore (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : {i : NoiseIndex n j // i∉S}→Vector)
    (b : {i : NoiseIndex n j // i∉S}→Vector) : ℝ:=
  fderiv ℝ (compensatedCost n j β α S A m) (0,b) (1,0)

def compensatedContact (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : {i : NoiseIndex n j // i∉S}→Vector)
    (b : {i : NoiseIndex n j // i∉S}→Vector) : ℝ:=
  fderiv ℝ (fderiv ℝ (compensatedCost n j β α S A m)) (0,b) (1,0) (1,0)

/-- Exact mean-zero score for every complementary shift, under the full unchanged law. -/
lemma compensated_score_mean_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : {i : NoiseIndex n j // i∉S}→Vector) :
    (∫b,compensatedScore n j β α S A m b
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 := by
  let ν:=Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar)
  let : MeasureSpace ({i : NoiseIndex n j // i∉S}→Vector):=
    {toMeasurableSpace:=inferInstance,volume:=ν}
  let : IsFiniteMeasure (volume : Measure ({i : NoiseIndex n j // i∉S}→Vector)):=by
    change IsFiniteMeasure ν;infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure ({i : NoiseIndex n j // i∉S}→Vector)) :=
    IsFiniteMeasure.toIsLocallyFiniteMeasure _
  let H:=compensatedCost n j β α S A m
  let K:=Metric.closedBall (0 : {i : NoiseIndex n j // i∉S}→Vector) Real.pi
  have hre : ν.restrict K=ν:=Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  have hpos (t : ℝ) : 0<∫b in K,Real.exp (-H (t,b)) :=by
    change 0<∫b,Real.exp (-H (t,b)) ∂ν.restrict K
    rw [hre,compensated_partition]
    exact freeMarginalFactor_pos n j β α 1 (fun _=>1) S _
  have he : (fun t : ℝ=>-Real.log (∫b in K,Real.exp (-H (t,b))))=
      fun t=>freeMarginalCost n j β α 1 (fun _=>1) S (t • A) :=by
    funext t
    change -Real.log (∫b,Real.exp (-H (t,b)) ∂ν.restrict K)=_
    rw [hre,compensated_partition]
    rfl
  have hlaw : (volume.restrict K).tilted (fun b=>-H (0,b))=
      freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 :=by
    change (ν.restrict K).tilted _=_
    rw [hre]
    simp_rw [show ∀b,H (0,b)=freeMarginalFiberCost n j β α 1 (fun _=>1) S (0,b) from
      compensatedCost_zero n j β α S A m]
    rfl
  have hc:=compact_score_first H (contDiff_compensatedCost n j β α S A m)
    (isCompact_closedBall _ _) hpos 0 1
  rw [he,hlaw] at hc
  have hd:=((contDiff_identity_freeMarginalCost n j β α S).differentiable (by norm_num) 0).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ=>t • A) A 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const A
  have hd' : HasFDerivAt (freeMarginalCost n j β α 1 (fun _=>1) S) (fderiv ℝ (freeMarginalCost n j β α 1 (fun _=>1) S) 0) ((0:ℝ) • A) :=by
    simpa only [zero_smul] using hd
  have hz:=hd'.comp_hasDerivAt 0 (show HasDerivAt (fun t : ℝ=>t • A) A 0 from hline)
  rw [freeMarginalCost_first_jet_zero] at hz
  have hz' : fderiv ℝ (fun t : ℝ=>freeMarginalCost n j β α 1 (fun _=>1) S (t • A)) 0 1=0 :=by
    simpa only [deriv,Function.comp_def,zero_apply] using hz.deriv
  rw [hz'] at hc
  exact hc.symm

/-- The score second moment remains in the genuine signed marginal Hessian. -/
lemma compensated_signed_hessian (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : {i : NoiseIndex n j // i∉S}→Vector) :
    fderiv ℝ (fderiv ℝ (freeMarginalCost n j β α 1 (fun _=>1) S)) 0 A A=
      (∫b,compensatedContact n j β α S A m b
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)-
      ∫b,(compensatedScore n j β α S A m b)^2
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 := by
  let ν:=Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar)
  let : MeasureSpace ({i : NoiseIndex n j // i∉S}→Vector):=
    {toMeasurableSpace:=inferInstance,volume:=ν}
  let : IsFiniteMeasure (volume : Measure ({i : NoiseIndex n j // i∉S}→Vector)):=by
    change IsFiniteMeasure ν;infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure ({i : NoiseIndex n j // i∉S}→Vector)) :=
    IsFiniteMeasure.toIsLocallyFiniteMeasure _
  let H:=compensatedCost n j β α S A m
  let K:=Metric.closedBall (0 : {i : NoiseIndex n j // i∉S}→Vector) Real.pi
  have hre : ν.restrict K=ν:=Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  have hpos (t : ℝ) : 0<∫b in K,Real.exp (-H (t,b)) :=by
    change 0<∫b,Real.exp (-H (t,b)) ∂ν.restrict K
    rw [hre,compensated_partition]
    exact freeMarginalFactor_pos n j β α 1 (fun _=>1) S _
  have he : (fun t : ℝ=>-Real.log (∫b in K,Real.exp (-H (t,b))))=
      fun t=>freeMarginalCost n j β α 1 (fun _=>1) S (t • A) :=by
    funext t
    change -Real.log (∫b,Real.exp (-H (t,b)) ∂ν.restrict K)=_
    rw [hre,compensated_partition]
    rfl
  have hlaw : (volume.restrict K).tilted (fun b=>-H (0,b))=
      freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 :=by
    change (ν.restrict K).tilted _=_
    rw [hre]
    simp_rw [show ∀b,H (0,b)=freeMarginalFiberCost n j β α 1 (fun _=>1) S (0,b) from
      compensatedCost_zero n j β α S A m]
    rfl
  have hc:=Mettapedia.ProbabilityTheory.LogConcave.covariance_score_eq_hessian_sub_marginal
    H (contDiff_compensatedCost n j β α S A m) (isCompact_closedBall _ _) hpos 0 1 1
  rw [he,hlaw] at hc
  let L : ℝ→L[ℝ](S→Vector):=(ContinuousLinearMap.id ℝ ℝ).smulRight A
  have hline:=Mettapedia.ProbabilityTheory.LogConcave.hessian_comp_linear_apply
    (freeMarginalCost n j β α 1 (fun _=>1) S) (contDiff_identity_freeMarginalCost n j β α S) L 0 1 1
  have hh : fderiv ℝ (fderiv ℝ (fun t : ℝ=>freeMarginalCost n j β α 1 (fun _=>1) S (t • A))) 0 1 1=
      fderiv ℝ (fderiv ℝ (freeMarginalCost n j β α 1 (fun _=>1) S)) 0 A A :=by
    simpa only [L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,zero_smul,one_smul] using hline
  rw [hh] at hc
  have hcont : Continuous (compensatedScore n j β α S A m) :=by
    have hd:=(contDiff_compensatedCost n j β α S A m).continuous_fderiv (by norm_num)
    unfold compensatedScore
    fun_prop
  have hmem:=freeMarginalFiber_memLp n j β α 1 (fun _=>1)
    (fun k=>identity_totalAction_zero _) (fun k=>identity_block _) S 0 _ hcont
  change _root_.ProbabilityTheory.covariance (compensatedScore n j β α S A m)
    (compensatedScore n j β α S A m) (freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=
    (∫b,compensatedContact n j β α S A m b ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)-_ at hc
  let : IsProbabilityMeasure (freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0):=
    freeMarginalFiber_probability n j β α 1 (fun _=>1)
      (fun k=>identity_totalAction_zero _) (fun k=>identity_block _) S 0
  rw [_root_.ProbabilityTheory.covariance_eq_sub hmem hmem,compensated_score_mean_zero] at hc
  simp only [Pi.mul_apply,mul_zero,sub_zero] at hc
  simp_rw [←pow_two] at hc
  linarith only [hc]

private lemma sinc_norm_line (A : Vector) (t : ℝ) : Real.sinc ‖t • A‖=Real.sinc (t*‖A‖) :=by
  rw [norm_smul,Real.norm_eq_abs]
  rcases le_or_gt 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht,neg_mul,Real.sinc_neg]

private lemma sinc_line_jet (A : Vector) :
    deriv (fun t : ℝ=>Real.sinc (t*‖A‖)) 0=0 ∧
      deriv (deriv (fun t : ℝ=>Real.sinc (t*‖A‖))) 0= -‖A‖^2/3 :=by
  by_cases ha : A=0
  · subst A;simp
  let r:=‖A‖
  have hr : r≠0:=norm_ne_zero_iff.mpr ha
  let f : ℝ→ℝ:=fun t=>Real.sinc (t*r)
  have hf : ContDiff ℝ 3 f :=by
    have he : f=fun t : ℝ=>Real.sinc ‖t • A‖:=funext (fun t=>(sinc_norm_line A t).symm)
    rw [he]
    exact (contDiff_sinc_norm.comp (by fun_prop : ContDiff ℝ ω (fun t : ℝ=>t • A))).of_le (by norm_num)
  have hf1 : ContDiff ℝ 2 (deriv f):=hf.deriv'
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)):=hf1.deriv'
  have he : (fun t : ℝ=>(t*r)*f t)=fun t=>Real.sin (t*r) :=by
    funext t
    by_cases ht : t*r=0
    · simp [ht]
    · simp only [f,Real.sinc_of_ne_zero ht]
      have ht0 : t≠0:=fun h=>ht (by rw [h,zero_mul])
      field_simp [ht0,hr]
  have h1 (t : ℝ) : r*f t+(t*r)*deriv f t=Real.cos (t*r)*r :=by
    have hleft:=(((hasDerivAt_id t).mul_const r).mul ((hf.differentiable (by norm_num) t).hasDerivAt))
    have hright:=((hasDerivAt_id t).mul_const r).sin
    change HasDerivAt (fun t : ℝ=>(t*r)*f t) _ t at hleft
    rw [he] at hleft
    simpa only [id_eq,one_mul] using hleft.unique hright
  have h2 (t : ℝ) : 2*r*deriv f t+(t*r)*deriv (deriv f) t= -Real.sin (t*r)*r^2 :=by
    have hleft:=(((hf.differentiable (by norm_num) t).hasDerivAt.const_mul r).add
      (((hasDerivAt_id t).mul_const r).mul ((hf1.differentiable (by norm_num) t).hasDerivAt)))
    have hright:=(((hasDerivAt_id t).mul_const r).cos).mul_const r
    have he1 : (fun t=>r*f t+(t*r)*deriv f t)=(fun t=>Real.cos (t*r)*r):=funext h1
    change HasDerivAt (fun t : ℝ=>r*f t+(t*r)*deriv f t) _ t at hleft
    rw [he1] at hleft
    have hh:=hleft.unique hright
    simp only [id_eq,one_mul] at hh
    nlinarith only [hh]
  have hleft:=(((hf1.differentiable (by norm_num) 0).hasDerivAt.const_mul (2*r)).add
    (((hasDerivAt_id (0:ℝ)).mul_const r).mul ((hf2.differentiable (by norm_num) 0).hasDerivAt)))
  have hright:=((((hasDerivAt_id (0:ℝ)).mul_const r).sin).neg).mul_const (r^2)
  have he2 : (fun t=>2*r*deriv f t+(t*r)*deriv (deriv f) t)=
      (fun t=> -Real.sin (t*r)*r^2):=funext h2
  change HasDerivAt (fun t : ℝ=>2*r*deriv f t+(t*r)*deriv (deriv f) t) _ 0 at hleft
  rw [he2] at hleft
  have hh:=hleft.unique hright
  have hd1:=h2 0
  simp only [id_eq,one_mul,zero_mul,add_zero,Real.sin_zero,Real.cos_zero,neg_zero] at hh hd1
  have hd10 : deriv f 0=0 :=by
    have hzero : (2*r)*deriv f 0=0:=by simpa using hd1
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hr)
  have hd20 : deriv (deriv f) 0= -r^2/3 :=by
    have hzero : r*(3*deriv (deriv f) 0+r^2)=0 :=by nlinarith only [hh]
    have hzero':=(mul_eq_zero.mp hzero).resolve_left hr
    linarith only [hzero']
  exact ⟨hd10,hd20⟩

/-- Exact second contact of the SU(2) logarithmic Haar factor at zero. -/
lemma haarPotential_ray_second (A : Vector) :
    deriv (deriv (fun t : ℝ=>haarPotential (t • A))) 0=(2/3:ℝ)*‖A‖^2 :=by
  let f : ℝ→ℝ:=fun t=>Real.sinc (t*‖A‖)
  have hf : ContDiff ℝ 2 f :=by
    have he : f=fun t : ℝ=>Real.sinc ‖t • A‖:=funext (fun t=>(sinc_norm_line A t).symm)
    rw [he]
    exact (contDiff_sinc_norm.comp (by fun_prop : ContDiff ℝ ω (fun t : ℝ=>t • A))).of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 (deriv f):=hf.deriv'
  have hjet:=sinc_line_jet A
  have hf0 : f 0=1:=by simp [f]
  let g : ℝ→ℝ:=fun t=>Real.log (2*Real.pi^2)+(-2)*Real.log (f t)
  have hderiv : deriv g =ᶠ[𝓝 (0:ℝ)] (fun t=>(-2)*deriv f t/f t) :=by
    filter_upwards [hf.continuous.continuousAt.eventually_ne (show f 0≠0 by rw [hf0];norm_num)] with t ht
    have hd:=(((hf.differentiable (by norm_num) t).hasDerivAt.log ht).const_mul (-2)).const_add (Real.log (2*Real.pi^2))
    simpa only [g,mul_div_assoc] using hd.deriv
  have dh:=(((hf1.differentiable (by norm_num) 0).hasDerivAt.const_mul (-2)).div
    ((hf.differentiable (by norm_num) 0).hasDerivAt) (show f 0≠0 by rw [hf0];norm_num)).deriv
  have hsecond : deriv (deriv g) 0=(2/3:ℝ)*‖A‖^2 :=by
    rw [hderiv.deriv_eq]
    change deriv (fun t=>(-2)*deriv f t/f t) 0=_ at dh
    rw [dh,hf0,show deriv f 0=0 from hjet.1,
      show deriv (deriv f) 0= -‖A‖^2/3 from hjet.2]
    ring
  have hsmall : ∀ᶠt : ℝ in 𝓝 0,‖t • A‖<Real.pi :=by
    have hc : Continuous (fun t : ℝ=>‖t • A‖):=by fun_prop
    have hh : ‖(0:ℝ) • A‖<Real.pi:=by simpa using Real.pi_pos
    exact hc.continuousAt.eventually (gt_mem_nhds hh)
  have he : (fun t : ℝ=>haarPotential (t • A))=ᶠ[𝓝 0] g :=by
    filter_upwards [hsmall] with t ht
    rw [haarPotential_eq ht,sinc_norm_line]
    dsimp only [g,f]
    ring
  rw [he.deriv.deriv_eq]
  exact hsecond

private lemma deriv2_sum {ι : Type*} [Fintype ι] (f : ι→ℝ→ℝ) (x : ℝ)
    (hf : ∀i,ContDiffAt ℝ 2 (f i) x) :
    deriv (deriv (fun t=>∑i,f i t)) x=∑i,deriv (deriv (f i)) x :=by
  have he : deriv (fun t=>∑i,f i t)=ᶠ[𝓝 x] (fun t=>∑i,deriv (f i) t) :=by
    filter_upwards [Filter.eventually_all.mpr (fun i=> (hf i).eventually (by norm_num))] with t ht
    exact (HasDerivAt.fun_sum (fun i (_ : i∈(univ : Finset ι))=>
      ((ht i).differentiableAt (by norm_num)).hasDerivAt)).deriv
  rw [he.deriv_eq]
  exact (HasDerivAt.fun_sum (fun i (_ : i∈(univ : Finset ι))=>
    (((hf i).derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt)).deriv

lemma contDiffAt_haarPotential_line (A : Vector) :
    ContDiffAt ℝ 2 (fun t : ℝ=>haarPotential (t • A)) 0 :=by
  have hh : ContDiffAt ℝ ω haarPotential ((0:ℝ) • A) :=by
    simpa only [zero_smul,norm_zero] using contDiffAt_haarPotential (a:=0) (by simpa using Real.pi_pos)
  exact (hh.comp 0 (by fun_prop : ContDiffAt ℝ ω (fun t : ℝ=>t • A) 0)).of_le (by norm_num)

lemma selectedHaar_ray_second {ι : Type*} [Fintype ι] (A : ι→Vector) :
    deriv (deriv (fun t : ℝ=>∑i,haarPotential (t • A i))) 0=(2/3:ℝ)*∑i,‖A i‖^2 :=by
  rw [deriv2_sum (fun i t=>haarPotential (t • A i)) 0 (fun i=>contDiffAt_haarPotential_line (A i))]
  simp_rw [haarPotential_ray_second]
  rw [Finset.mul_sum]

/-- Selected logarithmic action, including its actual Haar coordinate density. -/
def selectedCoordinateCost (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (a : S→Vector) : ℝ:=
  freeMarginalCost n j β α 1 (fun _=>1) S a+∑i,haarPotential (a i)

/-- The partition is independent of the selected coordinates; every other density factor remains. -/
lemma selectedCoordinateCost_eq_neg_log_density (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (a : S→Vector) (ha : ∀i,‖a i‖<Real.pi) :
    selectedCoordinateCost n j β α S a+Real.log (relativeDensity n j β α 1)=
      -Real.log (freeMarginalWeight n j β α 1 (fun _=>1) S a/relativeDensity n j β α 1) :=by
  have hdom : a∈logDomain S:=by simpa [logDomain,Metric.mem_ball,dist_zero_right] using ha
  have hp:=productJacobian_pos hdom
  have hf:=freeMarginalFactor_pos n j β α 1 (fun _=>1) S a
  have hw : 0<freeMarginalWeight n j β α 1 (fun _=>1) S a:=mul_pos hf hp
  rw [Real.log_div hw.ne' (relativeDensity_pos n j β α 1).ne']
  unfold selectedCoordinateCost freeMarginalCost freeMarginalWeight
  rw [Real.log_mul hf.ne' hp.ne',log_productJacobian hdom]
  simp only [haarPotential,Finset.sum_neg_distrib]
  ring

/-- Genuine full-law selected curvature, with its score square and exact Haar contact. -/
lemma selectedCoordinateCost_signed_second (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S→Vector) (m : {i : NoiseIndex n j // i∉S}→Vector) :
    deriv (deriv (fun t : ℝ=>selectedCoordinateCost n j β α S (t • A))) 0=
      (∫b,compensatedContact n j β α S A m b
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)-
      (∫b,(compensatedScore n j β α S A m b)^2
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
      (2/3:ℝ)*∑i,‖A i‖^2 :=by
  have hf : ContDiffAt ℝ 2 (fun t : ℝ=>freeMarginalCost n j β α 1 (fun _=>1) S (t • A)) 0:=
    ((contDiff_identity_freeMarginalCost n j β α S).comp (by fun_prop)).contDiffAt
  have hh : ContDiffAt ℝ 2 (fun t : ℝ=>∑i,haarPotential (t • A i)) 0:=
    ContDiffAt.sum (fun i (_ : i∈(univ : Finset S))=>contDiffAt_haarPotential_line (A i))
  have hsum:=Mettapedia.Analysis.deriv_deriv_linearCombination hf hh 1 1
  simp only [one_mul] at hsum
  change deriv (deriv (fun t : ℝ=>freeMarginalCost n j β α 1 (fun _=>1) S (t • A)+
    ∑i,haarPotential (t • A i))) 0=_
  rw [hsum,selectedHaar_ray_second]
  have hline:=deriv2_ray (contDiff_identity_freeMarginalCost n j β α S) 0 A 0
  simp only [zero_add,zero_smul] at hline
  rw [hline,compensated_signed_hessian]

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentWard
