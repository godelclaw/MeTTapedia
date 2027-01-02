/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2FlatGaugeTransport
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality

/-!
# The complete flat Wilson Schur form and its normalized Gaussian law

The actual joint Wilson tangent cost, including a moving retained field,
identifies its charged restriction with the complete complex Maxwell
history: the finest curl occurs once and every soft mismatch remains.
Square completion only inverts a positive conditional precision; the
fine Maxwell precision may have gauge zero modes. The charged stationary
history attains the full real Schur minimum. Global Cartan stabilizers
and the parallelogram identity remove all neutral/charged cross terms,
and the genuine neutral joint Hessian is background independent.

Consequently the full three-color current row form is exactly the sum
of the identity neutral conditional precision and the charged conditional
precision at its actual compatible Cartan phases. The algebraic dictionary
holds at every volume and depth, for positive finer penalty and nonnegative
next penalty, including resonant phases. Equal penalties use the existing
`generatedConditional` matrix.

The local rotations and real/complex color split preserve product Lebesgue
measure and each linkwise squared norm. At penalties both equal to four,
the actual normalized current Gaussian transports to the existing product
neutral and charged law. For each flat SU(2) retained field, one pointwise
Cartan choice and one local color map work before every depth and positive
coupling. The map preserves every spatially weighted squared mass.
The existing centered quadratic curvature-energy covariance bound therefore
holds for its explicitly transported marks, with rate and constants fixed
before volume, flat retained field, depth and coupling. Coincident and
nearby plaquettes remain covered by the distance shift of four.

The current Gaussian law has its own strictly positive finite normalizer
for positive beta and both penalties at least four. Algebraic transport
outside this range does not assert a probability law. No smooth or
measurable selector in the retained background is used. Exact action rays
are differentiated before taking any Schur minimum; no marginal tangent
limit is differentiated. Spatial covariance here is for the stated Gaussian
quadratic marks at penalty four, not the nonlinear Haar current law or a
spatial theorem throughout the entire penalty interval [4,8]. Curved
finite-temperature comparison, fresh sourced normalizers and signed
bad-region reserve remain separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace ComplexOrder Matrix
namespace Mettapedia.QuantumTheory.YangMills.SU2FlatGaussianSchur
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonAveragedRooted SU2WilsonAveragedLaplace
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedCartanJets SU2WilsonAveragedKernel
open SU2FlatGaugeTransport WilsonFlatKineticComparison WilsonFlatKineticElimination
open SU2WilsonAveragedFlat (chargedVector)
open SU2WilsonAveragedGaussian (extendL)

/-! ## Complete charged histories and conditional square completion -/

/-- Complex histories with every finer field and the retained coarse field. -/
abbrev ComplexHistory (n j : ℕ) := MaxwellAveragedBackgroundSoft.History n j

/-- Insert actual tree-zero free amplitudes and the moving retained amplitude. -/
def complexHistory (n : ℕ) : (j : ℕ) → (Link 4 n → ℂ) →
    (NoiseIndex n j → ℂ) → ComplexHistory n (j+1)
  | 0,v,a=>(extendL n a,v)
  | j+1,v,a=>(extendL (scaleIndex n (j+1)) (fun i=>a (.inr i)),
      complexHistory n j v (fun i=>a (.inl i)))

lemma complexHistory_finest (n j : ℕ) (v : Link 4 n → ℂ) (a : NoiseIndex n j → ℂ) :
    MaxwellAveragedBackgroundSoft.finest n (j+1) (complexHistory n j v a)=finestAmplitude n j a := by
  cases j <;> rfl

lemma complexHistory_coarse (n : ℕ) : ∀j (v : Link 4 n → ℂ) (a : NoiseIndex n j → ℂ),
    MaxwellAveragedBackgroundSoft.coarse n (j+1) (complexHistory n j v a)=v := by
  intro j
  induction j with
  | zero=>intro v a;rfl
  | succ j ih=>intro v a;exact ih v (fun i=>a (.inl i))

lemma penaltyJet_charged_retained (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ)
    (v : Link 4 n → ℂ) : ∀j (a : NoiseIndex n j → ℂ),
    historyPenaltyJet n j (SU2WilsonAveragedFlat.variation (u 0) (hu 0) v)
      (freeRay n j (cartanFamily n u hu) (chargedNoise n j a))=
    MaxwellAveragedBackgroundSoft.penalty (fun k μ=>(u k μ)^2) n (j+1) (complexHistory n j v a) := by
  intro j
  induction j with
  | zero=>
    intro a
    change softJetEnergy (SU2WilsonAveragedFlat.variation (u 0) (hu 0) v)
      (fun t=>finestField n 0 (freeRay n 0 (cartanFamily n u hu) (chargedNoise n 0 a) t))=_
    rw [finest_chargedRay,softJetEnergy_charged _ _ _ _ (hu2 0),
      block_of_tree_zero (u 1) (hu 1) (finestAmplitude n 0 a) (finestAmplitude_tree n 0 a)]
    change _=0+∑l : Link 4 n,‖v l-MaxwellAveragedBackground.block
      (fun μ=>(u 1 μ)^2) (finestAmplitude n 0 a) l‖^2
    exact (zero_add _).symm
  | succ j ih=>
    intro a
    change softJetEnergy
      (fun t=>finestField n j (freeRay n j (cartanFamily n u hu) (chargedNoise n j (fun i=>a (.inl i))) t))
      (fun t=>finestField n (j+1) (freeRay n (j+1) (cartanFamily n u hu) (chargedNoise n (j+1) a) t))+
      historyPenaltyJet n j (SU2WilsonAveragedFlat.variation (u 0) (hu 0) v)
        (freeRay n j (cartanFamily n u hu) (chargedNoise n j (fun i=>a (.inl i))))=_
    rw [finest_chargedRay,finest_chargedRay,ih,softJetEnergy_charged _ _ _ _ (hu2 (j+1)),
      block_of_tree_zero (u (j+2)) (hu (j+2)) (finestAmplitude n (j+1) a) (finestAmplitude_tree n (j+1) a)]
    change _+_=MaxwellAveragedBackgroundSoft.penalty (fun k μ=>(u k μ)^2) n (j+1)
      (complexHistory n j v (fun i=>a (.inl i)))+
      MaxwellAveragedBackgroundSoft.mass
        (MaxwellAveragedBackgroundSoft.finest n (j+1) (complexHistory n j v (fun i=>a (.inl i)))-
          MaxwellAveragedBackground.block (fun μ=>(u (j+2) μ)^2) (finestAmplitude n (j+1) a))
    rw [complexHistory_finest,add_comm]
    rfl

lemma joint_charged_hessian (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ)
    (v : Link 4 n → ℂ) (a : NoiseIndex n j → ℂ) :
    HasDerivAt (deriv (fun t : ℝ=>historyAction n j α
      (SU2WilsonAveragedFlat.variation (u 0) (hu 0) v t,
        freeRay n j (cartanFamily n u hu) (chargedNoise n j a) t)))
      (MaxwellAveragedBackground.energy (fun μ=>(u (j+1) μ)^2) (finestAmplitude n j a)+
        α*MaxwellAveragedBackgroundSoft.penalty (fun k μ=>(u k μ)^2) n (j+1)
          (complexHistory n j v a)) 0 := by
  have hzero : (cartanFamily n u hu) 0=SU2WilsonAveragedFlat.variation (u 0) (hu 0) v 0 := by
    funext l
    simp only [cartanFamily,SU2WilsonAveragedFlat.variation,zero_smul,expChart_zero,one_mul]
  have ha := aligned_coarse_change n j (fun _=>(cartanFamily n u hu) 0)
    (SU2WilsonAveragedFlat.variation (u 0) (hu 0) v)
    (freeRay n j (cartanFamily n u hu) (chargedNoise n j a)) hzero
    (aligned_freeRay n (cartanFamily n u hu) (cartanFamily_flat n u hu)
      (cartanFamily_block n u hu hu2) j (chargedNoise n j a))
  have hh := historyAction_hessian_of_alignedCurve α
    (SU2WilsonAveragedFlat.variation (u 0) (hu 0) v)
    (freeRay n j (cartanFamily n u hu) (chargedNoise n j a))
    (SU2WilsonAveragedFlat.contDiff_variation (u 0) (hu 0) v) ha
    (by rw [finest_freeRay_zero];exact cartanFamily_flat n u hu (j+1))
  rw [wilsonJet_charged,penaltyJet_charged_retained n u hu hu2 v j a] at hh
  exact hh

open SU2WilsonAveragedSchur SU2WilsonAveragedStiffness
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources

lemma conditional_cost_split (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hH : (conditionalPrecision n α ζ A).PosDef)
    (v : Link 4 n → ℂ) (a : RootIndex n → ℂ) :
    quadratic A (extendL n a)+α*MaxwellAveragedBackgroundSoft.mass
      (v-MaxwellAveragedBackground.block ζ (extendL n a))=
    quadratic (eliminatedPrecision n α ζ A) v+
      quadratic (conditionalPrecision n α ζ A) (a-stationaryRoot n α ζ A v) := by
  have hh := penalized_cost_split ((extendMatrix n).conjTranspose*A*extendMatrix n)
    (rootBlockMatrix n ζ) α hH v a
  rw [restricted_quadratic,extendMatrix_mulVec] at hh
  simpa only [rootBlockMatrix_mulVec,SU2WilsonAveragedGaussian.blockL_apply,
    stationaryRoot,MaxwellAveragedBackgroundSoft.mass,Pi.sub_apply,
    conditionalPrecision,eliminatedPrecision] using hh

lemma conditional_cost_lower (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ)
    (hH : (conditionalPrecision n α ζ A).PosDef)
    (v : Link 4 n → ℂ) (a : RootIndex n → ℂ) :
    quadratic (eliminatedPrecision n α ζ A) v≤
      quadratic A (extendL n a)+α*MaxwellAveragedBackgroundSoft.mass
        (v-MaxwellAveragedBackground.block ζ (extendL n a)) := by
  rw [conditional_cost_split n α ζ A hH v a]
  exact le_add_of_nonneg_right
    (Complex.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg _)).1

theorem exists_stationary_noise (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      (historyPrecision n j α u A).PosDef → ∀v : Link 4 n → ℂ,
      ∃a : NoiseIndex n j → ℂ,
        SU2WilsonAveragedStiffness.historyCost n j α u A (complexHistory n j v a)=
          quadratic (generatedPrecision n α u j A) v := by
  intro j
  induction j with
  | zero=>
    intro A hH v
    rw [historyPrecision_zero] at hH
    refine ⟨stationaryRoot n α (fun μ=>(u 1 μ)^2) A v,?_⟩
    simpa only [SU2WilsonAveragedStiffness.historyCost,complexHistory,
      MaxwellAveragedBackgroundSoft.finest,MaxwellAveragedBackgroundSoft.penalty,
      MaxwellAveragedBackgroundSoft.mismatch,zero_add,generatedPrecision] using
      stationaryRoot_cost n α (fun μ=>(u 1 μ)^2) A hH v
  | succ j ih=>
    intro A hH v
    let K := eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A
    obtain ⟨a,ha⟩ := ih K (historyPrecision_eliminated_posDef n j α u A hH) v
    let m := stationaryRoot (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A (finestAmplitude n j a)
    refine ⟨Sum.elim a m,?_⟩
    have he := stationaryRoot_cost (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A
      (conditionalPrecision_posDef n j α u A hH) (finestAmplitude n j a)
    change quadratic A (extendL (scaleIndex n (j+1)) m)+α*
      (MaxwellAveragedBackgroundSoft.penalty (fun k μ=>(u k μ)^2) n (j+1) (complexHistory n j v a)+
        MaxwellAveragedBackgroundSoft.mass (MaxwellAveragedBackgroundSoft.finest n (j+1)
          (complexHistory n j v a)-MaxwellAveragedBackground.block (fun μ=>(u (j+2) μ)^2)
            (extendL (scaleIndex n (j+1)) m)))=_
    rw [complexHistory_finest]
    change quadratic K (MaxwellAveragedBackgroundSoft.finest n (j+1) (complexHistory n j v a))+
      α*MaxwellAveragedBackgroundSoft.penalty (fun k μ=>(u k μ)^2) n (j+1) (complexHistory n j v a)=_ at ha
    rw [complexHistory_finest] at ha
    change quadratic A (extendL (scaleIndex n (j+1)) m)+
      α*MaxwellAveragedBackgroundSoft.mass (finestAmplitude n j a-
        MaxwellAveragedBackground.block (fun μ=>(u (j+2) μ)^2) (extendL (scaleIndex n (j+1)) m))=
      quadratic K (finestAmplitude n j a) at he
    change _=quadratic (generatedPrecision n α u j K) v
    linarith only [ha,he]

theorem generatedPrecision_le_history (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    ∀j (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
      (historyPrecision n j α u A).PosDef → ∀(v : Link 4 n → ℂ) (a : NoiseIndex n j → ℂ),
      quadratic (generatedPrecision n α u j A) v≤
        SU2WilsonAveragedStiffness.historyCost n j α u A (complexHistory n j v a) := by
  intro j
  induction j with
  | zero=>
    intro A hH v a
    rw [historyPrecision_zero] at hH
    simpa only [SU2WilsonAveragedStiffness.historyCost,complexHistory,
      MaxwellAveragedBackgroundSoft.finest,MaxwellAveragedBackgroundSoft.penalty,
      MaxwellAveragedBackgroundSoft.mismatch,zero_add,generatedPrecision] using
      conditional_cost_lower n α (fun μ=>(u 1 μ)^2) A hH v a
  | succ j ih=>
    intro A hH v a
    let K := eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A
    have ha := ih K (historyPrecision_eliminated_posDef n j α u A hH) v (fun i=>a (.inl i))
    have he := conditional_cost_lower (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A
      (conditionalPrecision_posDef n j α u A hH) (finestAmplitude n j (fun i=>a (.inl i))) (fun i=>a (.inr i))
    change _≤quadratic A (extendL (scaleIndex n (j+1)) (fun i=>a (.inr i)))+α*
      (MaxwellAveragedBackgroundSoft.penalty (fun k μ=>(u k μ)^2) n (j+1)
        (complexHistory n j v (fun i=>a (.inl i)))+
        MaxwellAveragedBackgroundSoft.mass (MaxwellAveragedBackgroundSoft.finest n (j+1)
          (complexHistory n j v (fun i=>a (.inl i)))-
          MaxwellAveragedBackground.block (fun μ=>(u (j+2) μ)^2)
            (extendL (scaleIndex n (j+1)) (fun i=>a (.inr i)))))
    rw [complexHistory_finest]
    change quadratic (generatedPrecision n α u j K) v≤
      quadratic K (MaxwellAveragedBackgroundSoft.finest n (j+1) (complexHistory n j v (fun i=>a (.inl i))))+
      α*MaxwellAveragedBackgroundSoft.penalty (fun k μ=>(u k μ)^2) n (j+1)
        (complexHistory n j v (fun i=>a (.inl i))) at ha
    rw [complexHistory_finest] at ha
    change quadratic K (finestAmplitude n j (fun i=>a (.inl i)))≤_ at he
    change quadratic (generatedPrecision n α u j K) v≤_
    linarith only [ha,he]

/-! ## Actual joint Hessian and the full real charged minimum -/

/-- Full real joint row cost in the fixed matching-frame coordinates. -/
def freeJointCost (n j : ℕ) (α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (A : Link 4 n → Vector) (a : HistoryTangent n j) : ℝ :=
  ‖WilsonFlatKineticElimination.rowL n j α (B 0)
    (A,rotateTangent n (matchingFrames n B) j a)‖^2

lemma free_joint_ray (n j : ℕ) (α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k)
    (A : Link 4 n → Vector) (a : HistoryTangent n j) (t : ℝ) :
    historyAction n j α (leftVariation (B 0) (fun l=>imaginary (A l)) t,freeRay n j B a t)=
      historyAction n j α (leftVariation (B 0) (fun l=>imaginary (A l)) t,
        fixedRay n j (B 0) (rotateTangent n (matchingFrames n B) j a) t) := by
  have hh := historyAction_gauge n j (matchingFrames n B) (matchingFrames_double n B) α
    (leftVariation (B 0) (fun l=>imaginary (A l)) t)
    (fixedRootMap n j (B 0) (conjugateNoises n (matchingFrames n B) j (fun i=>expChart (t • a i))))
  rw [gauge_fixedRootMap_between n (B 0) B (matchingFrames n B)
    (matchingFrames_reference n B hflat hblock)] at hh
  have hcoarse : gaugeAct (matchingFrames n B 0) (leftVariation (B 0) (fun l=>imaginary (A l)) t)=
      leftVariation (B 0) (fun l=>imaginary (A l)) t := gaugeAct_one _
  erw [hcoarse] at hh
  rw [conjugateNoises_exp] at hh
  exact hh

lemma freeJointCost_hessian {α : ℝ} (hα : 0≤α) (n j : ℕ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k)
    (A : Link 4 n → Vector) (a : HistoryTangent n j) :
    HasDerivAt (deriv (fun t=>historyAction n j α
      (leftVariation (B 0) (fun l=>imaginary (A l)) t,freeRay n j B a t)))
      (freeJointCost n j α B A a) 0 := by
  have he : (fun t : ℝ=>historyAction n j α
      (leftVariation (B 0) (fun l=>imaginary (A l)) t,freeRay n j B a t))=
      fun t=>historyAction n j α (leftVariation (B 0) (fun l=>imaginary (A l)) t,
        fixedRay n j (B 0) (rotateTangent n (matchingFrames n B) j a) t) :=
    funext (free_joint_ray n j α B hflat hblock A a)
  rw [he]
  exact joint_hessian hα (B 0) (hflat 0) (A,rotateTangent n (matchingFrames n B) j a)

lemma freeJointCost_charged {α : ℝ} (hα : 0≤α) (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ)
    (v : Link 4 n → ℂ) (a : NoiseIndex n j → ℂ) :
    freeJointCost n j α (cartanFamily n u hu) (fun l=>chargedVector (v l)) (chargedNoise n j a)=
      SU2WilsonAveragedStiffness.historyCost n j α u
        (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2)) (complexHistory n j v a) := by
  have hreal := freeJointCost_hessian hα n j (cartanFamily n u hu)
    (cartanFamily_flat n u hu) (cartanFamily_block n u hu hu2)
    (fun l=>chargedVector (v l)) (chargedNoise n j a)
  have hh := hreal.unique (joint_charged_hessian n j α u hu hu2 v a)
  simpa only [SU2WilsonAveragedStiffness.historyCost,complexHistory_finest,maxwellPrecision_quadratic] using hh

lemma freeJointCost_parallelogram (n j : ℕ) (α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (A C : Link 4 n → Vector) (a c : HistoryTangent n j) :
    freeJointCost n j α B (A+C) (a+c)+freeJointCost n j α B (A-C) (a-c)=
      2*(freeJointCost n j α B A a+freeJointCost n j α B C c) := by
  simp only [freeJointCost,rotateTangent_add,rotateTangent_sub]
  have hplus : (A+C,rotateTangent n (matchingFrames n B) j a+rotateTangent n (matchingFrames n B) j c)=
      (A,rotateTangent n (matchingFrames n B) j a)+(C,rotateTangent n (matchingFrames n B) j c) := rfl
  have hminus : (A-C,rotateTangent n (matchingFrames n B) j a-rotateTangent n (matchingFrames n B) j c)=
      (A,rotateTangent n (matchingFrames n B) j a)-(C,rotateTangent n (matchingFrames n B) j c) := rfl
  rw [hplus,hminus,map_add,map_sub,norm_add_sq_real,norm_sub_sq_real]
  ring

lemma gauge_leftVariation_constant (n : ℕ) (g : SU2) (B : Field n)
    (hB : gaugeAct (fun _=>g) B=B) (A : Link 4 n → Vector) (t : ℝ) :
    gaugeAct (fun _=>g) (leftVariation B (fun l=>imaginary (A l)) t)=
      leftVariation B (fun l=>imaginary (adjointEquiv g (A l))) t := by
  funext l
  simp only [gaugeAct,leftVariation,vectorL_imaginary]
  rw [←map_smul,expChart_adjointEquiv]
  have hb := congrFun hB l
  change g*B l*g⁻¹=B l at hb
  calc
    _=(g*expChart (t • A l)*g⁻¹)*(g*B l*g⁻¹) := by group
    _=_ := by rw [hb]

lemma freeJointCost_adjoint {α : ℝ} (hα : 0≤α) (n j : ℕ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (g : SU2)
    (hB : ∀k,gaugeAct (fun _=>g) (B k)=B k)
    (A : Link 4 n → Vector) (a : HistoryTangent n j) :
    freeJointCost n j α B (fun l=>adjointEquiv g (A l)) (fun i=>adjointEquiv g (a i))=
      freeJointCost n j α B A a := by
  have he : (fun t : ℝ=>historyAction n j α
      (leftVariation (B 0) (fun l=>imaginary (adjointEquiv g (A l))) t,
        freeRay n j B (fun i=>adjointEquiv g (a i)) t))=
      fun t=>historyAction n j α (leftVariation (B 0) (fun l=>imaginary (A l)) t,freeRay n j B a t) := by
    funext t
    rw [←gauge_leftVariation_constant n g (B 0) (hB 0) A t,←gauge_freeRay_constant n j B g hB a t]
    exact historyAction_gauge n j (fun _ _=>g) (fun _ _=>rfl) α
      (leftVariation (B 0) (fun l=>imaginary (A l)) t) (freeRay n j B a t)
  have hh := freeJointCost_hessian hα n j B hflat hblock
    (fun l=>adjointEquiv g (A l)) (fun i=>adjointEquiv g (a i))
  rw [he] at hh
  exact hh.unique (freeJointCost_hessian hα n j B hflat hblock A a)

lemma freeJointCost_flip {α : ℝ} (hα : 0≤α) (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ)
    (A : Link 4 n → Vector) (a : HistoryTangent n j) :
    freeJointCost n j α (cartanFamily n u hu) (fun l=>flipVector (A l)) (fun i=>flipVector (a i))=
      freeJointCost n j α (cartanFamily n u hu) A a := by
  have hh := freeJointCost_adjoint hα n j (cartanFamily n u hu)
    (cartanFamily_flat n u hu) (cartanFamily_block n u hu hu2) flipElement
    (gauge_cartanFamily_flip n u hu) A a
  simpa only [adjoint_flipElement] using hh

lemma freeJointCost_color_split {α : ℝ} (hα : 0≤α) (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ)
    (v : Link 4 n → ℝ) (w : Link 4 n → ℂ)
    (a : NoiseIndex n j → ℝ) (z : NoiseIndex n j → ℂ) :
    freeJointCost n j α (cartanFamily n u hu)
      ((fun l=>neutralVector (v l))+(fun l=>chargedVector (w l)))
      (neutralNoise n j a+chargedNoise n j z)=
    freeJointCost n j α (cartanFamily n u hu) (fun l=>neutralVector (v l)) (neutralNoise n j a)+
      freeJointCost n j α (cartanFamily n u hu) (fun l=>chargedVector (w l)) (chargedNoise n j z) := by
  have hp := freeJointCost_parallelogram n j α (cartanFamily n u hu)
    (fun l=>neutralVector (v l)) (fun l=>chargedVector (w l)) (neutralNoise n j a) (chargedNoise n j z)
  have hf := freeJointCost_flip hα n j u hu hu2
    ((fun l=>neutralVector (v l))+(fun l=>chargedVector (w l))) (neutralNoise n j a+chargedNoise n j z)
  have hA : (fun l=>flipVector (((fun l=>neutralVector (v l))+(fun l=>chargedVector (w l))) l))=
      (fun l=>neutralVector (v l))-(fun l=>chargedVector (w l)) := by
    funext l
    exact flip_neutral_add_charged (v l) (w l)
  have ha : (fun i=>flipVector ((neutralNoise n j a+chargedNoise n j z) i))=
      neutralNoise n j a-chargedNoise n j z := by
    funext i
    exact flip_neutral_add_charged (a i) (z i)
  rw [hA,ha] at hf
  linarith only [hp,hf]

lemma vector_color_split (A : Vector) :
    neutralVector (colorEquiv A).1+chargedVector (colorEquiv A).2=A := by
  rw [←joinColor_eq,←colorEquiv_symm]
  exact colorEquiv.symm_apply_apply A

theorem generatedQuadratic_charged {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v : Link 4 n → ℂ) :
    generatedQuadratic n j α (circleFamily n b 0) (fun l=>chargedVector (v l))=
      quadratic (generatedPrecision n α (fun k μ=>(b k μ:ℂ)) j
        (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(b (j+1) μ:ℂ)^2))) v/2 := by
  let u : ℕ → Fin 4 → ℂ := fun k μ=>(b k μ:ℂ)
  let hu : ∀k μ,‖u k μ‖=1 := fun k μ=>(b k μ).norm_coe
  have hu2 : ∀k μ,(u (k+1) μ)^2=u k μ := by
    intro k μ
    simpa only [u,Circle.coe_pow] using congrArg (fun z : Circle=>(z:ℂ)) (hb k μ)
  let B := cartanFamily n u hu
  let P := maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2)
  let Q := quadratic (generatedPrecision n α u j P) v
  let A : Link 4 n → Vector := fun l=>chargedVector (v l)
  let L := noiseRows n j α (B 0)
  let b0 := retainedRows n j α (B 0) A
  have hH : (historyPrecision n j α u P).PosDef := by
    have hh := SU2WilsonAveragedGaussian.gramMatrix_posDef hα n j b hb
    rw [gramMatrix_eq_historyPrecision hα.le] at hh
    exact hh
  have hjoint (a : NoiseIndex n j → ℂ) :
      freeJointCost n j α B A (chargedNoise n j a)=
        SU2WilsonAveragedStiffness.historyCost n j α u P (complexHistory n j v a) :=
    freeJointCost_charged hα.le n j u hu hu2 v a
  have hup : Mettapedia.Analysis.HilbertQuadraticElimination.eliminated L b0≤Q := by
    obtain ⟨a,ha⟩ := exists_stationary_noise n α u j P hH v
    have ht := Mettapedia.Analysis.HilbertQuadraticElimination.eliminated_le L b0
      (rotateTangent n (matchingFrames n B) j (chargedNoise n j a))
    have he : ‖L (rotateTangent n (matchingFrames n B) j (chargedNoise n j a))+b0‖^2=Q := by
      rw [←rowL_split]
      exact (hjoint a).trans ha
    exact ht.trans_eq he
  have hlo : Q≤Mettapedia.Analysis.HilbertQuadraticElimination.eliminated L b0 := by
    apply Mettapedia.Analysis.HilbertQuadraticElimination.lower_eliminated
    intro a
    obtain ⟨x,hx⟩ := rotateTangent_surjective n j (matchingFrames n B) a
    let r : NoiseIndex n j → ℝ := fun i=>(colorEquiv (x i)).1
    let z : NoiseIndex n j → ℂ := fun i=>(colorEquiv (x i)).2
    have hparts : x=neutralNoise n j r+chargedNoise n j z := by
      funext i
      exact (vector_color_split (x i)).symm
    have hzero : (fun _ : Link 4 n=>neutralVector (0:ℝ))=0 := by
      ext l k
      fin_cases k <;> rfl
    have hsplit : freeJointCost n j α B A x=
        freeJointCost n j α B 0 (neutralNoise n j r)+
          freeJointCost n j α B A (chargedNoise n j z) := by
      rw [hparts]
      have he := freeJointCost_color_split hα.le n j u hu hu2 (0 : Link 4 n→ℝ) v r z
      simpa only [Pi.zero_apply,hzero,zero_add] using he
    have hn : 0≤freeJointCost n j α B 0 (neutralNoise n j r) := sq_nonneg _
    have hgen := generatedPrecision_le_history n α u j P hH v z
    rw [←hjoint z] at hgen
    have hval : Q≤freeJointCost n j α B A x := by
      rw [hsplit]
      exact hgen.trans (le_add_of_nonneg_left hn)
    change Q≤‖L a+b0‖^2
    rw [←rowL_split]
    simpa only [freeJointCost,hx] using hval
  change Mettapedia.Analysis.HilbertQuadraticElimination.eliminated L b0/2=Q/2
  exact congrArg (fun y : ℝ=>y/2) (le_antisymm hup hlo)

lemma freeJointCost_penalty_difference (n : ℕ) (B : ∀k,Field (scaleIndex n k))
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (B 0)=0)
    (A : Link 4 n → Vector) (a : Tangent n) :
    freeJointCost n 0 1 B A a-freeJointCost n 0 0 B A a=
      countingMass ((fun l=>imaginary (A l))-rootBlockL n (B 0)
        (rotateTangent n (matchingFrames n B) 0 a)) := by
  let z : Input n 0 := (A,rotateTangent n (matchingFrames n B) 0 a)
  have h1 := rowL_norm_sq (by norm_num : (0:ℝ)≤1) n 0 (B 0) hB z
  have h0 := rowL_norm_sq (by norm_num : (0:ℝ)≤0) n 0 (B 0) hB z
  have hp := sum_penaltyL n (B 0) hB 0 z
  change countingMass ((fun l=>imaginary (A l))-rootBlockL n (B 0)
    (rotateTangent n (matchingFrames n B) 0 a))=_ at hp
  change ‖WilsonFlatKineticElimination.rowL n 0 1 (B 0) z‖^2-
    ‖WilsonFlatKineticElimination.rowL n 0 0 (B 0) z‖^2=_
  rw [h1,h0,hp]
  ring

lemma charged_mismatch_mass (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ)
    (v : Link 4 n → ℂ) (a : RootIndex n → ℂ) :
    countingMass ((fun l=>imaginary (chargedVector (v l)))-rootBlockL n (cartanFamily n u hu 0)
      (rotateTangent n (matchingFrames n (cartanFamily n u hu)) 0 (chargedNoise n 0 a)))=
      MaxwellAveragedBackgroundSoft.mass (v-MaxwellAveragedBackground.block (fun μ=>(u 1 μ)^2) (extendL n a)) := by
  rw [←freeJointCost_penalty_difference n (cartanFamily n u hu) (cartanFamily_flat n u hu 0),
    freeJointCost_charged (by norm_num : (0:ℝ)≤1) n 0 u hu hu2,
    freeJointCost_charged (by norm_num : (0:ℝ)≤0) n 0 u hu hu2]
  simp only [SU2WilsonAveragedStiffness.historyCost,complexHistory,
    MaxwellAveragedBackgroundSoft.finest,MaxwellAveragedBackgroundSoft.penalty,
    MaxwellAveragedBackgroundSoft.mismatch,zero_add,one_mul,zero_mul,add_zero]
  ring

lemma rootVectorL_charged (n : ℕ) (a : RootIndex n → ℂ) :
    WilsonFlatGaussianSources.rootVectorL n (chargedNoise n 0 a)=
      fun e=>chargedVector (extendL n a e) := by
  funext e
  change vectorL (extendFree n (fun i=>imaginary (chargedVector (a i))) e)=chargedVector (extendL n a e)
  rw [←extendFree_map n vectorL (map_zero _)]
  simp only [vectorL_imaginary]
  exact extendFree_map n chargedVector chargedVector_zero a e

theorem currentRows_charged {α δ : ℝ} (hα : 0<α) (hδ : 0≤δ) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : RootIndex n → ℂ) :
    ‖WilsonFlatGaussianSources.currentRows n j α δ (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (chargedNoise n 0 a))‖^2=
    quadratic (conditionalPrecision n δ (fun μ=>(b 1 μ:ℂ)^2)
      (generatedPrecision (doubleIndex n) α (fun k μ=>(b (k+1) μ:ℂ)) j
        (maxwellPrecision (scaleIndex (doubleIndex n) (j+1)) (fun μ=>(b (j+2) μ:ℂ)^2)))) a := by
  let B := circleFamily n b
  let G := matchingFrames n B
  have hflat := circleFamily_flat n b
  have hblock := circleFamily_block n b hb
  have hf : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift (B 0))=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift]
    exact mul_eq_zero_of_right 4 (hflat 0)
  have hframe : gaugeAct (G 1) (referenceLift (B 0))=B 1 := matchingFrames_reference n B hflat hblock 1
  have hq := generatedQuadratic_gauge hα.le (doubleIndex n) j (G 1) (referenceLift (B 0)) hf
    (WilsonFlatGaussianSources.rootVectorL n (chargedNoise n 0 a))
  rw [hframe,←rootVectorL_rotate_family n G,rootVectorL_charged] at hq
  have hbs : ∀k μ,(b (k+1+1) μ)^2=b (k+1) μ := fun k μ=>hb (k+1) μ
  have hp := generatedQuadratic_charged hα (doubleIndex n) j (fun k μ=>b (k+1) μ) hbs (extendL n a)
  have hu2 : ∀k μ,(b (k+1) μ:ℂ)^2=(b k μ:ℂ) := by
    intro k μ
    simpa only [Circle.coe_pow] using congrArg (fun z : Circle=>(z:ℂ)) (hb k μ)
  have hm := charged_mismatch_mass n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) hu2 0 a
  have hz : (fun l : Link 4 n=>imaginary (chargedVector ((0 : Link 4 n→ℂ) l)))=0 := by
    simp only [Pi.zero_apply,chargedVector_zero,map_zero]
    rfl
  rw [hz,zero_sub] at hm
  simp only [countingMass,Pi.neg_apply,norm_neg] at hm
  change _=MaxwellAveragedBackgroundSoft.mass
    (0-MaxwellAveragedBackground.block (fun μ=>(b 1 μ:ℂ)^2) (extendL n a)) at hm
  simp only [zero_sub,MaxwellAveragedBackgroundSoft.mass,Pi.neg_apply,norm_neg] at hm
  rw [WilsonFlatGaussianSources.currentRows_norm hδ,conditionalPrecision_quadratic]
  rw [←hq]
  erw [hp]
  change countingMass (rootBlockL n (circleFamily n b 0)
    (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (chargedNoise n 0 a)))=
      MaxwellAveragedBackgroundSoft.mass
        (MaxwellAveragedBackground.block (fun μ=>(b 1 μ:ℂ)^2) (extendL n a)) at hm
  rw [hm]
  ring

theorem currentRows_charged_same {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : RootIndex n → ℂ) :
    ‖WilsonFlatGaussianSources.currentRows n j α α (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (chargedNoise n 0 a))‖^2=
      quadratic (generatedConditional n j α b) a :=
  currentRows_charged hα hα.le n j b hb a

/-! ## Neutral Hessian and neutral Schur minimum -/

private def cyclicQuaternion : ℍ := ⟨1/2,1/2,1/2,1/2⟩

private lemma cyclicQuaternion_norm : ‖cyclicQuaternion‖=1 := by
  have hs : Quaternion.normSq cyclicQuaternion=1 := by norm_num [cyclicQuaternion,Quaternion.normSq_def']
  rw [Quaternion.normSq_eq_norm_mul_self] at hs
  nlinarith only [hs,norm_nonneg cyclicQuaternion]

private def cyclicFrame : SU2 := ⟨matrix cyclicQuaternion,matrix_mem _ cyclicQuaternion_norm⟩

private lemma quaternion_cyclicFrame : quaternion cyclicFrame=cyclicQuaternion := by
  apply matrix_injective
  exact matrix_quaternion cyclicFrame

private lemma adjoint_cyclicFrame (A : Vector) :
    adjointEquiv cyclicFrame A=WithLp.toLp 2 ![A 1,A 2,A 0] := by
  have he := congrArg vectorL (imaginary_adjointEquiv cyclicFrame A)
  rw [vectorL_imaginary] at he
  refine he.trans ?_
  have hgi : quaternion (cyclicFrame⁻¹)=star cyclicQuaternion := by
    rw [SU2WilsonAveragedLinearization.quaternion_inv_star,quaternion_cyclicFrame]
  rw [frame_apply,quaternion_cyclicFrame,hgi]
  ext i
  fin_cases i <;> simp [cyclicQuaternion,imaginary,vectorL] <;> ring

private lemma adjoint_cyclicFrame_neutral (r : ℝ) :
    adjointEquiv cyclicFrame (neutralVector r)=chargedVector (r : ℂ) := by
  rw [adjoint_cyclicFrame]
  ext i
  fin_cases i <;> simp [neutralVector,chargedVector]

lemma historyPenalty_neutral_retained (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (v : Link 4 n → Circle) : ∀j (c : NoiseIndex n j → Circle),
    historyPenalty n j ((fun l=>cartanHom (v l*b 0 l.2)),
      freeHistory n (circleFamily n b) j (fun i=>cartanHom (c i)))=
    historyPenalty n j ((fun l=>cartanHom (v l)),
      freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c i))) := by
  intro j
  induction j with
  | zero=>
    intro c
    change softPenalty (fun l=>cartanHom (v l*b 0 l.2))
      (finestField n 0 (freeHistory n (circleFamily n b) 0 (fun i=>cartanHom (c i))))=
      softPenalty (fun l=>cartanHom (v l))
        (finestField n 0 (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) 0 (fun i=>cartanHom (c i))))
    rw [finest_circle_field,finest_one_circle_field]
    exact softPenalty_cartan_twist_compatible v (finestCircle n 0 c) (b 0) (b 1) (hb 0)
  | succ j ih=>
    intro c
    change softPenalty
      (finestField n j (freeHistory n (circleFamily n b) j (fun i=>cartanHom (c (.inl i)))))
      (finestField n (j+1) (freeHistory n (circleFamily n b) (j+1) (fun i=>cartanHom (c i))))+
      historyPenalty n j ((fun l=>cartanHom (v l*b 0 l.2)),
        freeHistory n (circleFamily n b) j (fun i=>cartanHom (c (.inl i))))=_
    rw [ih,finest_circle_field,finest_circle_field]
    erw [softPenalty_cartan_twist_compatible
      (finestCircle n j (fun i=>c (.inl i))) (finestCircle n (j+1) c)
      (b (j+1)) (b (j+2)) (hb (j+1))]
    change _=softPenalty
      (finestField n j (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c (.inl i)))))
      (finestField n (j+1) (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) (j+1) (fun i=>cartanHom (c i))))+_
    rw [finest_one_circle_field,finest_one_circle_field]
    rfl

lemma historyAction_neutral_retained (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (α : ℝ) (v : Link 4 n → Circle) (c : NoiseIndex n j → Circle) :
    historyAction n j α ((fun l=>cartanHom (v l*b 0 l.2)),
      freeHistory n (circleFamily n b) j (fun i=>cartanHom (c i)))=
    historyAction n j α ((fun l=>cartanHom (v l)),
      freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c i))) := by
  simp only [historyAction,ContinuousMap.coe_mk,finest_action_neutral,
    historyPenalty_neutral_retained n b hb v]

lemma freeJointCost_neutral_background {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v : Link 4 n → ℝ) (a : NoiseIndex n j → ℝ) :
    freeJointCost n j α (circleFamily n b) (fun l=>neutralVector (v l)) (neutralNoise n j a)=
      freeJointCost n j α (fun k=>(1 : Field (scaleIndex n k)))
        (fun l=>neutralVector (v l)) (neutralNoise n j a) := by
  have hc (t : ℝ) : leftVariation (circleFamily n b 0) (fun l=>imaginary (neutralVector (v l))) t=
      fun l=>cartanHom (Circle.exp (t*v l)*b 0 l.2) := by
    funext l
    simp only [leftVariation,vectorL_imaginary,←neutralVector_smul,
      expChart_neutralVector,circleFamily,map_mul]
  have hc1 (t : ℝ) : leftVariation (1 : Field n) (fun l=>imaginary (neutralVector (v l))) t=
      fun l=>cartanHom (Circle.exp (t*v l)) := by
    funext l
    simp only [leftVariation,vectorL_imaginary,←neutralVector_smul,
      expChart_neutralVector,Pi.one_apply,mul_one]
  have he : (fun t : ℝ=>historyAction n j α
      (leftVariation (circleFamily n b 0) (fun l=>imaginary (neutralVector (v l))) t,
        freeRay n j (circleFamily n b) (neutralNoise n j a) t))=
      fun t=>historyAction n j α (leftVariation (1 : Field n) (fun l=>imaginary (neutralVector (v l))) t,
        freeRay n j (fun k=>(1 : Field (scaleIndex n k))) (neutralNoise n j a) t) := by
    funext t
    erw [hc t,hc1 t]
    simp only [freeRay,neutral_noise_exp]
    exact historyAction_neutral_retained n j b hb α (fun l=>Circle.exp (t*v l)) (fun i=>Circle.exp (t*a i))
  have hh := freeJointCost_hessian hα n j (circleFamily n b) (circleFamily_flat n b)
    (circleFamily_block n b hb) (fun l=>neutralVector (v l)) (neutralNoise n j a)
  rw [he] at hh
  exact hh.unique (freeJointCost_hessian hα n j (fun k=>(1 : Field (scaleIndex n k)))
    (fun k=>SU2WilsonAveragedLimit.action_one (scaleIndex n k))
    (fun k=>by funext l;simp [blockField]) (fun l=>neutralVector (v l)) (neutralNoise n j a))

private lemma neutral_schur_comparison (n j : ℕ) (α : ℝ)
    (B C : ∀k,Field (scaleIndex n k)) (v : Link 4 n → ℝ)
    (hsplit : ∀(r : NoiseIndex n j → ℝ) (z : NoiseIndex n j → ℂ),
      freeJointCost n j α B (fun l=>neutralVector (v l)) (neutralNoise n j r+chargedNoise n j z)=
      freeJointCost n j α B (fun l=>neutralVector (v l)) (neutralNoise n j r)+
        freeJointCost n j α B 0 (chargedNoise n j z))
    (hcost : ∀r : NoiseIndex n j → ℝ,
      freeJointCost n j α C (fun l=>neutralVector (v l)) (neutralNoise n j r)=
      freeJointCost n j α B (fun l=>neutralVector (v l)) (neutralNoise n j r)) :
    generatedQuadratic n j α (C 0) (fun l=>neutralVector (v l))≤
      generatedQuadratic n j α (B 0) (fun l=>neutralVector (v l)) := by
  unfold generatedQuadratic
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Mettapedia.Analysis.HilbertQuadraticElimination.lower_eliminated
  intro a
  obtain ⟨x,hx⟩ := rotateTangent_surjective n j (matchingFrames n B) a
  let r : NoiseIndex n j → ℝ := fun i=>(colorEquiv (x i)).1
  let z : NoiseIndex n j → ℂ := fun i=>(colorEquiv (x i)).2
  have hparts : x=neutralNoise n j r+chargedNoise n j z := by
    funext i
    exact (vector_color_split (x i)).symm
  have ht := Mettapedia.Analysis.HilbertQuadraticElimination.eliminated_le
    (noiseRows n j α (C 0)) (retainedRows n j α (C 0) (fun l=>neutralVector (v l)))
    (rotateTangent n (matchingFrames n C) j (neutralNoise n j r))
  rw [←rowL_split] at ht
  change _≤freeJointCost n j α C (fun l=>neutralVector (v l)) (neutralNoise n j r) at ht
  rw [hcost] at ht
  have hval : Mettapedia.Analysis.HilbertQuadraticElimination.eliminated
      (noiseRows n j α (C 0)) (retainedRows n j α (C 0) (fun l=>neutralVector (v l)))≤
      freeJointCost n j α B (fun l=>neutralVector (v l)) x := by
    rw [hparts,hsplit]
    exact ht.trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [←rowL_split]
  simpa only [freeJointCost,hx] using hval

lemma freeJointCost_neutral_split {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (v : Link 4 n → ℝ) (r : NoiseIndex n j → ℝ) (z : NoiseIndex n j → ℂ) :
    freeJointCost n j α (circleFamily n b) (fun l=>neutralVector (v l)) (neutralNoise n j r+chargedNoise n j z)=
      freeJointCost n j α (circleFamily n b) (fun l=>neutralVector (v l)) (neutralNoise n j r)+
        freeJointCost n j α (circleFamily n b) 0 (chargedNoise n j z) := by
  have hu2 : ∀k μ,(b (k+1) μ:ℂ)^2=(b k μ:ℂ) := by
    intro k μ
    simpa only [Circle.coe_pow] using congrArg (fun x : Circle=>(x:ℂ)) (hb k μ)
  have hz : (fun _ : Link 4 n=>chargedVector (0:ℂ))=0 := by funext l;exact chargedVector_zero
  have hh := freeJointCost_color_split hα n j (fun k μ=>(b k μ:ℂ))
    (fun k μ=>(b k μ).norm_coe) hu2 v (0 : Link 4 n→ℂ) r z
  rw [show circleFamily n b=cartanFamily n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) from rfl]
  simpa only [Pi.zero_apply,hz,add_zero] using hh

theorem generatedQuadratic_neutral_background {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (v : Link 4 n → ℝ) :
    generatedQuadratic n j α (circleFamily n b 0) (fun l=>neutralVector (v l))=
      generatedQuadratic n j α (1 : Field n) (fun l=>neutralVector (v l)) := by
  let B := circleFamily n b
  let C := circleFamily n (fun _ _=>1)
  have hc : ∀(_k : ℕ) (_μ : Fin 4),((1:Circle))^2=1 := by intros;simp
  have hcost (r : NoiseIndex n j → ℝ) :
      freeJointCost n j α B (fun l=>neutralVector (v l)) (neutralNoise n j r)=
        freeJointCost n j α C (fun l=>neutralVector (v l)) (neutralNoise n j r) :=
    (freeJointCost_neutral_background hα n j b hb v r).trans
      (freeJointCost_neutral_background hα n j (fun _ _=>1) hc v r).symm
  have he := le_antisymm
    (neutral_schur_comparison n j α C B v
      (freeJointCost_neutral_split hα n j (fun _ _=>1) hc v) hcost)
    (neutral_schur_comparison n j α B C v
      (freeJointCost_neutral_split hα n j b hb v) (fun r=>(hcost r).symm))
  have hC0 : C 0=(1 : Field n) := by funext l;exact cartanHom.map_one
  change generatedQuadratic n j α (B 0) (fun l=>neutralVector (v l))=_
  rw [he]
  erw [hC0]

theorem generatedQuadratic_neutral {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (v : Link 4 n → ℝ) :
    generatedQuadratic n j α (circleFamily n b 0) (fun l=>neutralVector (v l))=
      quadratic (generatedPrecision n α (fun _ _=>1) j
        (maxwellPrecision (scaleIndex n (j+1)) (fun _=>1))) (fun l=>(v l:ℂ))/2 := by
  rw [generatedQuadratic_neutral_background hα.le n j b hb v]
  have hg : gaugeAct (fun _ : Site 4 n=>cyclicFrame⁻¹) (1 : Field n)=1 := by
    funext l
    change cyclicFrame⁻¹*1*(cyclicFrame⁻¹)⁻¹=1
    group
  have hr : fieldRotation n (fun _=>cyclicFrame⁻¹) (fun l=>neutralVector (v l))=
      fun l=>chargedVector (v l:ℂ) := by
    funext l
    simp only [fieldRotation,inv_inv,adjoint_cyclicFrame_neutral]
  have hh := generatedQuadratic_gauge hα.le n j (fun _=>cyclicFrame⁻¹) (1 : Field n)
    (SU2WilsonAveragedLimit.action_one n) (fun l=>neutralVector (v l))
  rw [hg,hr] at hh
  rw [hh]
  have hc : ∀(_k : ℕ) (_μ : Fin 4),((1:Circle))^2=1 := by intros;simp
  have hp := generatedQuadratic_charged hα n j (fun _ _=>1) hc (fun l=>(v l:ℂ))
  have h0 : circleFamily n (fun _ _=>1) 0=(1 : Field n) := by funext l;exact cartanHom.map_one
  erw [h0] at hp
  simpa only [Circle.coe_one,one_pow] using hp

/-! ## Three-color decomposition of the complete current rows -/

lemma generatedQuadratic_parallelogram (n j : ℕ) (α : ℝ) (V : Field n)
    (A C : Link 4 n → Vector) :
    generatedQuadratic n j α V (A+C)+generatedQuadratic n j α V (A-C)=
      2*(generatedQuadratic n j α V A+generatedQuadratic n j α V C) := by
  change ‖(WilsonFlatGaussianSources.residualL (noiseRows n j α V)) (retainedRows n j α V (A+C))‖^2/2+
    ‖(WilsonFlatGaussianSources.residualL (noiseRows n j α V)) (retainedRows n j α V (A-C))‖^2/2=
    2*(‖(WilsonFlatGaussianSources.residualL (noiseRows n j α V)) (retainedRows n j α V A)‖^2/2+
      ‖(WilsonFlatGaussianSources.residualL (noiseRows n j α V)) (retainedRows n j α V C)‖^2/2)
  simp only [map_add,map_sub]
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

lemma generatedQuadratic_flip {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) (A : Link 4 n → Vector) :
    generatedQuadratic n j α (cartanFamily n u hu 0) A=
      generatedQuadratic n j α (cartanFamily n u hu 0) (fun l=>flipVector (A l)) := by
  have hfix : gaugeAct (fun _ : Site 4 n=>flipElement⁻¹) (cartanFamily n u hu 0)=cartanFamily n u hu 0 := by
    have hh := gaugeAct_inv_cancel (fun _ : Site 4 n=>flipElement) (cartanFamily n u hu 0)
    erw [gauge_cartanFamily_flip n u hu 0] at hh
    exact hh
  have hh := generatedQuadratic_gauge hα n j (fun _ : Site 4 n=>flipElement⁻¹)
    (cartanFamily n u hu 0) (cartanFamily_flat n u hu 0) A
  erw [hfix] at hh
  have hr : fieldRotation n (fun _=>flipElement⁻¹) A=(fun l=>flipVector (A l)) := by
    funext l
    simp only [fieldRotation,inv_inv,adjoint_flipElement]
  rw [hr] at hh
  exact hh

lemma generatedQuadratic_color_split {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (v : Link 4 n → ℝ) (w : Link 4 n → ℂ) :
    generatedQuadratic n j α (circleFamily n b 0)
      ((fun l=>neutralVector (v l))+(fun l=>chargedVector (w l)))=
      generatedQuadratic n j α (circleFamily n b 0) (fun l=>neutralVector (v l))+
        generatedQuadratic n j α (circleFamily n b 0) (fun l=>chargedVector (w l)) := by
  rw [show circleFamily n b=cartanFamily n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) from rfl]
  have hp := generatedQuadratic_parallelogram n j α
    (cartanFamily n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) 0)
    (fun l=>neutralVector (v l)) (fun l=>chargedVector (w l))
  have hf := generatedQuadratic_flip hα n j (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe)
    ((fun l=>neutralVector (v l))+(fun l=>chargedVector (w l)))
  have he : (fun l=>flipVector (((fun l=>neutralVector (v l))+(fun l=>chargedVector (w l))) l))=
      (fun l=>neutralVector (v l))-(fun l=>chargedVector (w l)) := by
    funext l
    exact flip_neutral_add_charged (v l) (w l)
  rw [he] at hf
  linarith only [hp,hf]

lemma generated_root_prior {α : ℝ} (hα : 0≤α) (n j : ℕ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (a : Tangent n) :
    generatedQuadratic (doubleIndex n) j α (referenceLift (B 0))
      (WilsonFlatGaussianSources.rootVectorL n (rotateTangent n (matchingFrames n B) 0 a))=
      generatedQuadratic (doubleIndex n) j α (B 1) (WilsonFlatGaussianSources.rootVectorL n a) := by
  have hf : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift (B 0))=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift]
    exact mul_eq_zero_of_right 4 (hflat 0)
  have hframe : gaugeAct (matchingFrames n B 1) (referenceLift (B 0))=B 1 :=
    matchingFrames_reference n B hflat hblock 1
  have hh := generatedQuadratic_gauge hα (doubleIndex n) j (matchingFrames n B 1) (referenceLift (B 0)) hf
    (WilsonFlatGaussianSources.rootVectorL n a)
  rw [hframe,←rootVectorL_rotate_family n (matchingFrames n B)] at hh
  exact hh.symm

lemma rootVectorL_neutral (n : ℕ) (a : RootIndex n → ℝ) :
    WilsonFlatGaussianSources.rootVectorL n (neutralNoise n 0 a)=
      fun e=>neutralVector (extendFree n a e) := by
  funext e
  change vectorL (extendFree n (fun i=>imaginary (neutralVector (a i))) e)=neutralVector (extendFree n a e)
  rw [←extendFree_map n vectorL (map_zero _)]
  simp only [vectorL_imaginary]
  apply extendFree_map n neutralVector
  ext k
  fin_cases k <;> rfl

lemma generated_root_prior_color_split {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (r : RootIndex n → ℝ) (z : RootIndex n → ℂ) :
    generatedQuadratic (doubleIndex n) j α (referenceLift (circleFamily n b 0))
      (WilsonFlatGaussianSources.rootVectorL n (rotateTangent n (matchingFrames n (circleFamily n b)) 0
        (neutralNoise n 0 r+chargedNoise n 0 z)))=
    generatedQuadratic (doubleIndex n) j α (referenceLift (circleFamily n b 0))
      (WilsonFlatGaussianSources.rootVectorL n (rotateTangent n (matchingFrames n (circleFamily n b)) 0
        (neutralNoise n 0 r)))+
    generatedQuadratic (doubleIndex n) j α (referenceLift (circleFamily n b 0))
      (WilsonFlatGaussianSources.rootVectorL n (rotateTangent n (matchingFrames n (circleFamily n b)) 0
        (chargedNoise n 0 z))) := by
  simp_rw [generated_root_prior hα n j (circleFamily n b) (circleFamily_flat n b) (circleFamily_block n b hb)]
  rw [map_add,rootVectorL_neutral,rootVectorL_charged]
  exact generatedQuadratic_color_split hα (doubleIndex n) j (fun k μ=>b (k+1) μ)
    (extendFree n r) (extendL n z)

lemma rootMean_mass (n : ℕ) (B : ∀k,Field (scaleIndex n k))
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (B 0)=0) (a : Tangent n) :
    countingMass (rootBlockL n (B 0) (rotateTangent n (matchingFrames n B) 0 a))=
      freeJointCost n 0 1 B 0 a-freeJointCost n 0 0 B 0 a := by
  have hh := freeJointCost_penalty_difference n B hB 0 a
  have hz : (fun l : Link 4 n=>imaginary ((0 : Link 4 n→Vector) l))=0 := by funext l;exact map_zero _
  rw [hz,zero_sub] at hh
  simpa only [countingMass,Pi.neg_apply,norm_neg] using hh.symm

lemma rootMean_mass_color_split (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (r : RootIndex n → ℝ) (z : RootIndex n → ℂ) :
    countingMass (rootBlockL n (circleFamily n b 0) (rotateTangent n (matchingFrames n (circleFamily n b)) 0
      (neutralNoise n 0 r+chargedNoise n 0 z)))=
    countingMass (rootBlockL n (circleFamily n b 0) (rotateTangent n (matchingFrames n (circleFamily n b)) 0
      (neutralNoise n 0 r)))+
    countingMass (rootBlockL n (circleFamily n b 0) (rotateTangent n (matchingFrames n (circleFamily n b)) 0
      (chargedNoise n 0 z))) := by
  have hN : (fun _ : Link 4 n=>neutralVector (0:ℝ))=0 := by ext l k;fin_cases k <;> rfl
  have hC : (fun _ : Link 4 n=>chargedVector (0:ℂ))=0 := by funext l;exact chargedVector_zero
  have hu2 : ∀k μ,(b (k+1) μ:ℂ)^2=(b k μ:ℂ) := by
    intro k μ
    simpa only [Circle.coe_pow] using congrArg (fun x : Circle=>(x:ℂ)) (hb k μ)
  have h1 := freeJointCost_color_split (by norm_num : (0:ℝ)≤1) n 0
    (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) hu2 0 0 r z
  have h0 := freeJointCost_color_split (by norm_num : (0:ℝ)≤0) n 0
    (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) hu2 0 0 r z
  simp only [Pi.zero_apply,hN,hC,zero_add] at h1 h0
  simp_rw [rootMean_mass n (circleFamily n b) (circleFamily_flat n b 0)]
  rw [show circleFamily n b=cartanFamily n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) from rfl]
  linarith only [h1,h0]

theorem currentRows_color_split {α δ : ℝ} (hα : 0≤α) (hδ : 0≤δ) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (r : RootIndex n → ℝ) (z : RootIndex n → ℂ) :
    ‖WilsonFlatGaussianSources.currentRows n j α δ (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (neutralNoise n 0 r+chargedNoise n 0 z))‖^2=
    ‖WilsonFlatGaussianSources.currentRows n j α δ (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (neutralNoise n 0 r))‖^2+
    ‖WilsonFlatGaussianSources.currentRows n j α δ (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (chargedNoise n 0 z))‖^2 := by
  simp_rw [WilsonFlatGaussianSources.currentRows_norm hδ]
  rw [generated_root_prior_color_split hα n j b hb,rootMean_mass_color_split n b hb]
  ring

private lemma circleFamily_one (n : ℕ) :
    circleFamily n (fun _ _=>1)=(fun k=>(1 : Field (scaleIndex n k))) := by
  funext k l
  exact cartanHom.map_one

lemma freeJointCost_neutral_identity_charged {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (v : Link 4 n → ℝ) (r : NoiseIndex n j → ℝ) :
    freeJointCost n j α (fun k=>(1 : Field (scaleIndex n k))) (fun l=>neutralVector (v l)) (neutralNoise n j r)=
      freeJointCost n j α (fun k=>(1 : Field (scaleIndex n k)))
        (fun l=>chargedVector (v l:ℂ)) (chargedNoise n j (fun i=>(r i:ℂ))) := by
  have hB : ∀k,gaugeAct (fun _ : Site 4 (scaleIndex n k)=>cyclicFrame) (1 : Field (scaleIndex n k))=1 := by
    intro k
    funext l
    change cyclicFrame*1*cyclicFrame⁻¹=1
    group
  have hh := freeJointCost_adjoint hα n j (fun k=>(1 : Field (scaleIndex n k)))
    (fun k=>SU2WilsonAveragedLimit.action_one (scaleIndex n k))
    (fun k=>by funext l;simp [blockField]) cyclicFrame hB (fun l=>neutralVector (v l)) (neutralNoise n j r)
  have hv : (fun l=>adjointEquiv cyclicFrame (neutralVector (v l)))=(fun l=>chargedVector (v l:ℂ)) := by
    funext l
    exact adjoint_cyclicFrame_neutral (v l)
  have hr : (fun i=>adjointEquiv cyclicFrame (neutralNoise n j r i))=chargedNoise n j (fun i=>(r i:ℂ)) := by
    funext i
    exact adjoint_cyclicFrame_neutral (r i)
  rw [hv,hr] at hh
  exact hh.symm

lemma rootMean_mass_charged (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : RootIndex n → ℂ) :
    countingMass (rootBlockL n (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (chargedNoise n 0 a)))=
      MaxwellAveragedBackgroundSoft.mass
        (MaxwellAveragedBackground.block (fun μ=>(b 1 μ:ℂ)^2) (extendL n a)) := by
  have hu2 : ∀k μ,(b (k+1) μ:ℂ)^2=(b k μ:ℂ) := by
    intro k μ
    simpa only [Circle.coe_pow] using congrArg (fun x : Circle=>(x:ℂ)) (hb k μ)
  have hh := charged_mismatch_mass n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) hu2 0 a
  have hz : (fun l : Link 4 n=>imaginary (chargedVector ((0 : Link 4 n→ℂ) l)))=0 := by
    funext l
    rw [Pi.zero_apply,chargedVector_zero,map_zero]
    rfl
  rw [hz,zero_sub] at hh
  rw [show circleFamily n b=cartanFamily n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) from rfl]
  simpa only [countingMass,MaxwellAveragedBackgroundSoft.mass,zero_sub,Pi.neg_apply,norm_neg] using hh

lemma rootMean_mass_neutral (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (r : RootIndex n → ℝ) :
    countingMass (rootBlockL n (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (neutralNoise n 0 r)))=
      MaxwellAveragedBackgroundSoft.mass
        (MaxwellAveragedBackground.block (fun _=>1) (extendL n (fun i=>(r i:ℂ)))) := by
  rw [rootMean_mass n (circleFamily n b) (circleFamily_flat n b 0)]
  have hN : (fun _ : Link 4 n=>neutralVector (0:ℝ))=0 := by ext l k;fin_cases k <;> rfl
  have hC : (fun _ : Link 4 n=>chargedVector (0:ℂ))=0 := by funext l;exact chargedVector_zero
  have h1 := freeJointCost_neutral_background (by norm_num : (0:ℝ)≤1) n 0 b hb 0 r
  have h0 := freeJointCost_neutral_background (by norm_num : (0:ℝ)≤0) n 0 b hb 0 r
  simp only [Pi.zero_apply,hN] at h1 h0
  rw [h1,h0]
  have hc1 := freeJointCost_neutral_identity_charged (by norm_num : (0:ℝ)≤1) n 0 0 r
  have hc0 := freeJointCost_neutral_identity_charged (by norm_num : (0:ℝ)≤0) n 0 0 r
  simp only [Pi.zero_apply,hN,Complex.ofReal_zero,hC] at hc1 hc0
  rw [hc1,hc0,←circleFamily_one n]
  rw [←rootMean_mass n (circleFamily n (fun _ _=>1)) (circleFamily_flat n (fun _ _=>1) 0)]
  have hc : ∀(_k : ℕ) (_μ : Fin 4),(1:Circle)^2=1 := by intros;simp
  have hh := rootMean_mass_charged n (fun _ _=>1) hc (fun i=>(r i:ℂ))
  simp only [Circle.coe_one,one_pow] at hh
  exact hh

theorem currentRows_neutral {α δ : ℝ} (hα : 0<α) (hδ : 0≤δ) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (r : RootIndex n → ℝ) :
    ‖WilsonFlatGaussianSources.currentRows n j α δ (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (neutralNoise n 0 r))‖^2=
      quadratic (conditionalPrecision n δ (fun _=>1)
        (generatedPrecision (doubleIndex n) α (fun _ _=>1) j
          (maxwellPrecision (scaleIndex (doubleIndex n) (j+1)) (fun _=>1)))) (fun i=>(r i:ℂ)) := by
  have hbs : ∀k μ,(b (k+1+1) μ)^2=b (k+1) μ := fun k μ=>hb (k+1) μ
  have hp := generatedQuadratic_neutral hα (doubleIndex n) j (fun k μ=>b (k+1) μ) hbs (extendFree n r)
  rw [WilsonFlatGaussianSources.currentRows_norm hδ,
    generated_root_prior hα.le n j (circleFamily n b) (circleFamily_flat n b) (circleFamily_block n b hb),
    rootVectorL_neutral,rootMean_mass_neutral n b hb,conditionalPrecision_quadratic]
  erw [hp]
  have he : (fun e : Link 4 (doubleIndex n)=>((extendFree n r e:ℝ):ℂ))=extendL n (fun i=>(r i:ℂ)) := by
    funext e
    exact (SU2WilsonAveragedConditionalLocality.extendL_realEmbed n r e).symm
  rw [he]
  ring

theorem currentRows_neutral_same {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (r : RootIndex n → ℝ) :
    ‖WilsonFlatGaussianSources.currentRows n j α α (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (neutralNoise n 0 r))‖^2=
      quadratic (generatedConditional n j α (fun _ _=>1)) (fun i=>(r i:ℂ)) := by
  simpa only [generatedConditional,Circle.coe_one,one_pow] using currentRows_neutral hα hα.le n j b hb r

theorem currentRows_color_decomposition {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (r : RootIndex n → ℝ) (z : RootIndex n → ℂ) :
    ‖WilsonFlatGaussianSources.currentRows n j α α (circleFamily n b 0)
      (rotateTangent n (matchingFrames n (circleFamily n b)) 0 (fun i=>joinColor (r i) (z i)))‖^2=
      quadratic (generatedConditional n j α (fun _ _=>1)) (fun i=>(r i:ℂ))+
        quadratic (generatedConditional n j α b) z := by
  have he : (fun i=>joinColor (r i) (z i))=neutralNoise n 0 r+chargedNoise n 0 z := by
    funext i
    exact joinColor_eq (r i) (z i)
  erw [he]
  exact (currentRows_color_split hα.le hα.le n j b hb r z).trans
    (congrArg₂ (fun x y : ℝ => x + y) (currentRows_neutral_same hα n j b hb r)
      (currentRows_charged_same hα n j b hb z))


/-! ## Local color coordinates and exact Gaussian normalization -/

open Mettapedia.ProbabilityTheory.GaussianMatrixIntegral
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open SU2WilsonAveragedConditionalLocality

/-- Actual current tangent coordinates, with independent Cartan colors. -/
def cartanCoordinates (n : ℕ) (b : ℕ → Fin 4 → Circle) :
    Tangent n ≃ᵐ (RootIndex n → ℝ) × (RootIndex n → ℂ) :=
  (MeasurableEquiv.piCongrRight (fun i=>
    (adjointEquiv ((noiseFrames n (matchingFrames n (circleFamily n b)) 0 i)⁻¹)).toMeasurableEquiv)).symm.trans
    ((MeasurableEquiv.piCongrRight (fun _ : RootIndex n=>colorEquiv)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℂ (RootIndex n)))

lemma cartanCoordinates_symm (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (p : (RootIndex n → ℝ) × (RootIndex n → ℂ)) :
    (cartanCoordinates n b).symm p=
      rotateTangent n (matchingFrames n (circleFamily n b)) 0 (fun i=>joinColor (p.1 i) (p.2 i)) := by
  funext i
  change adjointEquiv _ (colorEquiv.symm (p.1 i,p.2 i))=_
  rw [colorEquiv_symm]
  rfl

lemma measurePreserving_cartanCoordinates (n : ℕ) (b : ℕ → Fin 4 → Circle) :
    MeasurePreserving (cartanCoordinates n b) volume volume := by
  have hr : MeasurePreserving
      (MeasurableEquiv.piCongrRight (fun i=>
        (adjointEquiv ((noiseFrames n (matchingFrames n (circleFamily n b)) 0 i)⁻¹)).toMeasurableEquiv))
      volume volume :=
    measurePreserving_pi (fun _ : RootIndex n=>(volume : Measure Vector)) (fun _=>volume)
      (fun _=>(adjointEquiv _).measurePreserving)
  exact ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℂ (RootIndex n)).comp
    (measurePreserving_pi (fun _ : RootIndex n=>(volume : Measure Vector)) (fun _=>volume)
      (fun _=>measurePreserving_colorEquiv))).comp hr.symm

private lemma joinColor_norm_sq (r : ℝ) (z : ℂ) : ‖joinColor r z‖^2=r^2+‖z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Complex.sq_norm]
  simp [joinColor,Fin.sum_univ_succ,Complex.normSq_apply]
  ring

lemma cartanCoordinates_inverse_norm_sq (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (p : (RootIndex n → ℝ) × (RootIndex n → ℂ)) (i : RootIndex n) :
    ‖((cartanCoordinates n b).symm p) i‖^2=(p.1 i)^2+‖p.2 i‖^2 := by
  rw [cartanCoordinates_symm,rotateTangent_norm,joinColor_norm_sq]

lemma cartanCoordinates_norm_sq (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (a : Tangent n) (i : RootIndex n) :
    ((cartanCoordinates n b a).1 i)^2+‖(cartanCoordinates n b a).2 i‖^2=‖a i‖^2 := by
  have hh := cartanCoordinates_inverse_norm_sq n b (cartanCoordinates n b a) i
  rw [MeasurableEquiv.symm_apply_apply] at hh
  exact hh.symm

/-- Every spatially weighted squared mass is unchanged by the local color coordinates. -/
lemma cartanCoordinates_weighted_mass (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (w : RootIndex n → ℝ) (a : Tangent n) :
    (∑i,w i*(((cartanCoordinates n b a).1 i)^2+‖(cartanCoordinates n b a).2 i‖^2))=
      ∑i,w i*‖a i‖^2 := by
  simp_rw [cartanCoordinates_norm_sq]

private lemma density_real_matrix_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (β : ℝ) (z : ι → ℂ) :
    density (β • H) z=Real.exp (-β*quadratic H z/2) := by
  simp only [Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.density,quadratic,Matrix.smul_mulVec,dotProduct_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  congr 1
  ring

lemma currentRows_density_split {α : ℝ} (hα : 0<α) (n j : ℕ) (β : ℝ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (p : (RootIndex n → ℝ) × (RootIndex n → ℂ)) :
    Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α α (circleFamily n b 0)
      ((cartanCoordinates n b).symm p)‖^2/2)=
      realDensity (β • generatedConditional n j α (fun _ _=>1)) p.1*
        density (β • generatedConditional n j α b) p.2 := by
  rw [cartanCoordinates_symm,currentRows_color_decomposition hα n j b hb,
    realDensity,density_real_matrix_smul,density_real_matrix_smul,←Real.exp_add]
  change Real.exp _=Real.exp (-β*quadratic _ (fun i=>(p.1 i:ℂ))/2 + -β*quadratic _ p.2/2)
  congr 1
  ring

lemma currentRows_partition_split {α : ℝ} (hα : 0<α) (n j : ℕ) (β : ℝ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    (∫a : Tangent n,Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α α (circleFamily n b 0) a‖^2/2))=
      realPartition (β • generatedConditional n j α (fun _ _=>1))*
        partition (β • generatedConditional n j α b) := by
  rw [←(measurePreserving_cartanCoordinates n b).symm.integral_comp'
    (fun a : Tangent n=>Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α α (circleFamily n b 0) a‖^2/2))]
  simp_rw [currentRows_density_split hα n j β b hb]
  exact integral_prod_mul _ _

/-- The actual full current Gaussian, normalized by its own tangent integral. -/
def currentGaussianLaw (n j : ℕ) (α δ β : ℝ) (V : Field n) : Measure (Tangent n) :=
  (ENNReal.ofReal (∫a : Tangent n,Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2)))⁻¹ •
    volume.withDensity (fun a=>ENNReal.ofReal (Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2)))

theorem currentGaussianLaw_cartan (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    MeasurePreserving (cartanCoordinates n b) (currentGaussianLaw n j 4 4 β (circleFamily n b 0))
      (conditionalColorGaussianLaw n j β b) := by
  have hraw : MeasurePreserving (cartanCoordinates n b)
      (volume.withDensity (fun a : Tangent n=>ENNReal.ofReal
        (Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j 4 4 (circleFamily n b 0) a‖^2/2))))
      ((realRawMeasure (β • generatedConditional n j 4 (fun _ _=>1))).prod
        (rawMeasure (β • generatedConditional n j 4 b))) := by
    refine ⟨(cartanCoordinates n b).measurable,?_⟩
    apply Measure.ext_of_lintegral
    intro f hf
    erw [lintegral_map hf (cartanCoordinates n b).measurable,
      lintegral_withDensity_eq_lintegral_mul _
        ((continuous_currentRows_density n j 4 4 β _).measurable.ennreal_ofReal)
        (hf.comp (cartanCoordinates n b).measurable)]
    erw [←(measurePreserving_cartanCoordinates n b).symm.lintegral_comp
      (f:=fun a : Tangent n=>ENNReal.ofReal
        (Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j 4 4 (circleFamily n b 0) a‖^2/2))*f (cartanCoordinates n b a))
      (by fun_prop)]
    simp only [MeasurableEquiv.apply_symm_apply]
    simp_rw [currentRows_density_split (by norm_num : (0:ℝ)<4) n j β b hb,
      ENNReal.ofReal_mul (show 0≤realDensity (β • generatedConditional n j 4 (fun _ _=>1)) _ from Real.exp_nonneg _)]
    rw [realRawMeasure,rawMeasure,prod_withDensity
      ((measurable_realDensity _).ennreal_ofReal) (by unfold Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.density;fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (by unfold Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.density;fun_prop) hf]
    rfl
  let : SigmaFinite (realRawMeasure (β • generatedConditional n j 4 (fun _ _=>1))) := by
    unfold realRawMeasure;infer_instance
  let : SigmaFinite (rawMeasure (β • generatedConditional n j 4 b)) := by
    unfold rawMeasure;infer_instance
  have hp := realPartition_pos (β • generatedConditional n j 4 (fun _ _=>1))
    ((generatedConditional_posDef (by norm_num) n j (fun _ _=>1) (by intros;simp)).smul hβ)
    (real_entries_real_smul _ (generatedConditional_identity_real n j) β)
  refine ⟨(cartanCoordinates n b).measurable,?_⟩
  simp only [currentGaussianLaw,conditionalColorGaussianLaw,conditionalNeutralGaussianLaw,
    conditionalGaussianLaw,realLaw,law]
  rw [Measure.map_smul (hf := (cartanCoordinates n b).measurable.aemeasurable),hraw.map_eq,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    currentRows_partition_split (by norm_num : (0:ℝ)<4) n j β b hb,
    ENNReal.ofReal_mul hp.le,ENNReal.mul_inv] <;> simp


/-! ## Every flat background and transported spatial covariance -/

private def gaugeCoordinates (n : ℕ) (g : Site 4 n → SU2) : Tangent n ≃ᵐ Tangent n :=
  MeasurableEquiv.piCongrRight (fun i=>
    (adjointEquiv ((noiseFrames n (ancestorFrame n g) 0 i)⁻¹)).toMeasurableEquiv)

private lemma measurePreserving_gaugeCoordinates (n : ℕ) (g : Site 4 n → SU2) :
    MeasurePreserving (gaugeCoordinates n g) volume volume :=
  measurePreserving_pi (fun _ : RootIndex n=>(volume : Measure Vector)) (fun _=>volume)
    (fun _=>(adjointEquiv _).measurePreserving)

private lemma gaugeCoordinates_norm (n : ℕ) (g : Site 4 n → SU2) (a : Tangent n) (i : RootIndex n) :
    ‖gaugeCoordinates n g a i‖=‖a i‖ := (adjointEquiv _).norm_map _

private lemma gaugeCoordinates_symm_norm (n : ℕ) (g : Site 4 n → SU2) (a : Tangent n) (i : RootIndex n) :
    ‖(gaugeCoordinates n g).symm a i‖=‖a i‖ := by
  have hh := gaugeCoordinates_norm n g ((gaugeCoordinates n g).symm a) i
  rw [MeasurableEquiv.apply_symm_apply] at hh
  exact hh.symm

theorem currentGaussianLaw_gauge {α δ : ℝ} (hα : 0≤α) (hδ : 0≤δ) (n j : ℕ)
    (g : Site 4 n → SU2) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (β : ℝ) :
    MeasurePreserving (rotateTangent n (ancestorFrame n g) 0)
      (currentGaussianLaw n j α δ β (gaugeAct g V)) (currentGaussianLaw n j α δ β V) := by
  let w0 : Tangent n → ℝ:=fun a=>Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2)
  let w1 : Tangent n → ℝ:=fun a=>Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ (gaugeAct g V) a‖^2/2)
  have h0 : Measurable w0 := (continuous_currentRows_density n j α δ β V).measurable
  have h1 : Measurable w1 := (continuous_currentRows_density n j α δ β _).measurable
  have hw (a : Tangent n) : w1 a=w0 (gaugeCoordinates n g a) := by
    change Real.exp _=Real.exp _
    rw [currentRows_norm_gauge hα hδ n j g V hV]
    rfl
  have hraw : MeasurePreserving (gaugeCoordinates n g)
      (volume.withDensity (fun a=>ENNReal.ofReal (w1 a)))
      (volume.withDensity (fun a=>ENNReal.ofReal (w0 a))) := by
    refine ⟨(gaugeCoordinates n g).measurable,?_⟩
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf (gaugeCoordinates n g).measurable]
    rw [lintegral_withDensity_eq_lintegral_mul volume
      (f:=fun a=>ENNReal.ofReal (w1 a)) (g:=fun a=>f (gaugeCoordinates n g a))
      h1.ennreal_ofReal (hf.comp (gaugeCoordinates n g).measurable),
      lintegral_withDensity_eq_lintegral_mul volume
      (f:=fun a=>ENNReal.ofReal (w0 a)) (g:=f) h0.ennreal_ofReal hf]
    simp_rw [hw]
    exact (measurePreserving_gaugeCoordinates n g).lintegral_comp
      (f:=fun a=>ENNReal.ofReal (w0 a)*f a) (by fun_prop)
  have hz : (∫a,w1 a)=(∫a,w0 a) := by
    calc
      _=∫a,w0 (gaugeCoordinates n g a) :=integral_congr_ae (ae_of_all _ hw)
      _=_:=(measurePreserving_gaugeCoordinates n g).integral_comp' w0
  change MeasurePreserving (gaugeCoordinates n g) _ _
  refine ⟨(gaugeCoordinates n g).measurable,?_⟩
  change ((ENNReal.ofReal (∫a,w1 a))⁻¹ • volume.withDensity (fun a=>ENNReal.ofReal (w1 a))).map
    (gaugeCoordinates n g)=(ENNReal.ofReal (∫a,w0 a))⁻¹ • volume.withDensity (fun a=>ENNReal.ofReal (w0 a))
  rw [Measure.map_smul (hf := (gaugeCoordinates n g).measurable.aemeasurable),hraw.map_eq,hz]

theorem currentGaussianLaw_isProbability {α δ β : ℝ} (hα : 4≤α) (hδ : 4≤δ) (hβ : 0<β)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    IsProbabilityMeasure (currentGaussianLaw n j α δ β V) := by
  have hp := currentRows_partition_pos hα hδ hβ n j V hV
  have hi := integrable_currentRows_density hα hδ hβ n j V hV
  constructor
  rw [currentGaussianLaw,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,smul_eq_mul,
    ←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _=>Real.exp_nonneg _))]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top

/-- One fixed local color map transports the actual full current law at every depth and positive coupling. -/
theorem exists_currentGaussianLaw_cartan (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∃θ : Fin 4 → ℝ, (∀μ,|θ μ|≤Real.pi/(n+3 : ℝ)) ∧
    ∃e : Tangent n ≃ᵐ (RootIndex n → ℝ) × (RootIndex n → ℂ),
      (∀(a : Tangent n) (i : RootIndex n),(e a).1 i ^2+‖(e a).2 i‖^2=‖a i‖^2) ∧
      ∀j (β : ℝ),0<β → MeasurePreserving e (currentGaussianLaw n j 4 4 β V)
        (conditionalColorGaussianLaw n j β (circleRoots θ)) := by
  obtain ⟨g,θ,hθ,hg⟩ := SU2FlatGauge.exists_gauge_cartan_of_zero_action n V hV
  have hc : gaugeAct g V=circleFamily n (circleRoots θ) 0 := by
    rw [hg]
    funext l
    simp [SU2WilsonAveragedSeams.constantField,circleFamily,circleRoots]
  let e := (gaugeCoordinates n g).symm.trans (cartanCoordinates n (circleRoots θ))
  refine ⟨θ,hθ,e,?_,?_⟩
  · intro a i
    change ((cartanCoordinates n (circleRoots θ) ((gaugeCoordinates n g).symm a)).1 i)^2+
      ‖(cartanCoordinates n (circleRoots θ) ((gaugeCoordinates n g).symm a)).2 i‖^2=‖a i‖^2
    rw [cartanCoordinates_norm_sq,gaugeCoordinates_symm_norm]
  intro j β hβ
  have hm : MeasurePreserving (gaugeCoordinates n g)
      (currentGaussianLaw n j 4 4 β (gaugeAct g V)) (currentGaussianLaw n j 4 4 β V) :=
    currentGaussianLaw_gauge (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤4) n j g V hV β
  have hn : MeasurePreserving (gaugeCoordinates n g).symm
      (currentGaussianLaw n j 4 4 β V) (currentGaussianLaw n j 4 4 β (gaugeAct g V)) :=hm.symm
  refine ⟨e.measurable,?_⟩
  change (currentGaussianLaw n j 4 4 β V).map
    ((cartanCoordinates n (circleRoots θ)) ∘ (gaugeCoordinates n g).symm)=_
  rw [←Measure.map_map (cartanCoordinates n (circleRoots θ)).measurable
    (gaugeCoordinates n g).symm.measurable,hn.map_eq]
  erw [hc]
  exact (currentGaussianLaw_cartan n j hβ (circleRoots θ) (circleRoots_square θ)).map_eq

open _root_.ProbabilityTheory SU2WilsonAveragedResolvent

/-- Spatial covariance of the exact transported quadratic curvature marks under the actual current law. -/
theorem currentGaussian_curvature_energy_decay (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (p q : Plaquette 4 (doubleIndex n)) :
    ‖covariance
      (conditionalColorGaussianCurvatureEnergy n j β b p ∘ cartanCoordinates n b)
      (conditionalColorGaussianCurvatureEnergy n j β b q ∘ cartanCoordinates n b)
      (currentGaussianLaw n j 4 4 β (circleFamily n b 0))‖≤
      (3/2:ℝ)*((32/uniformConditionalRate 4)*
        Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0))
          (projectLink n 1 (q.1,0))-4)))^2 := by
  rw [←covariance_map_equiv,
    (currentGaussianLaw_cartan n j hβ b hb).map_eq]
  exact conditionalColorGaussian_curvature_energy_decay n j hβ b hb p q

/-- At every flat retained field, the same transported-law choice works at all depths and couplings. -/
theorem exists_currentGaussian_curvature_energy_decay (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∃θ : Fin 4 → ℝ, (∀μ,|θ μ|≤Real.pi/(n+3 : ℝ)) ∧
    ∃e : Tangent n ≃ᵐ (RootIndex n → ℝ) × (RootIndex n → ℂ),
      (∀(a : Tangent n) (i : RootIndex n),(e a).1 i ^2+‖(e a).2 i‖^2=‖a i‖^2) ∧
      ∀j (β : ℝ),0<β →
      MeasurePreserving e (currentGaussianLaw n j 4 4 β V)
        (conditionalColorGaussianLaw n j β (circleRoots θ)) ∧
      ∀p q : Plaquette 4 (doubleIndex n),
      ‖covariance
        (conditionalColorGaussianCurvatureEnergy n j β (circleRoots θ) p ∘ e)
        (conditionalColorGaussianCurvatureEnergy n j β (circleRoots θ) q ∘ e)
        (currentGaussianLaw n j 4 4 β V)‖≤
        (3/2:ℝ)*((32/uniformConditionalRate 4)*
          Real.exp (-conditionalInverseRate*(dist (projectLink n 1 (p.1,0))
            (projectLink n 1 (q.1,0))-4)))^2 := by
  obtain ⟨θ,hθ,e,hlocal,he⟩ := exists_currentGaussianLaw_cartan n V hV
  refine ⟨θ,hθ,e,hlocal,?_⟩
  intro j β hβ
  refine ⟨he j β hβ,?_⟩
  intro p q
  rw [←covariance_map_equiv,(he j β hβ).map_eq]
  exact conditionalColorGaussian_curvature_energy_decay n j hβ (circleRoots θ) (circleRoots_square θ) p q

end Mettapedia.QuantumTheory.YangMills.SU2FlatGaussianSchur
