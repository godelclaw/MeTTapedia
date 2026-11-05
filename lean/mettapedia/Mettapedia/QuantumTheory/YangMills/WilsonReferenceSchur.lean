/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceInverse

/-!
# Exact Schur elimination of the positive integer reference

The original cost is the full fine integer quadratic plus four times the
squared mismatch of the actual averaged block derivative. Translation by
the odd-link coarse lift removes that mismatch exactly. Completing the
square gives its attained minimum as lifted energy minus the curvature
source paired with the actual conditional inverse. The same minimum is
attained in the three physical SU(2) tangent directions: imaginary-part
projection commutes with the full path filters and the conditional inverse.
The displayed cost is twice the quadratic action with the Wilson `1/2`
normalization; no normalization is changed by the translation.

The inverse replacement error is relative to coarse covariant curl energy.
Flat physical matching alone does not identify a full six-plane curvature
completion at curved backgrounds. The nonlinear action's contacts, signed
score variance and sourced regional normalization remain separate terms.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames WilsonBlockGauge
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonKineticWindingOperators
open WilsonConditionalInverse WilsonCurlGram WilsonReferenceTangentLift WilsonReferenceSoftBlock
open Mettapedia.Analysis.PositiveOperatorLowerBound

open SU2WilsonAveragedCartanJets WilsonFlatKineticComparison SU2WilsonAveragedFourier SU2WilsonAveragedAlias
abbrev FineHilbert (n : ℕ) := PiLp 2 (fun _ : Link 4 n => ℍ[ℝ])

def fineGramHilbert {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (f : FineHilbert n) : FineHilbert n :=
  WithLp.toLp 2 (fun e=>positiveFine j U (fun μ x=>f (x,μ)) e.2 e.1)

lemma fineGramHilbert_pairing {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (f g : FineHilbert n) :
    ⟪f,fineGramHilbert j U g⟫_ℝ=∑μ : Fin 4,pairing (fun x=>f (x,μ))
      (positiveFine j U (fun μ x=>g (x,μ)) μ) := by
  simp only [PiLp.inner_apply,fineGramHilbert,Fintype.sum_prod_type,pairing]
  rw [sum_comm]

lemma fineGramHilbert_symmetric {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (f g : FineHilbert n) :
    ⟪f,fineGramHilbert j U g⟫_ℝ=⟪g,fineGramHilbert j U f⟫_ℝ := by
  rw [fineGramHilbert_pairing,fineGramHilbert_pairing,positiveFine_pairing,positiveFine_pairing]
  apply sum_congr rfl
  intro p _
  rw [pairing_comm (WilsonCurlPrincipal.curl U (fun μ x=>f (x,μ)) p),
    pairing_comm (integerFilter _ _ (WilsonCurlPrincipal.curl U (fun μ x=>f (x,μ)) p))]

def fineGramLinear {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) : FineHilbert n →ₗ[ℝ] FineHilbert n :=
  linearOfPairing (fineGramHilbert j U) (fineGramHilbert_symmetric j U)

def insertRoot {n : ℕ} (f : RootHilbert n) : FineHilbert (doubleIndex n) :=
  WithLp.toLp 2 (extendFree n f)

def liftCoarse {n : ℕ} (A : Link 4 n → ℍ[ℝ]) : FineHilbert (doubleIndex n) :=
  WithLp.toLp 2 (referenceJet A)

lemma insertRoot_source_pairing {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (A : Link 4 n → ℍ[ℝ]) (f : RootHilbert n) :
    ⟪insertRoot f,fineGramLinear j (referenceLift U) (liftCoarse A)⟫_ℝ=
      ⟪f,curvatureSource j U A⟫_ℝ := by
  simp only [PiLp.inner_apply,insertRoot,fineGramLinear,linearOfPairing,
    fineGramHilbert,liftCoarse,curvatureSource,LinearMap.coe_mk,AddHom.coe_mk]
  exact (root_pairing_restrict f _).symm

def softEnergy {n : ℕ} (U : Link 4 n → SU2) (f : RootHilbert n) : ℝ :=
  ∑μ : Fin 4,pairing (softBlock U f μ) (softBlock U f μ)

lemma softEnergy_nonneg {n : ℕ} (U : Link 4 n → SU2) (f : RootHilbert n) : 0≤softEnergy U f := by
  apply sum_nonneg
  intro μ _
  rw [pairing_self]
  exact sum_nonneg (fun _ _=>sq_nonneg _)

lemma conditionalGramLinear_pairing {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (f : RootHilbert n) :
    ⟪f,conditionalGramLinear j U f⟫_ℝ=
      ⟪insertRoot f,fineGramLinear j (referenceLift U) (insertRoot f)⟫_ℝ+4*softEnergy U f := by
  change ⟪f,conditionalGramHilbert j U f⟫_ℝ=
    ⟪insertRoot f,fineGramHilbert j (referenceLift U) (insertRoot f)⟫_ℝ+4*softEnergy U f
  rw [fineGramHilbert_pairing]
  simp only [conditionalGramHilbert,PiLp.inner_apply]
  rw [conditionalGram_pairing]
  rfl

/-- The positive conditional quadratic cost after translation by the exact coarse lift. -/
def translatedCost {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (A : Link 4 n → ℍ[ℝ]) (f : RootHilbert n) : ℝ :=
  ⟪liftCoarse A+insertRoot f,
    fineGramLinear j (referenceLift U) (liftCoarse A+insertRoot f)⟫_ℝ+4*softEnergy U f

def liftedEnergy {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (A : Link 4 n → ℍ[ℝ]) : ℝ :=
  ⟪liftCoarse A,fineGramLinear j (referenceLift U) (liftCoarse A)⟫_ℝ

lemma translatedCost_expand {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (A : Link 4 n → ℍ[ℝ]) (f : RootHilbert n) :
    translatedCost j U A f=liftedEnergy j U A+2*⟪f,curvatureSource j U A⟫_ℝ+
      ⟪f,conditionalGramLinear j U f⟫_ℝ := by
  have hs : ⟪liftCoarse A,fineGramLinear j (referenceLift U) (insertRoot f)⟫_ℝ=
      ⟪insertRoot f,fineGramLinear j (referenceLift U) (liftCoarse A)⟫_ℝ :=
    fineGramHilbert_symmetric j (referenceLift U) _ _
  rw [translatedCost,map_add,inner_add_left,inner_add_right,inner_add_right,hs,
    insertRoot_source_pairing,conditionalGramLinear_pairing]
  dsimp only [liftedEnergy]
  ring

lemma translatedCost_nonneg {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (A : Link 4 n → ℍ[ℝ]) (f : RootHilbert n) : 0≤translatedCost j U A f := by
  have h : 0≤⟪liftCoarse A+insertRoot f,
    fineGramLinear j (referenceLift U) (liftCoarse A+insertRoot f)⟫_ℝ := by
    change 0≤⟪_,fineGramHilbert _ _ _⟫_ℝ
    rw [fineGramHilbert_pairing]
    exact positiveFine_nonneg _ _ _
  exact add_nonneg h (mul_nonneg (by norm_num) (softEnergy_nonneg _ _))

def referenceSchur {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (A : Link 4 n → ℍ[ℝ]) : ℝ :=
  liftedEnergy j U A-⟪curvatureSource j U A,
    (conditionalGramEquiv j U θ hθ hreg hθupper).symm (curvatureSource j U A)⟫_ℝ

lemma translatedCost_complete_square {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (A : Link 4 n → ℍ[ℝ]) (f : RootHilbert n) :
    let z:=(conditionalGramEquiv j U θ hθ hreg hθupper).symm (curvatureSource j U A)
    translatedCost j U A f=referenceSchur j U θ hθ hreg hθupper A+
      ⟪f+z,conditionalGramLinear j U (f+z)⟫_ℝ := by
  dsimp only
  let z:=(conditionalGramEquiv j U θ hθ hreg hθupper).symm (curvatureSource j U A)
  have hz : conditionalGramLinear j U z=curvatureSource j U A :=
    (conditionalGramEquiv j U θ hθ hreg hθupper).apply_symm_apply _
  have hs : ⟪z,conditionalGramLinear j U f⟫_ℝ=⟪f,conditionalGramLinear j U z⟫_ℝ :=
    conditionalGramHilbert_symmetric j U z f
  change translatedCost j U A f=referenceSchur j U θ hθ hreg hθupper A+⟪f+z,conditionalGramLinear j U (f+z)⟫_ℝ
  rw [translatedCost_expand,map_add,inner_add_left,inner_add_right,inner_add_right,hs,hz]
  dsimp only [referenceSchur]
  rw [real_inner_comm z (curvatureSource j U A)]
  ring

lemma referenceSchur_minimum {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (A : Link 4 n → ℍ[ℝ]) :
    (∀ f,referenceSchur j U θ hθ hreg hθupper A≤translatedCost j U A f) ∧
      ∃ f,translatedCost j U A f=referenceSchur j U θ hθ hreg hθupper A := by
  constructor
  · intro f
    rw [translatedCost_complete_square j U θ hθ hreg hθupper A f]
    apply le_add_of_nonneg_right
    rw [real_inner_comm]
    exact (conditionalGramLinear_positive j U).2 _
  · refine ⟨-(conditionalGramEquiv j U θ hθ hreg hθupper).symm (curvatureSource j U A),?_⟩
    rw [translatedCost_complete_square j U θ hθ hreg hθupper]
    simp only [neg_add_cancel,map_zero,inner_zero_left,add_zero]

lemma referenceSchur_nonneg {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (A : Link 4 n → ℍ[ℝ]) : 0≤referenceSchur j U θ hθ hreg hθupper A := by
  obtain ⟨f,hf⟩ := (referenceSchur_minimum j U θ hθ hreg hθupper A).2
  rw [←hf]
  exact translatedCost_nonneg _ _ _ _

lemma referenceSchur_inverse_replacement {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (A : Link 4 n → ℍ[ℝ]) :
    |referenceSchur j U θ hθ hreg hθupper A-
      (liftedEnergy j U A-⟪curvatureSource j U A,
        WithLp.toLp 2 (rootFilter U (realInverseCoefficient j) (curvatureSource j U A))⟫_ℝ)|≤
      (conditionalGramLoss*(686*inverseBudget)*1536*curvatureOperatorBudget^2)*θ*fieldEnergy U A := by
  have h := curvatureSource_inverse_error j U θ hθ hreg hθupper A
  rw [inner_sub_right] at h
  simpa only [referenceSchur,sub_sub_sub_cancel_left,abs_sub_comm] using h
end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames WilsonBlockGauge SU2WilsonBlockIntegration
open SU2WilsonAveragedCartanJets WilsonFlatKineticComparison SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonKineticWindingOperators
open WilsonConditionalInverse WilsonCurlGram WilsonReferenceTangentLift WilsonReferenceSoftBlock

def coarseRoot {n : ℕ} (A : Link 4 n → ℍ[ℝ]) : RootHilbert n :=
  WithLp.toLp 2 (fun i=>referenceJet A (freeEdge n i))

lemma insertRoot_coarseRoot {n : ℕ} (A : Link 4 n → ℍ[ℝ]) : insertRoot (coarseRoot A)=liftCoarse A := by
  apply (WithLp.equiv 2 _).injective
  funext e
  by_cases he : IsTree e
  · change extendFree n _ e=referenceJet A e
    rw [extendFree_tree n _ e he,referenceJet_tree A e he]
  · obtain ⟨i,rfl⟩:=freeEdge_surjective n e he
    change extendFree n _ (freeEdge n i)=_
    rw [extendFree_freeEdge]
    rfl

lemma insertRoot_add {n : ℕ} (f g : RootHilbert n) : insertRoot (f+g)=insertRoot f+insertRoot g := by
  apply (WithLp.equiv 2 _).injective
  funext e
  by_cases he : IsTree e
  · change extendFree n (f+g).ofLp e=extendFree n f.ofLp e+extendFree n g.ofLp e
    simp only [extendFree_tree n _ e he,add_zero]
  · obtain ⟨i,rfl⟩:=freeEdge_surjective n e he
    change extendFree n (f+g).ofLp (freeEdge n i)=extendFree n f.ofLp (freeEdge n i)+extendFree n g.ofLp (freeEdge n i)
    simp only [extendFree_freeEdge]
    rfl

lemma softBlock_add {n : ℕ} (U : Link 4 n → SU2) (f g : RootHilbert n) :
    softBlock U ((f+g : RootHilbert n).ofLp)=softBlock U f+softBlock U g := by
  funext μ
  change softBlock U (f.ofLp+g.ofLp) μ=softBlock U f μ+softBlock U g μ
  simp only [softBlock,map_add,Pi.add_apply,forward_add,smul_add,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  abel

lemma softBlock_coarseRoot {n : ℕ} (U : Link 4 n → SU2) (A : Link 4 n → ℍ[ℝ]) :
    softBlock U (coarseRoot A)=fun μ x=>A (x,μ) := by
  funext μ x
  rw [←canonicalBlock_reference_free]
  have he : extendFree n (coarseRoot A)=referenceJet A :=
    congrArg WithLp.ofLp (insertRoot_coarseRoot A)
  rw [he,canonicalBlock_referenceJet]

/-- The original positive reference cost with the actual soft averaging constraint. -/
def constrainedCost {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (A : Link 4 n → ℍ[ℝ]) (f : RootHilbert n) : ℝ :=
  ⟪insertRoot f,fineGramLinear j (referenceLift U) (insertRoot f)⟫_ℝ+
    4*∑μ : Fin 4,pairing (softBlock U f μ-fun x=>A (x,μ))
      (softBlock U f μ-fun x=>A (x,μ))

lemma constrainedCost_translate {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (A : Link 4 n → ℍ[ℝ]) (f : RootHilbert n) :
    constrainedCost j U A (coarseRoot A+f)=translatedCost j U A f := by
  rw [constrainedCost,insertRoot_add,insertRoot_coarseRoot,softBlock_add,softBlock_coarseRoot]
  simp only [Pi.add_apply,add_sub_cancel_left,translatedCost,softEnergy]

lemma constrainedCost_minimum {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (A : Link 4 n → ℍ[ℝ]) :
    (∀ f,referenceSchur j U θ hθ hreg hθupper A≤constrainedCost j U A f) ∧
      ∃ f,constrainedCost j U A f=referenceSchur j U θ hθ hreg hθupper A := by
  constructor
  · intro f
    have he : f=coarseRoot A+(f-coarseRoot A) := by abel
    rw [he,constrainedCost_translate]
    exact (referenceSchur_minimum j U θ hθ hreg hθupper A).1 _
  · obtain ⟨f,hf⟩:=(referenceSchur_minimum j U θ hθ hreg hθupper A).2
    exact ⟨coarseRoot A+f,by rw [constrainedCost_translate,hf]⟩
end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames WilsonBlockGauge SU2WilsonBlockIntegration
open SU2WilsonAveragedCartanJets WilsonFlatKineticComparison SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonKineticWindingOperators
open WilsonConditionalInverse WilsonCurlGram WilsonReferenceTangentLift WilsonReferenceSoftBlock WilsonCurlPrincipal
open WilsonKineticWinding WilsonKineticReference WilsonCovariantFourierProduct

def fieldImL {ι : Type*} [Fintype ι] : (ι → ℍ[ℝ]) →ₗ[ℝ] (ι → ℍ[ℝ]) where
  toFun f x := (f x).im
  map_add' f g := by ext x <;> simp [Quaternion.im_add]
  map_smul' r f := by ext x <;> simp [Quaternion.im_smul]

lemma forward_im {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : WilsonCovariantEnergy.Field n) :
    fieldImL (forward U μ f)=forward U μ (fieldImL f) := by
  funext x
  exact conjugate_im _ _

lemma backward_im {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (f : WilsonCovariantEnergy.Field n) :
    fieldImL (backward U μ f)=backward U μ (fieldImL f) := by
  funext x
  simpa only [star_star,fieldImL,backward,LinearMap.coe_mk,AddHom.coe_mk] using (conjugate_im (star (quaternion (U (x-step μ,μ)))) (f (x-step μ)))

lemma word_im {n : ℕ} (U : Link 4 n → SU2) (as : List Letter) (f : WilsonCovariantEnergy.Field n) :
    fieldImL (word U as f)=word U as (fieldImL f) := by
  induction as with
  | nil=>rfl
  | cons a as ih=>
    simp only [word,shift]
    split_ifs
    · rw [forward_im,ih]
    · rw [backward_im,ih]

lemma integerFilter_im {n : ℕ} (U : Link 4 n → SU2) (a : (Fin 4 → ℤ) → ℝ)
    (ha : Summable (fun k=>|a k|)) (f : WilsonCovariantEnergy.Field n) :
    fieldImL (integerFilter U a f)=integerFilter U a (fieldImL f) := by
  change fieldImL (∑'k,a k • word U (coordinateWord k) f)=_
  calc
    _=∑'k,fieldImL (a k • word U (coordinateWord k) f) :=
      (fieldImL (ι:=Site 4 n)).toContinuousLinearMap.map_tsum
        (summable_word_series U a ha coordinateWord f)
    _=_ := by simp only [map_smul,word_im,integerFilter]

lemma integerAdjointFilter_im {n : ℕ} (U : Link 4 n → SU2) (a : (Fin 4 → ℤ) → ℝ)
    (ha : Summable (fun k=>|a k|)) (f : WilsonCovariantEnergy.Field n) :
    fieldImL (integerAdjointFilter U a f)=integerAdjointFilter U a (fieldImL f) := by
  change fieldImL (∑'k,a k • word U (reverseWord (coordinateWord k)) f)=_
  calc
    _=∑'k,fieldImL (a k • word U (reverseWord (coordinateWord k)) f) :=
      (fieldImL (ι:=Site 4 n)).toContinuousLinearMap.map_tsum
        (summable_word_series U a ha (fun k=>reverseWord (coordinateWord k)) f)
    _=_ := by simp only [map_smul,word_im,integerAdjointFilter]

lemma curl_im {n : ℕ} (U : Link 4 n → SU2) (f : ChannelField (Fin 4) n) (p : Plane 4) :
    fieldImL (curl U f p)=curl U (fun μ=>fieldImL (f μ)) p := by
  simp only [curl,map_sub,forward_im]

lemma curlAdjoint_im {n : ℕ} (U : Link 4 n → SU2) (g : ChannelField (Plane 4) n) (μ : Fin 4) :
    fieldImL (curlAdjoint U g μ)=curlAdjoint U (fun p=>fieldImL (g p)) μ := by
  simp only [curlAdjoint,map_sum,map_sub]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp only [map_sub,map_zero,backward_im]

lemma positiveCurvature_im {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (f : ChannelField (Plane 4) n) (p : Plane 4) :
    fieldImL (positiveCurvature j U f p)=positiveCurvature j U (fun p=>fieldImL (f p)) p := by
  simp only [positiveCurvature,map_add,map_smul,
    integerAdjointFilter_im U _ (summable_realCoefficient_abs _ _ _ _),
    integerFilter_im U _ (summable_realCoefficient_abs _ _ _ _)]

lemma positiveFine_im {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (f : ChannelField (Fin 4) n) (μ : Fin 4) :
    fieldImL (positiveFine j U f μ)=positiveFine j U (fun μ=>fieldImL (f μ)) μ := by
  simp only [positiveFine,curlAdjoint_im,positiveCurvature_im,curl_im]

lemma rootChannel_im {n : ℕ} (f : RootIndex n → ℍ[ℝ]) :
    rootChannelEquiv n (fieldImL f)=fun e=>fieldImL (rootChannelEquiv n f e) := by
  funext e x
  simp only [rootChannelEquiv_apply,fieldImL,LinearMap.coe_mk,AddHom.coe_mk]

lemma rootChannel_symm_im {n : ℕ} (g : ChannelField FreeCell n) :
    fieldImL ((rootChannelEquiv n).symm g)=(rootChannelEquiv n).symm (fun e=>fieldImL (g e)) := by
  apply (rootChannelEquiv n).injective
  rw [rootChannel_im,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

lemma softBlock_im {n : ℕ} (U : Link 4 n → SU2) (f : RootIndex n → ℍ[ℝ]) (μ : Fin 4) :
    fieldImL (softBlock U f μ)=softBlock U (fieldImL f) μ := by
  simp only [softBlock,map_sum,map_add,map_smul,forward_im,rootChannel_im]

lemma softAdjoint_im {n : ℕ} (U : Link 4 n → SU2) (f : ChannelField (Fin 4) n)
    (e : FreeCell) :
    fieldImL (softAdjoint U f e)=softAdjoint U (fun μ=>fieldImL (f μ)) e := by
  simp only [softAdjoint,map_sum,map_add,map_smul,backwardL_apply,backward_im]

lemma conditionalGram_im {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (f : RootIndex n → ℍ[ℝ]) :
    fieldImL (conditionalGram j U f)=conditionalGram j U (fieldImL f) := by
  have he : extendFree n (fieldImL f)=fun e=>(extendFree n f e).im := by
    funext e
    exact extendFree_map n Quaternion.im rfl f e
  have hp : fieldImL (fun i=>positiveFine j (referenceLift U)
      (fun μ x=>extendFree n f (x,μ)) (freeEdge n i).2 (freeEdge n i).1)=
      fun i=>positiveFine j (referenceLift U)
        (fun μ x=>extendFree n (fieldImL f) (x,μ)) (freeEdge n i).2 (freeEdge n i).1 := by
    rw [he]
    funext i
    exact congrFun (positiveFine_im j (referenceLift U)
      (fun μ x=>extendFree n f (x,μ)) (freeEdge n i).2) (freeEdge n i).1
  simp only [conditionalGram,map_add,map_smul,hp,rootChannel_symm_im,softAdjoint_im,softBlock_im]

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames WilsonBlockGauge SU2WilsonBlockIntegration
open SU2WilsonAveragedCartanJets WilsonFlatKineticComparison SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonKineticWindingOperators
open WilsonConditionalInverse WilsonCurlGram WilsonReferenceTangentLift WilsonReferenceSoftBlock WilsonCurlPrincipal
open WilsonKineticWinding WilsonKineticReference WilsonFlatKineticElimination

def rootIm {n : ℕ} (f : RootHilbert n) : RootHilbert n := WithLp.toLp 2 (fieldImL f.ofLp)

lemma curvatureSource_im {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (A : Link 4 n → ℍ[ℝ]) :
    rootIm (curvatureSource j U A)=curvatureSource j U (fieldImL A) := by
  have he : referenceJet (fieldImL A)=fun e=>(referenceJet A e).im := by
    funext e
    simp only [referenceJet,fieldImL,LinearMap.coe_mk,AddHom.coe_mk]
    split_ifs <;> rfl
  apply (WithLp.equiv 2 _).injective
  funext i
  change (positiveFine j (referenceLift U) (fun μ x=>referenceJet A (x,μ))
    (freeEdge n i).2 (freeEdge n i).1).im=
      positiveFine j (referenceLift U) (fun μ x=>referenceJet (fieldImL A) (x,μ))
        (freeEdge n i).2 (freeEdge n i).1
  have h := congrFun (positiveFine_im j (referenceLift U)
    (fun μ x=>referenceJet A (x,μ)) (freeEdge n i).2) (freeEdge n i).1
  rw [he]
  exact h

lemma conditionalGramLinear_im {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (f : RootHilbert n) :
    rootIm (conditionalGramLinear j U f)=conditionalGramLinear j U (rootIm f) := by
  exact congrArg (WithLp.toLp 2) (conditionalGram_im j U f)

lemma conditionalGram_inverse_im {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (f : RootHilbert n) :
    rootIm ((conditionalGramEquiv j U θ hθ hreg hθupper).symm f)=
      (conditionalGramEquiv j U θ hθ hreg hθupper).symm (rootIm f) := by
  apply (conditionalGramEquiv j U θ hθ hreg hθupper).injective
  change conditionalGramLinear j U (rootIm _)=_
  rw [←conditionalGramLinear_im]
  have he : conditionalGramLinear j U ((conditionalGramEquiv j U θ hθ hreg hθupper).symm f)=f :=
    (conditionalGramEquiv j U θ hθ hreg hθupper).apply_symm_apply f
  rw [he,LinearEquiv.apply_symm_apply]

def imaginaryRoot {n : ℕ} (a : Tangent n) : RootHilbert n := WithLp.toLp 2 (fun i=>imaginary (a i))

lemma constrainedCost_physical {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (A : Link 4 n → Vector) (a : Tangent n) :
    constrainedCost j U (fun e=>imaginary (A e)) (imaginaryRoot a)=
      integerQuadratic j (referenceLift U) (fun e=>vectorL (rootJet n a e))+
      4*∑e : Link 4 n,‖rootBlockL n U a e-imaginary (A e)‖^2 := by
  have he : (insertRoot (imaginaryRoot a)).ofLp=rootJet n a := rfl
  have hb (μ : Fin 4) (x : Site 4 n) : softBlock U (imaginaryRoot a) μ x=rootBlockL n U a (x,μ) :=
    (rootBlockL_softBlock n U a x μ).symm
  rw [constrainedCost]
  change ⟪insertRoot (imaginaryRoot a),fineGramHilbert j (referenceLift U) (insertRoot (imaginaryRoot a))⟫_ℝ+_= _
  rw [fineGramHilbert_pairing]
  have hf := positiveFine_integerQuadratic j (referenceLift U) (fun e=>vectorL (rootJet n a e))
  have hi (e) : imaginary (vectorL (rootJet n a e))=rootJet n a e :=
    congrFun (imaginary_rootJet n a) e
  simp only [hi] at hf
  rw [he,hf]
  congr 1
  rw [Fintype.sum_prod_type,sum_comm]
  apply congrArg (fun x : ℝ=>4*x)
  apply sum_congr rfl
  intro μ _
  simp only [pairing_self,WilsonCovariantEnergy.energy,Pi.sub_apply,hb]

lemma constrainedCost_physical_minimum {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (A : Link 4 n → Vector) :
    (∀ a : Tangent n,referenceSchur j U θ hθ hreg hθupper (fun e=>imaginary (A e))≤
      constrainedCost j U (fun e=>imaginary (A e)) (imaginaryRoot a)) ∧
    ∃ a : Tangent n,constrainedCost j U (fun e=>imaginary (A e)) (imaginaryRoot a)=
      referenceSchur j U θ hθ hreg hθupper (fun e=>imaginary (A e)) := by
  let B : Link 4 n → ℍ[ℝ] := fun e=>imaginary (A e)
  let z := (conditionalGramEquiv j U θ hθ hreg hθupper).symm (curvatureSource j U B)
  have hB : fieldImL B=B := by funext e; apply Quaternion.ext <;> rfl
  have hz : rootIm z=z := by
    dsimp only [z]
    rw [conditionalGram_inverse_im,curvatureSource_im,hB]
  have hr : rootIm (coarseRoot B)=coarseRoot B := by
    apply (WithLp.equiv 2 _).injective
    funext i
    change (referenceJet B (freeEdge n i)).im=referenceJet B (freeEdge n i)
    simp only [referenceJet,B]
    split_ifs <;> apply Quaternion.ext <;> rfl
  let f := coarseRoot B-z
  have hfim : rootIm f=f := by
    have hsub : rootIm (coarseRoot B-z)=rootIm (coarseRoot B)-rootIm z :=
      congrArg (WithLp.toLp 2) (map_sub fieldImL (coarseRoot B).ofLp z.ofLp)
    exact hsub.trans (by rw [hr,hz])
  have hf : imaginaryRoot (fun i=>vectorL (f i))=f := by
    apply (WithLp.equiv 2 _).injective
    funext i
    exact (imaginary_vectorL (f i)).trans (congrFun (congrArg WithLp.ofLp hfim) i)
  constructor
  · intro a
    exact (constrainedCost_minimum j U θ hθ hreg hθupper B).1 _
  · refine ⟨fun i=>vectorL (f i),?_⟩
    rw [hf]
    change constrainedCost j U B (coarseRoot B-z)=_
    rw [sub_eq_add_neg,constrainedCost_translate,translatedCost_complete_square j U θ hθ hreg hθupper]
    change referenceSchur j U θ hθ hreg hθupper B+⟪-z+z,conditionalGramLinear j U (-z+z)⟫_ℝ=_
    simp only [neg_add_cancel,map_zero,inner_zero_left,add_zero]
    rfl
end Mettapedia.QuantumTheory.YangMills.WilsonReferenceGram
