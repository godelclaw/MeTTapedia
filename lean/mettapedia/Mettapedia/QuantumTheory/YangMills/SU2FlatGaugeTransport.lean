/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2FlatGauge
import Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSources

/-!
# Exact flat-gauge transport of Wilson histories and Gaussian conditionals

A coarse gauge lifts through every canonical reference. Composing this lift
with the existing matching frames gives, for each flat SU(2) field, one
compatible family of frames into explicit dyadic constant Cartan roots.
The angles and frames are chosen before every elimination depth and coupling.
All winding holonomies remain in the retained Cartan angles.

The full finite-parameter Haar history cost, classical action and genuine
ray Hessian transport exactly. Product Haar and tangent Lebesgue changes of
variables retain arbitrary real marks and all kernel normalizers.

The complete real Schur cost and next soft-block quadratic form are also
identified under local rotations. Their Gaussian integrals, including the
normalizers, obey the corresponding exact marked transport. For positive
beta and both penalties at least four, the density is integrable and its
partition is strictly positive; bounded measurable marks are integrable.
Every indexwise squared norm, with any spatial weight, is preserved.

These frames are chosen pointwise at a fixed retained background. No smooth
or measurable background selector is required or asserted. The real-to-
charged/neutral Schur dictionary and normalized spatial Gaussian transport
are supplied separately by `SU2FlatGaussianSchur`. These identities do not estimate a curved
finite-temperature generated Hessian, fresh nonlinear source partitions or
the signed full-Haar reserve.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2FlatGaugeTransport
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock SU2WilsonCoordinates
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonAveragedRooted
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedLaplace

/-- The same coarse gauge lifted through the ancestors of every site. -/
def ancestorFrame (n : ℕ) (g : Site 4 n → SU2) :
    (j : ℕ) → Site 4 (scaleIndex n j) → SU2
  | 0 => g
  | j+1 => fun x => ancestorFrame n g j (lowerSite x)

/-- The lifted gauges agree on every retained doubled site. -/
lemma ancestorFrame_double (n : ℕ) (g : Site 4 n → SU2) (j : ℕ)
    (x : Site 4 (scaleIndex n j)) :
    ancestorFrame n g (j+1) (doubleSite x)=ancestorFrame n g j x := by
  simp only [ancestorFrame,lowerSite_doubleSite]

/-- Canonical rooted references intertwine the actual gauge at every field and depth. -/
lemma ancestorFrame_reference (n : ℕ) (g : Site 4 n → SU2) (V : Field n) :
    ∀j,gaugeAct (ancestorFrame n g j) (referenceFamily n V j)=
      referenceFamily n (gaugeAct g V) j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    change gaugeAct (fun x => ancestorFrame n g j (lowerSite x))
      (referenceLift (referenceFamily n V j))=referenceLift (referenceFamily n (gaugeAct g V) j)
    rw [←referenceLift_gaugeAct,ih]

/-- Compose the original coarse gauge with the existing compatible-target frames. -/
def familyFrame (n : ℕ) (B : ∀j,Field (scaleIndex n j)) (g : Site 4 n → SU2)
    (j : ℕ) : Site 4 (scaleIndex n j) → SU2 :=
  matchingFrames n B j*ancestorFrame n g j

/-- The family starts with the original coarse gauge, rather than forcing it to one. -/
lemma familyFrame_zero (n : ℕ) (B : ∀j,Field (scaleIndex n j)) (g : Site 4 n → SU2) :
    familyFrame n B g 0=g := by simp only [familyFrame,matchingFrames,ancestorFrame,one_mul]

/-- The combined frames are compatible on all doubled sites. -/
lemma familyFrame_double (n : ℕ) (B : ∀j,Field (scaleIndex n j)) (g : Site 4 n → SU2)
    (j : ℕ) (x : Site 4 (scaleIndex n j)) :
    familyFrame n B g (j+1) (doubleSite x)=familyFrame n B g j x := by
  simp only [familyFrame,Pi.mul_apply,matchingFrames_double,ancestorFrame_double]

/-- The combined frames identify the full canonical reference with the supplied compatible flat family. -/
lemma familyFrame_reference (n : ℕ) (B : ∀j,Field (scaleIndex n j))
    (hflat : ∀j,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) (B j)=0)
    (hblock : ∀j,blockField (B (j+1))=B j) (g : Site 4 n → SU2) (V : Field n)
    (hg : gaugeAct g V=B 0) (j : ℕ) :
    gaugeAct (familyFrame n B g j) (referenceFamily n V j)=B j := by
  rw [familyFrame,gaugeAct_comp,ancestorFrame_reference,hg]
  exact matchingFrames_reference n B hflat hblock j

/-- Exact chart identity between different retained fields, with every independent Haar variable retained. -/
theorem gauge_fixedRootMap_between (n : ℕ) (V : Field n) (B : ∀j,Field (scaleIndex n j))
    (G : ∀j,Site 4 (scaleIndex n j) → SU2)
    (hframe : ∀j,gaugeAct (G j) (referenceFamily n V j)=B j) :
    ∀j (u : NoiseConfig n j),
      historyGaugeAct n G j (fixedRootMap n j V (conjugateNoises n G j u))=freeHistory n B j u := by
  intro j
  induction j with
  | zero =>
    intro u
    change gaugeAct (G 1) (rootedSection n V (conjugateRootNoise n (G 1) u))=_
    erw [gauge_rootedSection_conjugate]
    funext e
    have h := congrArg (fun R => extendNoise n u e*R e) (hframe 1)
    exact h
  | succ j ih =>
    intro u
    change (gaugeAct (G (j+2))
      (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1))
        (conjugateRootNoise (scaleIndex n (j+1)) (G (j+2)) (fun i => u (.inr i)))),
      historyGaugeAct n G j (fixedRootMap n j V (conjugateNoises n G j (fun i => u (.inl i)))))=_
    erw [gauge_rootedSection_conjugate,ih]
    apply Prod.ext
    · funext e
      have h := congrArg (fun R => extendNoise (scaleIndex n (j+1)) (fun i => u (.inr i)) e*R e) (hframe (j+2))
      exact h
    · rfl

/-- The full normalized finite-parameter costs agree, including all normalizers. -/
theorem historyCost_between (n j : ℕ) (V : Field n) (B : ∀k,Field (scaleIndex n k))
    (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hG : ∀k x,G (k+1) (doubleSite x)=G k x)
    (hframe : ∀k,gaugeAct (G k) (referenceFamily n V k)=B k)
    (β α : ℝ) (u : NoiseConfig n j) :
    historyCost n j β α (B 0,freeHistory n B j u)=fixedCost n j β α V (conjugateNoises n G j u) := by
  have hh := historyCost_gauge n j G hG β α V (fixedRootMap n j V (conjugateNoises n G j u))
  rw [show gaugeAct (G 0) V=B 0 from hframe 0,gauge_fixedRootMap_between n V B G hframe j u] at hh
  exact hh

/-- The actual classical histories agree under the same fixed local conjugations. -/
theorem historyAction_between (n j : ℕ) (V : Field n) (B : ∀k,Field (scaleIndex n k))
    (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hG : ∀k x,G (k+1) (doubleSite x)=G k x)
    (hframe : ∀k,gaugeAct (G k) (referenceFamily n V k)=B k)
    (α : ℝ) (u : NoiseConfig n j) :
    historyAction n j α (B 0,freeHistory n B j u)=
      historyAction n j α (V,fixedRootMap n j V (conjugateNoises n G j u)) := by
  have hh := historyAction_gauge n j G hG α V (fixedRootMap n j V (conjugateNoises n G j u))
  rwa [show gaugeAct (G 0) V=B 0 from hframe 0,gauge_fixedRootMap_between n V B G hframe j u] at hh

/-- Differentiate an exact classical ray identity to identify its genuine quadratic tangent. -/
theorem tangentAction_between (n j : ℕ) (V : Field n) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k)
    (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hG : ∀k x,G (k+1) (doubleSite x)=G k x)
    (hframe : ∀k,gaugeAct (G k) (referenceFamily n V k)=B k)
    (α : ℝ) (A : HistoryTangent n j) :
    freeTangentAction n j α B A=fixedTangentAction n j α V (rotateTangent n G j A) := by
  rw [freeTangentAction_eq_deriv2 n j α B hflat hblock A]
  have he : (fun t : ℝ => historyAction n j α (B 0,freeRay n j B A t))=
      fun t : ℝ => fixedChartAction n j α V (t • rotateTangent n G j A) := by
    funext t
    rw [freeRay,historyAction_between n j V B G hG hframe α,conjugateNoises_exp]
    rfl
  rw [he]
  rfl

/-- Exact real marked Haar integral identity; both sides use their full actual costs. -/
theorem integral_historyCost_between (n j : ℕ) (V : Field n) (B : ∀k,Field (scaleIndex n k))
    (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hG : ∀k x,G (k+1) (doubleSite x)=G k x)
    (hframe : ∀k,gaugeAct (G k) (referenceFamily n V k)=B k)
    (β α : ℝ) (F : NoiseConfig n j → ℝ) :
    (∫u,F (conjugateNoises n G j u)*Real.exp (-historyCost n j β α (B 0,freeHistory n B j u)))=
      ∫u,F u*Real.exp (-fixedCost n j β α V u) := by
  simp_rw [historyCost_between n j V B G hG hframe β α]
  exact integral_conjugatePi (noiseFrames n G j) (fun u => F u*Real.exp (-fixedCost n j β α V u))

/-- Exact real marked tangent integral identity under the same local rotations. -/
theorem integral_tangentAction_between (n j : ℕ) (V : Field n) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k)
    (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hG : ∀k x,G (k+1) (doubleSite x)=G k x)
    (hframe : ∀k,gaugeAct (G k) (referenceFamily n V k)=B k)
    (β α : ℝ) (F : HistoryTangent n j → ℝ) :
    (∫A,F (rotateTangent n G j A)*Real.exp (-β*freeTangentAction n j α B A))=
      ∫A,F A*Real.exp (-β*fixedTangentAction n j α V A) := by
  simp_rw [tangentAction_between n j V B hflat hblock G hG hframe α]
  exact integral_adjointPi (fun i => (noiseFrames n G j i)⁻¹)
    (fun A => F A*Real.exp (-β*fixedTangentAction n j α V A))

/-! ## Compatible Cartan frames and exact joint Schur transport -/

open SU2WilsonAveragedCartanJets WilsonFlatKineticComparison WilsonFlatKineticElimination

/-- The explicit dyadic roots start at the retained Cartan field. -/
private lemma circleFamily_zero (n : ℕ) (θ : Fin 4 → ℝ) :
    circleFamily n (circleRoots θ) 0=SU2WilsonAveragedSeams.constantField n (fun μ => Circle.exp (θ μ)) := by
  funext l
  simp [circleFamily,circleRoots,SU2WilsonAveragedSeams.constantField]

/-- Every flat retained field has one compatible Cartan frame family before every depth and coupling. -/
theorem exists_cartan_frames (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∃θ : Fin 4 → ℝ, ∃G : ∀j,Site 4 (scaleIndex n j) → SU2,
      (∀μ,|θ μ|≤Real.pi/(n+3 : ℝ)) ∧
      (∀j x,G (j+1) (doubleSite x)=G j x) ∧
      (∀j,gaugeAct (G j) (referenceFamily n V j)=circleFamily n (circleRoots θ) j) := by
  obtain ⟨g,θ,hθ,hg⟩ := SU2FlatGauge.exists_gauge_cartan_of_zero_action n V hV
  let B := circleFamily n (circleRoots θ)
  have hflat := circleFamily_flat n (circleRoots θ)
  have hblock := circleFamily_block n (circleRoots θ) (circleRoots_square θ)
  have hg' : gaugeAct g V=B 0 := by
    change gaugeAct g V=circleFamily n (circleRoots θ) 0
    rw [circleFamily_zero]
    exact hg
  exact ⟨θ,familyFrame n B g,hθ,familyFrame_double n B g,
    familyFrame_reference n B hflat hblock g V hg'⟩

/-- The canonical free-background history is the existing fixed rooted history. -/
private lemma freeHistory_referenceFamily (n : ℕ) (V : Field n) :
    ∀j (u : NoiseConfig n j),freeHistory n (referenceFamily n V) j u=fixedRootMap n j V u := by
  intro j
  induction j with
  | zero =>
    intro u
    change (fun e => extendNoise n u e*referenceLift V e)=rootedSection n V u
    rw [rootedSection_eq_extendNoise]
    rfl
  | succ j ih =>
    intro u
    change ((fun e => extendNoise (scaleIndex n (j+1)) (fun i=>u (.inr i)) e*
      referenceLift (referenceFamily n V (j+1)) e),
      freeHistory n (referenceFamily n V) j (fun i=>u (.inl i)))=_
    rw [ih]
    change _=(rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>u (.inr i)),_)
    rw [rootedSection_eq_extendNoise]
    rfl

/-- The local inverse adjoint rotation on physical link tangents. -/
def fieldRotation (n : ℕ) (g : Site 4 n → SU2) (A : Link 4 n → Vector) : Link 4 n → Vector :=
  fun l => adjointEquiv ((g l.1)⁻¹) (A l)

/-- The actual coarse Lie variations intertwine a fixed gauge exactly along the whole ray. -/
lemma gauge_leftVariation (n : ℕ) (g : Site 4 n → SU2) (V : Field n)
    (A : Link 4 n → Vector) (t : ℝ) :
    gaugeAct g (leftVariation V (fun l=>imaginary (fieldRotation n g A l)) t)=
      leftVariation (gaugeAct g V) (fun l=>imaginary (A l)) t := by
  funext l
  simp only [gaugeAct,leftVariation,vectorL_imaginary,fieldRotation]
  rw [←map_smul,expChart_adjointEquiv]
  change g l.1*((g l.1)⁻¹*expChart (t • A l)*(g l.1)⁻¹⁻¹*V l)*
    (g (l.1+step l.2))⁻¹=expChart (t • A l)*(g l.1*V l*(g (l.1+step l.2))⁻¹)
  group

/-- The fixed noise rotation reaches every tangent, including every color and finer level. -/
lemma rotateTangent_surjective (n j : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2) :
    Function.Surjective (rotateTangent n G j) := by
  intro A
  choose a ha using (fun i => (adjointEquiv ((noiseFrames n G j i)⁻¹)).surjective (A i))
  exact ⟨a,funext ha⟩

/-- The actual joint action ray, including a varying retained field, respects the fixed gauge. -/
lemma joint_ray_gauge (n j : ℕ) (g : Site 4 n → SU2) (V : Field n)
    (α : ℝ) (A : Link 4 n → Vector) (a : HistoryTangent n j) (t : ℝ) :
    historyAction n j α (leftVariation (gaugeAct g V) (fun l=>imaginary (A l)) t,
      fixedRay n j (gaugeAct g V) a t)=
    historyAction n j α (leftVariation V (fun l=>imaginary (fieldRotation n g A l)) t,
      fixedRay n j V (rotateTangent n (ancestorFrame n g) j a) t) := by
  have hh := historyAction_gauge n j (ancestorFrame n g) (ancestorFrame_double n g) α
    (leftVariation V (fun l=>imaginary (fieldRotation n g A l)) t)
    (fixedRootMap n j V (conjugateNoises n (ancestorFrame n g) j (fun i=>expChart (t • a i))))
  rw [gauge_fixedRootMap_between n V (referenceFamily n (gaugeAct g V))
    (ancestorFrame n g) (ancestorFrame_reference n g V)] at hh
  rw [freeHistory_referenceFamily,conjugateNoises_exp] at hh
  simpa only [ancestorFrame,gauge_leftVariation,fixedRay,fixedChart,Pi.smul_apply] using hh

/-- The complete genuine joint Hessian agrees under the coarse and finer local rotations. -/
lemma rowL_norm_gauge {α : ℝ} (hα : 0≤α) (n j : ℕ) (g : Site 4 n → SU2) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : Link 4 n → Vector) (a : HistoryTangent n j) :
    ‖rowL n j α (gaugeAct g V) (A,a)‖^2=
      ‖rowL n j α V (fieldRotation n g A,rotateTangent n (ancestorFrame n g) j a)‖^2 := by
  have hW : SU2WilsonAssembly.ScaleTwo.totalAction n (gaugeAct g V)=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_gauge,hV]
  have he : (fun t=>historyAction n j α (leftVariation (gaugeAct g V) (retainedL n j (A,a)) t,
      fixedRay n j (gaugeAct g V) a t))=
      fun t=>historyAction n j α (leftVariation V
        (retainedL n j (fieldRotation n g A,rotateTangent n (ancestorFrame n g) j a)) t,
        fixedRay n j V (rotateTangent n (ancestorFrame n g) j a) t) := by
    funext t
    exact joint_ray_gauge n j g V α A a t
  rw [←(joint_hessian hα (gaugeAct g V) hW (A,a)).deriv,
    ←(joint_hessian hα V hV (fieldRotation n g A,rotateTangent n (ancestorFrame n g) j a)).deriv,he]

/-- The attained full Schur minimum respects the gauge; no finer direction is discarded. -/
theorem generatedQuadratic_gauge {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (g : Site 4 n → SU2) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Link 4 n → Vector) :
    generatedQuadratic n j α (gaugeAct g V) A=
      generatedQuadratic n j α V (fieldRotation n g A) := by
  let Lw := noiseRows n j α (gaugeAct g V)
  let bw := retainedRows n j α (gaugeAct g V) A
  let Lv := noiseRows n j α V
  let bv := retainedRows n j α V (fieldRotation n g A)
  have he (a : HistoryTangent n j) : ‖Lw a+bw‖^2=
      ‖Lv (rotateTangent n (ancestorFrame n g) j a)+bv‖^2 := by
    exact (by rw [←rowL_split,←rowL_split];exact rowL_norm_gauge hα n j g V hV A a)
  have hw : Mettapedia.Analysis.HilbertQuadraticElimination.eliminated Lw bw≤
      Mettapedia.Analysis.HilbertQuadraticElimination.eliminated Lv bv := by
    apply Mettapedia.Analysis.HilbertQuadraticElimination.lower_eliminated
    intro a
    obtain ⟨a',ha⟩ := rotateTangent_surjective n j (ancestorFrame n g) a
    have hh := Mettapedia.Analysis.HilbertQuadraticElimination.eliminated_le Lw bw a'
    rwa [he,ha] at hh
  have hv : Mettapedia.Analysis.HilbertQuadraticElimination.eliminated Lv bv≤
      Mettapedia.Analysis.HilbertQuadraticElimination.eliminated Lw bw := by
    apply Mettapedia.Analysis.HilbertQuadraticElimination.lower_eliminated
    intro a
    rw [he]
    exact Mettapedia.Analysis.HilbertQuadraticElimination.eliminated_le Lv bv _
  exact congrArg (fun x : ℝ => x/2) (le_antisymm hw hv)

/-! ## The actual next block and its normalized Gaussian conditional -/

open WilsonConditionalCoercivity SU2WilsonAveragedPaths
open WilsonFlatGaussianSources (rootVectorL)

/-- The actual physical root vector is exactly the existing tree-zero extension. -/
private lemma rootVectorL_eq_extendFree (n : ℕ) (a : Tangent n) : rootVectorL n a=extendFree n a := by
  funext e
  change vectorL (extendFree n (fun i=>imaginary (a i)) e)=extendFree n a e
  rw [←extendFree_map n vectorL (map_zero _)]
  simp only [vectorL_imaginary]

/-- Tree-zero extension commutes with link-dependent maps preserving zero. -/
private lemma extendFree_fibre_map {W X : Type*} [Zero W] [Zero X] (n : ℕ)
    (f : Link 4 (doubleIndex n) → W → X) (hf : ∀e,f e 0=0)
    (a : RootIndex n → W) (e : Link 4 (doubleIndex n)) :
    extendFree n (fun i=>f (freeEdge n i) (a i)) e=f e (extendFree n a e) := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|i
  · rw [extendFree_index,extendFree_index]
    exact (hf _).symm
  · rw [extendFree_index,extendFree_index]
    rfl
  · rw [extendFree_index,extendFree_index]
    dsimp only
    split_ifs <;> simp only [hf,freeEdge,blockIndexEquiv_unused]

/-- The physical root vector intertwines the same local rotation on every actual free link. -/
lemma rootVectorL_rotate_family (n : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2) (a : Tangent n) :
    rootVectorL n (rotateTangent n G 0 a)=
      fieldRotation (doubleIndex n) (G 1) (rootVectorL n a) := by
  rw [rootVectorL_eq_extendFree,rootVectorL_eq_extendFree]
  funext e
  exact extendFree_fibre_map n (fun e v=>adjointEquiv ((G 1 e.1)⁻¹) v)
    (fun e=>map_zero _) a e

/-- The ancestor lift is the coarse-gauge specialization of the full frame identity. -/
lemma rootVectorL_rotate (n : ℕ) (g : Site 4 n → SU2) (a : Tangent n) :
    rootVectorL n (rotateTangent n (ancestorFrame n g) 0 a)=
      fieldRotation (doubleIndex n) (ancestorFrame n g 1) (rootVectorL n a) :=
  rootVectorL_rotate_family n (ancestorFrame n g) a

/-- The entire nonlinear rooted ray transports under the lifted coarse gauge. -/
lemma rootedChart_gauge_ray (n : ℕ) (g : Site 4 n → SU2) (V : Field n)
    (a : Tangent n) (t : ℝ) :
    gaugeAct (ancestorFrame n g 1)
      (rootedChart n V (t • rotateTangent n (ancestorFrame n g) 0 a))=
      rootedChart n (gaugeAct g V) (t • a) := by
  have hh := gauge_fixedRootMap_between n V (referenceFamily n (gaugeAct g V))
    (ancestorFrame n g) (ancestorFrame_reference n g V) 0 (fun i=>expChart (t • a i))
  rw [freeHistory_referenceFamily,conjugateNoises_exp] at hh
  exact hh

/-- The actual path mean has its genuine rooted directional derivative at every retained field. -/
private lemma rootMean_hasDerivAt (n : ℕ) (V : Field n) (a : Tangent n) (l : Link 4 n) :
    HasDerivAt (fun t : ℝ=>mean (rootedChart n V (t • a)) l)
      ((fderiv ℝ (fun b : Tangent n=>mean (rootedChart n V b) l) 0) a) 0 := by
  have hc := ((contDiff_mean_rootedChart n V l).differentiable (by simp)).differentiableAt (x:=0) |>.hasFDerivAt
  have hc' : HasFDerivAt (fun b : Tangent n=>mean (rootedChart n V b) l)
      (fderiv ℝ (fun b : Tangent n=>mean (rootedChart n V b) l) 0) ((fun t : ℝ=>t • a) 0) := by
    simpa only [zero_smul] using hc
  simpa only [Function.comp_def,id_eq,one_smul] using
    hc'.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℝ)).smul_const a)

/-- The actual rooted path-mean derivative preserves each link norm under the gauge. -/
lemma rootBlockL_norm_gauge (n : ℕ) (g : Site 4 n → SU2) (V : Field n)
    (a : Tangent n) (l : Link 4 n) :
    ‖rootBlockL n (gaugeAct g V) a l‖=
      ‖rootBlockL n V (rotateTangent n (ancestorFrame n g) 0 a) l‖ := by
  have he : (fun t : ℝ=>mean (rootedChart n (gaugeAct g V) (t • a)) l)=
      fun t=>quaternion (g l.1)*
        mean (rootedChart n V (t • rotateTangent n (ancestorFrame n g) 0 a)) l*
        quaternion (g (l.1+step l.2))⁻¹ := by
    funext t
    rw [←rootedChart_gauge_ray n g V a t,mean_gauge]
    simp only [ancestorFrame,lowerSite_doubleSite]
  have hW := rootMean_hasDerivAt n (gaugeAct g V) a l
  rw [he] at hW
  have hh := hW.unique (((rootMean_hasDerivAt n V
    (rotateTangent n (ancestorFrame n g) 0 a) l).const_mul (quaternion (g l.1))).mul_const
      (quaternion (g (l.1+step l.2))⁻¹))
  change ‖((fderiv ℝ (fun b : Tangent n=>mean (rootedChart n (gaugeAct g V) b) l) 0) a)*
    star (quaternion (gaugeAct g V l))‖=_
  rw [norm_mul,norm_star,norm_quaternion,mul_one,hh]
  change ‖quaternion (g l.1)*_*quaternion (g (l.1+step l.2))⁻¹‖=
    ‖((fderiv ℝ (fun b : Tangent n=>mean (rootedChart n V b) l) 0)
      (rotateTangent n (ancestorFrame n g) 0 a))*star (quaternion (V l))‖
  simp only [norm_mul,norm_star,norm_quaternion,one_mul,mul_one]

/-- The complete next soft-block squared mass respects the same gauge. -/
lemma rootBlockL_mass_gauge (n : ℕ) (g : Site 4 n → SU2) (V : Field n) (a : Tangent n) :
    countingMass (rootBlockL n (gaugeAct g V) a)=
      countingMass (rootBlockL n V (rotateTangent n (ancestorFrame n g) 0 a)) := by
  unfold countingMass
  apply sum_congr rfl
  intro l _
  rw [rootBlockL_norm_gauge]

/-- Both the full finer Schur prior and next soft mismatch transport exactly. -/
theorem currentRows_norm_gauge {α δ : ℝ} (hα : 0≤α) (hδ : 0≤δ) (n j : ℕ)
    (g : Site 4 n → SU2) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (a : Tangent n) :
    ‖WilsonFlatGaussianSources.currentRows n j α δ (gaugeAct g V) a‖^2=
      ‖WilsonFlatGaussianSources.currentRows n j α δ V
        (rotateTangent n (ancestorFrame n g) 0 a)‖^2 := by
  rw [WilsonFlatGaussianSources.currentRows_norm hδ,
    WilsonFlatGaussianSources.currentRows_norm hδ,rootBlockL_mass_gauge]
  have hf : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift V)=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hV,mul_zero]
  have hh := generatedQuadratic_gauge hα (doubleIndex n) j (ancestorFrame n g 1)
    (referenceLift V) hf (rootVectorL n a)
  have hg : gaugeAct (ancestorFrame n g 1) (referenceLift V)=referenceLift (gaugeAct g V) := by
    exact ancestorFrame_reference n g V 1
  rw [hg,←rootVectorL_rotate_family n (ancestorFrame n g) a] at hh
  rw [hh]

/-- A noise rotation preserves each individual tangent norm. -/
lemma rotateTangent_norm (n j : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (a : HistoryTangent n j) (i : NoiseIndex n j) :
    ‖rotateTangent n G j a i‖=‖a i‖ := (adjointEquiv _).norm_map _

/-- Arbitrary spatial weights preserve the entire squared tangent mass without loss. -/
lemma rotateTangent_weighted_mass (n j : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (w : NoiseIndex n j → ℝ) (a : HistoryTangent n j) :
    (∑i,w i*‖rotateTangent n G j a i‖^2)=∑i,w i*‖a i‖^2 := by
  simp_rw [rotateTangent_norm]

/-- The full current Gaussian weight transports real marks under product Lebesgue measure. -/
theorem integral_currentRows_gauge {α δ : ℝ} (hα : 0≤α) (hδ : 0≤δ) (n j : ℕ)
    (g : Site 4 n → SU2) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (β : ℝ) (F : Tangent n → ℝ) :
    (∫a,F (rotateTangent n (ancestorFrame n g) 0 a)*
      Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ (gaugeAct g V) a‖^2/2))=
    ∫a,F a*Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2) := by
  simp_rw [currentRows_norm_gauge hα hδ n j g V hV]
  exact integral_adjointPi (fun i=>(noiseFrames n (ancestorFrame n g) 0 i)⁻¹)
    (fun a=>F a*Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2))

/-- The full current Gaussian density is continuous at every retained field. -/
lemma continuous_currentRows_density (n j : ℕ) (α δ β : ℝ) (V : Field n) :
    Continuous (fun a : Tangent n=>Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2)) := by
  have hrow : Continuous (WilsonFlatGaussianSources.currentRows n j α δ V) :=
    LinearMap.continuous_of_finiteDimensional _
  fun_prop

/-- At a flat retained field the actual complete Gaussian density has an integrable positive envelope. -/
lemma integrable_currentRows_density {α δ β : ℝ} (hα : 4≤α) (hδ : 4≤δ) (hβ : 0<β)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    Integrable (fun a : Tangent n=>Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2)) := by
  let γ := SU2WilsonAveragedStiffness.uniformConditionalRate 4
  have hγ : 0<γ := SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num)
  have hc : 0<2*β*γ := by positivity
  have hi := SU2HaarLaplace.integrable_coordinate_gaussian (ι:=RootIndex n) hc
  apply hi.mono' (continuous_currentRows_density n j α δ β V).aestronglyMeasurable
  exact ae_of_all _ (fun a=>by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (WilsonFlatGaussianSources.currentRows_gap hα hδ n j V hV a) hβ.le
    change β*(4*γ*SU2HaarLaplace.coordinateMass a)≤_ at h
    nlinarith only [h])

/-- The complete current Gaussian normalizer is finite and strictly positive in the stated regime. -/
lemma currentRows_partition_pos {α δ β : ℝ} (hα : 4≤α) (hδ : 4≤δ) (hβ : 0<β)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    0<∫a : Tangent n,Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2) :=
  integral_exp_pos (integrable_currentRows_density hα hδ hβ n j V hV)

/-- Exact ratios of marked current Gaussian integrals. The preceding positivity theorem supplies a genuine normalizer for positive beta and penalties at least four. -/
theorem normalized_currentRows_gauge {α δ : ℝ} (hα : 0≤α) (hδ : 0≤δ) (n j : ℕ)
    (g : Site 4 n → SU2) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (β : ℝ) (F : Tangent n → ℝ) :
    (∫a,F (rotateTangent n (ancestorFrame n g) 0 a)*
      Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ (gaugeAct g V) a‖^2/2))/
      (∫a : Tangent n,Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ (gaugeAct g V) a‖^2/2))=
    (∫a,F a*Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2))/
      (∫a : Tangent n,Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2)) := by
  have hz := integral_currentRows_gauge hα hδ n j g V hV β (fun _=>1)
  simp only [one_mul] at hz
  change (∫a : Tangent n,Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ (gaugeAct g V) a‖^2/2))=
    (∫a : Tangent n,Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2)) at hz
  rw [integral_currentRows_gauge hα hδ n j g V hV β F,hz]

/-- One Cartan gauge identifies the complete current Gaussian quadratic form for every finer depth and nonnegative penalty pair. -/
theorem exists_current_cartan_reduction (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∃g : Site 4 n → SU2, ∃θ : Fin 4 → ℝ,
      (∀μ,|θ μ|≤Real.pi/(n+3 : ℝ)) ∧
      gaugeAct g V=SU2WilsonAveragedSeams.constantField n (fun μ=>Circle.exp (θ μ)) ∧
      (∀j α δ,0≤α → 0≤δ → ∀a : Tangent n,
        ‖WilsonFlatGaussianSources.currentRows n j α δ
          (SU2WilsonAveragedSeams.constantField n (fun μ=>Circle.exp (θ μ))) a‖^2=
        ‖WilsonFlatGaussianSources.currentRows n j α δ V
          (rotateTangent n (ancestorFrame n g) 0 a)‖^2) := by
  obtain ⟨g,θ,hθ,hg⟩ := SU2FlatGauge.exists_gauge_cartan_of_zero_action n V hV
  refine ⟨g,θ,hθ,hg,?_⟩
  intro j α δ hα hδ a
  rw [←hg]
  exact currentRows_norm_gauge hα hδ n j g V hV a

/-- A bounded measurable real mark is integrable against the full current Gaussian weight. -/
lemma integrable_currentRows_mark {α δ β : ℝ} (hα : 4≤α) (hδ : 4≤δ) (hβ : 0<β)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (F : Tangent n → ℝ) (hF : AEStronglyMeasurable F) (C : ℝ) (hC : ∀a,‖F a‖≤C) :
    Integrable (fun a=>F a*Real.exp (-β*‖WilsonFlatGaussianSources.currentRows n j α δ V a‖^2/2)) := by
  apply ((integrable_currentRows_density hα hδ hβ n j V hV).const_mul C).mono'
    (hF.mul (continuous_currentRows_density n j α δ β V).aestronglyMeasurable)
  exact ae_of_all _ (fun a=>by
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hC a) (Real.exp_pos _).le)

end Mettapedia.QuantumTheory.YangMills.SU2FlatGaugeTransport
