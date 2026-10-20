import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames
/-!
# Actual background-chart Wilson jets

The exact independent Haar chart of `SU2WilsonAveragedHaarFrames` has zero
amplitude on every fixed tree link and retains every second half-link and
co-tree variable. At any compatible flat background its actual tangent is
computed by the finest Wilson curvature and every parent-child mismatch.
The entire expression has the Wilson factor one half.

For constant Cartan backgrounds, the charged restriction is exactly the
phased Maxwell energy plus all mismatches of the actual connector-anchored
mean derivative. These are real-space identities for actual SU(2) curves.
No Fourier matrix, Schur determinant, neutral cancellation, or determinant
sign is supplied as a hypothesis or asserted by this restriction theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCartanJets
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedRooted
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedHaarQuadratic

/-- Zero on the fixed tree and the supplied amplitude on each actual free link. -/
def extendFree {W : Type*} [Zero W] (n : ℕ) (a : RootIndex n → W) (e : Link 4 (doubleIndex n)) : W:=
  match (blockIndexEquiv 4 n).symm e with
  | .inl (.inl _)=>0
  | .inl (.inr l)=>a (.inl l)
  | .inr j=>if h : IsTree j.val then 0 else a (.inr ⟨j,h⟩)

lemma extendFree_index {W : Type*} [Zero W] (n : ℕ) (a : RootIndex n → W)
    (s : (Link 4 n ⊕ Link 4 n) ⊕ UnusedLink 4 n) :
    extendFree n a ((blockIndexEquiv 4 n) s)=
      match s with
      | .inl (.inl _)=>0
      | .inl (.inr l)=>a (.inl l)
      | .inr j=>if h : IsTree j.val then 0 else a (.inr ⟨j,h⟩) := by
  unfold extendFree
  rw [Equiv.symm_apply_apply]

lemma extendFree_map {W X : Type*} [Zero W] [Zero X] (n : ℕ) (f : W → X) (hf : f 0=0)
    (a : RootIndex n → W) (e : Link 4 (doubleIndex n)) :
    extendFree n (fun i=>f (a i)) e=f (extendFree n a e) := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|j
  · rw [extendFree_index,extendFree_index]
    exact hf.symm
  · rw [extendFree_index,extendFree_index]
  · rw [extendFree_index,extendFree_index]
    dsimp only
    split_ifs <;> simp only [hf]

lemma extendNoise_exp (n : ℕ) (A : RootIndex n → Vector) (t : ℝ) (e : Link 4 (doubleIndex n)) :
    extendNoise n (fun i=>expChart (t • A i)) e=expChart (t • extendFree n A e) := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|j
  · rw [extendNoise_index,extendFree_index]
    simp only [smul_zero,expChart_zero]
  · rw [extendNoise_index,extendFree_index]
  · rw [extendNoise_index,extendFree_index]
    dsimp only
    split_ifs <;> simp only [smul_zero,expChart_zero]

def finestAmplitude {W : Type*} [Zero W] (n : ℕ) :
    (j : ℕ) → (NoiseIndex n j → W) → Link 4 (scaleIndex n (j+1)) → W
  | 0,a=>extendFree n a
  | j+1,a=>extendFree (scaleIndex n (j+1)) (fun i=>a (.inr i))

lemma finestAmplitude_map {W X : Type*} [Zero W] [Zero X] (n j : ℕ)
    (f : W → X) (hf : f 0=0) (a : NoiseIndex n j → W) (e : Link 4 (scaleIndex n (j+1))) :
    finestAmplitude n j (fun i=>f (a i)) e=f (finestAmplitude n j a e) := by
  cases j with
  | zero=>exact extendFree_map n f hf a e
  | succ j=>exact extendFree_map (scaleIndex n (j+1)) f hf (fun i=>a (.inr i)) e

lemma finest_freeRay (n j : ℕ) (B : ∀k,Field (scaleIndex n k)) (A : HistoryTangent n j)
    (t : ℝ) (e : Link 4 (scaleIndex n (j+1))) :
    finestField n j (freeRay n j B A t) e=expChart (t • finestAmplitude n j A e)*B (j+1) e := by
  cases j <;> exact congrArg (fun u=>u*_) (extendNoise_exp _ _ t e)

lemma finest_freeRay_zero (n j : ℕ) (B : ∀k,Field (scaleIndex n k)) (A : HistoryTangent n j) :
    finestField n j (freeRay n j B A 0)=B (j+1) := by
  funext e
  rw [finest_freeRay,zero_smul,expChart_zero,one_mul]

lemma contDiff_finest_freeRay (n j : ℕ) (B : ∀k,Field (scaleIndex n k)) (A : HistoryTangent n j)
    (e : Link 4 (scaleIndex n (j+1))) :
    ContDiff ℝ 2 (fun t=>quaternion (finestField n j (freeRay n j B A t) e)) := by
  simp_rw [finest_freeRay,quaternion_mul]
  exact (SU2WilsonAveragedHessian.contDiff_expChart _).mul contDiff_const

lemma path_flat_eq_block {n : ℕ} (U : Field (doubleIndex n))
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0)
    (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) : path U l ε=blockField U l := by
  rw [path_eq_gaugeFix_pair,SU2WilsonAveragedEntropy.zero_action_gaugeFix U hU,referenceLift_pair]

lemma aligned_freeRay (n : ℕ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) :
    ∀j (A : HistoryTangent n j),AlignedHistoryCurve n j (fun _=>B 0) (freeRay n j B A) := by
  intro j
  induction j with
  | zero=>
    intro A
    refine ⟨contDiff_finest_freeRay n 0 B A,?_⟩
    intro l ε
    change path (finestField n 0 (freeRay n 0 B A 0)) l ε=B 0 l
    rw [finest_freeRay_zero,path_flat_eq_block _ (hflat 1),hblock 0]
  | succ j ih=>
    intro A
    refine ⟨contDiff_finest_freeRay n (j+1) B A,?_,ih (fun i=>A (.inl i))⟩
    intro l ε
    change path (finestField n (j+1) (freeRay n (j+1) B A 0)) l ε=
      finestField n j (freeRay n j B (fun i=>A (.inl i)) 0) l
    rw [finest_freeRay_zero,finest_freeRay_zero,path_flat_eq_block _ (hflat (j+2)),hblock (j+1)]

/-- The actual normalized tangent, now computed in the exact independent background chart. -/
theorem freeTangentAction_eq_firstJets (n j : ℕ) (α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (A : HistoryTangent n j) :
    freeTangentAction n j α B A=(1/2:ℝ)*
      (historyWilsonJet n j (freeRay n j B A)+α*historyPenaltyJet n j (fun _=>B 0) (freeRay n j B A)) := by
  have hh:=historyAction_hessian_of_alignedCurve (n:=n) (j:=j) α (fun _=>B 0) (freeRay n j B A)
    (fun _=>contDiff_const) (aligned_freeRay n B hflat hblock j A)
    (by rw [finest_freeRay_zero]; exact hflat (j+1))
  rw [freeTangentAction_eq_deriv2 n j α B hflat hblock A,hh.deriv]
  ring

open SU2WilsonAveragedFlat (charged chargedVector)

lemma chargedVector_zero : chargedVector 0=0 := by
  ext i
  fin_cases i <;> simp [chargedVector]

def chargedNoise (n j : ℕ) (a : NoiseIndex n j → ℂ) : HistoryTangent n j:=fun i=>chargedVector (a i)

/-- The actual free-link curve is exactly the existing Wilson Cartan variation. -/
lemma finest_chargedRay (n j : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1)
    (a : NoiseIndex n j → ℂ) :
    (fun t=>finestField n j (freeRay n j (cartanFamily n u hu) (chargedNoise n j a) t))=
      SU2WilsonAveragedFlat.variation (u (j+1)) (hu (j+1)) (finestAmplitude n j a) := by
  funext t e
  rw [finest_freeRay]
  change expChart (t • finestAmplitude n j (fun i=>chargedVector (a i)) e)*_=_
  rw [finestAmplitude_map n j chargedVector chargedVector_zero]
  rfl

lemma softJetEnergy_charged {n : ℕ} (u v : Fin 4 → ℂ)
    (hu : ∀μ,‖u μ‖=1) (hv : ∀μ,‖v μ‖=1) (hvu : ∀μ,(v μ)^2=u μ)
    (a : Link 4 n → ℂ) (b : Link 4 (doubleIndex n) → ℂ) :
    softJetEnergy (SU2WilsonAveragedFlat.variation u hu a)
      (SU2WilsonAveragedFlat.variation v hv b)=
      ∑l : Link 4 n,‖a l-SU2WilsonAveragedFlat.block v b l‖^2 := by
  unfold softJetEnergy
  apply sum_congr rfl
  intro l _
  rw [(SU2WilsonAveragedFlat.hasDerivAt_variation u hu a l).deriv,
    (SU2WilsonAveragedFlat.hasDerivAt_mean_variation v hv b l).deriv,hvu,
    ←sub_mul,←map_sub, norm_mul,SU2WilsonAveragedFlat.norm_complex,hu,mul_one,
    SU2WilsonAveragedFlat.norm_charged]

lemma wilsonJet_charged (n j : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1)
    (a : NoiseIndex n j → ℂ) :
    historyWilsonJet n j (freeRay n j (cartanFamily n u hu) (chargedNoise n j a))=
      MaxwellAveragedBackground.energy (fun μ=>(u (j+1) μ)^2) (finestAmplitude n j a) := by
  unfold historyWilsonJet MaxwellAveragedBackground.energy
  have he (t : ℝ) (e : Link 4 (scaleIndex n (j+1))) :
      finestField n j (freeRay n j (cartanFamily n u hu) (chargedNoise n j a) t) e=
        SU2WilsonAveragedFlat.variation (u (j+1)) (hu (j+1)) (finestAmplitude n j a) t e:=
    congrFun (congrFun (finest_chargedRay n j u hu a) t) e
  simp_rw [he]
  apply sum_congr rfl
  intro p _
  rw [(SU2WilsonAveragedFlat.hasDerivAt_holonomy (u (j+1)) (hu (j+1))
    (SU2WilsonAveragedFlat.variation (u (j+1)) (hu (j+1)) (finestAmplitude n j a))
    (finestAmplitude n j a) (SU2WilsonAveragedFlat.variation_zero _ _ _)
    (SU2WilsonAveragedFlat.hasDerivAt_variation _ _ _) p).deriv,SU2WilsonAveragedFlat.norm_charged]

/-- The retained outer background has no fluctuating coordinate. -/
def parentAmplitude {W : Type*} [Zero W] (n : ℕ) :
    (j : ℕ) → (NoiseIndex n j → W) → Link 4 (scaleIndex n j) → W
  | 0,_=>0
  | j+1,a=>finestAmplitude n j (fun i=>a (.inl i))

def chargedMismatch (n j : ℕ) (u : ℕ → Fin 4 → ℂ) (a : NoiseIndex n j → ℂ) : ℝ:=
  ∑l : Link 4 (scaleIndex n j),
    ‖parentAmplitude n j a l-SU2WilsonAveragedFlat.block (u (j+1)) (finestAmplitude n j a) l‖^2

def chargedPenalty (n : ℕ) (u : ℕ → Fin 4 → ℂ) : (j : ℕ) → (NoiseIndex n j → ℂ) → ℝ
  | 0,a=>chargedMismatch n 0 u a
  | j+1,a=>chargedMismatch n (j+1) u a+chargedPenalty n u j (fun i=>a (.inl i))

lemma constant_eq_variation_zero {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1) :
    (fun _ : ℝ=>fun l : Link 4 n=>SU2WilsonAveragedFlat.cartan (u l.2) (hu l.2))=
      SU2WilsonAveragedFlat.variation u hu (0 : Link 4 n → ℂ) := by
  funext t l
  simp only [SU2WilsonAveragedFlat.variation,Pi.zero_apply,chargedVector_zero,
    smul_zero,expChart_zero,one_mul]

/-- Every earlier mismatch is retained, including the nonfluctuating outer field. -/
lemma penaltyJet_charged (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1)
    (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ) : ∀j (a : NoiseIndex n j → ℂ),
    historyPenaltyJet n j (fun _=>cartanFamily n u hu 0)
      (freeRay n j (cartanFamily n u hu) (chargedNoise n j a))=chargedPenalty n u j a := by
  intro j
  induction j with
  | zero=>
    intro a
    change softJetEnergy (fun _=>cartanFamily n u hu 0)
      (fun t=>finestField n 0 (freeRay n 0 (cartanFamily n u hu) (chargedNoise n 0 a) t))=_
    rw [finest_chargedRay]
    change softJetEnergy (fun _=>fun l=>SU2WilsonAveragedFlat.cartan (u 0 l.2) (hu 0 l.2)) _=_
    rw [constant_eq_variation_zero,softJetEnergy_charged _ _ _ _ (hu2 0)]
    rfl
  | succ j ih=>
    intro a
    change softJetEnergy
      (fun t=>finestField n j (freeRay n j (cartanFamily n u hu) (chargedNoise n j (fun i=>a (.inl i))) t))
      (fun t=>finestField n (j+1) (freeRay n (j+1) (cartanFamily n u hu) (chargedNoise n (j+1) a) t))+
      historyPenaltyJet n j (fun _=>cartanFamily n u hu 0)
        (freeRay n j (cartanFamily n u hu) (chargedNoise n j (fun i=>a (.inl i))))=_
    rw [finest_chargedRay,finest_chargedRay,ih,
      softJetEnergy_charged _ _ _ _ (hu2 (j+1))]
    rfl

/-- Actual charged restriction of the complete normalized Haar tangent, at any finite depth. -/
theorem freeTangentAction_charged (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ) (a : NoiseIndex n j → ℂ) :
    freeTangentAction n j α (cartanFamily n u hu) (chargedNoise n j a)=(1/2:ℝ)*
      (MaxwellAveragedBackground.energy (fun μ=>(u (j+1) μ)^2) (finestAmplitude n j a)+
        α*chargedPenalty n u j a) := by
  rw [freeTangentAction_eq_firstJets n j α _ (cartanFamily_flat n u hu)
    (cartanFamily_block n u hu hu2),wilsonJet_charged,penaltyJet_charged n u hu hu2]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCartanJets
