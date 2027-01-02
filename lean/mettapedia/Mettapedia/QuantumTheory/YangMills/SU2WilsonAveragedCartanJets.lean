import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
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
On torus-valued fluctuations, compatible constant Cartan backgrounds cancel
from the entire nonlinear history cost, including all finite-parameter
normalizers. Its genuine neutral tangent is background independent. A global
Cartan stabilizer reverses the charged directions and forces the quadratic
cross term to vanish. The exact Lebesgue product splits into the two color
sectors, with no extra factor. The actual Haar tangent partition therefore
factors into positive finite neutral and charged integrals, and its relative
free-energy limit contains only the complete charged ratio.

The Fourier/Schur determinant dictionary, its sign and uniform relative
finite-temperature error remain separate obligations.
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

/-- The actual unit complex maximal torus in SU(2). -/
def cartanHom : Circle →* SU2 where
  toFun z:=SU2WilsonAveragedFlat.cartan (z:ℂ) z.norm_coe
  map_one':=by
    apply quaternion_injective
    simp only [SU2WilsonAveragedFlat.quaternion_cartan,Circle.coe_one,Quaternion.coeComplex_one,quaternion_one]
  map_mul' z w:=by
    apply quaternion_injective
    simp only [SU2WilsonAveragedFlat.quaternion_cartan,quaternion_mul,Circle.coe_mul,Quaternion.coeComplex_mul]

lemma quaternion_cartanHom (z : Circle) : quaternion (cartanHom z)=((z:ℂ):ℍ):=
  SU2WilsonAveragedFlat.quaternion_cartan (z:ℂ) z.norm_coe

lemma walk_map {E F : Type*} [Group E] [Group F] (f : E →* F) {n : ℕ}
    (U : Link 4 n → E) (x : Site 4 n) (ds : List (Fin 4)) :
    walk (fun l=>f (U l)) x ds=f (walk U x ds) := by
  induction ds generalizing x with
  | nil=>simp only [walk,map_one]
  | cons μ ds ih=>simp only [walk,ih,map_mul]

lemma path_map {E F : Type*} [Group E] [Group F] (f : E →* F) {n : ℕ}
    (U : Link 4 (doubleIndex n) → E) (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    path (fun e=>f (U e)) l ε=f (path U l ε) := by
  simp only [path,connector,walk_map,map_mul,map_inv]

lemma walk_mul_comm {E : Type*} [CommGroup E] {n : ℕ} (U W : Link 4 n → E)
    (x : Site 4 n) (ds : List (Fin 4)) :
    walk (U*W) x ds=walk U x ds*walk W x ds := by
  induction ds generalizing x with
  | nil=>simp only [walk,mul_one]
  | cons μ ds ih=>simp only [walk,Pi.mul_apply,ih];ac_rfl

lemma path_mul_comm {E : Type*} [CommGroup E] {n : ℕ}
    (U W : Link 4 (doubleIndex n) → E) (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    path (U*W) l ε=path U l ε*path W l ε := by
  simp only [path,connector,walk_mul_comm,Pi.mul_apply,mul_inv_rev]
  ac_rfl

lemma walk_constant {E : Type*} [Group E] {n : ℕ} (b : Fin 4 → E)
    (x : Site 4 n) (ds : List (Fin 4)) :
    walk (fun l : Link 4 n=>b l.2) x ds=(ds.map b).prod := by
  induction ds generalizing x with
  | nil=>rfl
  | cons μ ds ih=>simp only [walk,ih,List.map_cons,List.prod_cons]

lemma path_constant_comm {E : Type*} [CommGroup E] {n : ℕ} (b : Fin 4 → E)
    (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    path (fun e : Link 4 (doubleIndex n)=>b e.2) l ε=(b l.2)^2 := by
  simp only [path,connector,walk_constant]
  calc
    _=(b l.2*b l.2)*(((directions ε).map b).prod*((directions ε).map b).prod⁻¹):=by ac_rfl
    _=_:=by rw [mul_inv_cancel,mul_one,pow_two]

lemma mean_cartan_twist {n : ℕ} (c : Link 4 (doubleIndex n) → Circle) (b : Fin 4 → Circle)
    (l : Link 4 n) :
    mean (fun e=>cartanHom (c e*b e.2)) l=
      mean (fun e=>cartanHom (c e)) l*quaternion (cartanHom ((b l.2)^2)) := by
  have he (ε : MaxwellAveragedBlock.Cell 4) :
      quaternion (path (fun e=>cartanHom (c e*b e.2)) l ε)=
        quaternion (path (fun e=>cartanHom (c e)) l ε)*quaternion (cartanHom ((b l.2)^2)) := by
    have hx : path (fun e=>c e*b e.2) l ε=path c l ε*(b l.2)^2 :=
      (path_mul_comm c (fun e=>b e.2) l ε).trans
        (congrArg (fun z=>path c l ε*z) (path_constant_comm b l ε))
    calc
      _=quaternion (cartanHom (path (fun e=>c e*b e.2) l ε)) :=
        congrArg quaternion (path_map cartanHom (fun e=>c e*b e.2) l ε)
      _=quaternion (cartanHom (path c l ε*(b l.2)^2)) :=congrArg (fun z=>quaternion (cartanHom z)) hx
      _=quaternion (cartanHom (path c l ε))*quaternion (cartanHom ((b l.2)^2)) :=by
        rw [cartanHom.map_mul,quaternion_mul]
      _=_:=congrArg (fun z=>quaternion z*quaternion (cartanHom ((b l.2)^2)))
        (path_map cartanHom c l ε).symm
  simp_rw [mean,he]
  rw [smul_mul_assoc,Finset.sum_mul]

lemma holonomy_map {E F : Type*} [Group E] [Group F] (f : E →* F) (v : Fin 4 → E) :
    holonomy (fun i=>f (v i))=f (holonomy v) := by
  simp only [holonomy,map_mul,map_inv]

lemma holonomy_mul_comm {E : Type*} [CommGroup E] (v w : Fin 4 → E) :
    holonomy (v*w)=holonomy v*holonomy w := by
  simp only [holonomy,Pi.mul_apply,mul_inv_rev]
  ac_rfl

lemma holonomy_constant_comm {E : Type*} [CommGroup E] {n : ℕ}
    (b : Fin 4 → E) (p : Plaquette 4 n) : holonomy (fun i=>b (linkAt p i).2)=1 := by
  simp only [holonomy,linkAt,Fin.isValue,Fin.reduceFinMk]
  simp [mul_assoc,mul_left_comm]

/-- Exact neutral-sector invariance of the actual nonlinear Wilson action. -/
lemma action_cartan_twist {n : ℕ} (c : Link 4 n → Circle) (b : Fin 4 → Circle) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (fun e=>cartanHom (c e*b e.2))=
      SU2WilsonAssembly.ScaleTwo.totalAction n (fun e=>cartanHom (c e)) := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  apply sum_congr rfl
  intro p _
  have he : holonomy (fun i=>c (linkAt p i)*b (linkAt p i).2)=holonomy (fun i=>c (linkAt p i)):=by
    change holonomy ((fun i=>c (linkAt p i))*(fun i=>b (linkAt p i).2))=_
    rw [holonomy_mul_comm,holonomy_constant_comm,mul_one]
  rw [holonomy_map cartanHom,he,holonomy_map cartanHom]

lemma mean_cartan_twist_frame {n : ℕ} (c : Link 4 (doubleIndex n) → Circle) (b : Fin 4 → Circle)
    (l : Link 4 n) :
    mean (fun e=>cartanHom (c e*b e.2)) l=
      frame 1 (cartanHom ((b l.2)^2))⁻¹ (mean (fun e=>cartanHom (c e)) l) := by
  rw [mean_cartan_twist]
  simp only [frame_apply,quaternion_one,one_mul,inv_inv]

/-- The classical soft mismatch is also exactly unchanged on the neutral sector. -/
lemma softPenalty_cartan_twist {n : ℕ} (v : Link 4 n → Circle)
    (c : Link 4 (doubleIndex n) → Circle) (b : Fin 4 → Circle) :
    softPenalty (fun l=>cartanHom (v l*(b l.2)^2)) (fun e=>cartanHom (c e*b e.2))=
      softPenalty (fun l=>cartanHom (v l)) (fun e=>cartanHom (c e)) := by
  unfold softPenalty
  apply sum_congr rfl
  intro l _
  rw [mean_cartan_twist_frame,(frame _ _).norm_map]
  have hp:=pairing_frame 1 (cartanHom ((b l.2)^2))⁻¹ (cartanHom (v l)) (mean (fun e=>cartanHom (c e)) l)
  simpa only [map_mul,inv_inv,one_mul] using congrArg (fun r=>‖mean (fun e=>cartanHom (c e)) l‖-r) hp

/-- Every finite-parameter normalizer stays in the exact neutral-sector identity. -/
lemma density_cartan_twist {n : ℕ} (s : ℝ) (v : Link 4 n → Circle)
    (c : Link 4 (doubleIndex n) → Circle) (b : Fin 4 → Circle) :
    density n s ((fun l=>cartanHom (v l*(b l.2)^2)),(fun e=>cartanHom (c e*b e.2)))=
      density n s ((fun l=>cartanHom (v l)),(fun e=>cartanHom (c e))) := by
  simp only [SU2WilsonAveragedBlock.density,ContinuousMap.coe_mk]
  apply prod_congr rfl
  intro l _
  rw [mean_cartan_twist_frame]
  simpa only [map_mul,one_mul,inv_inv] using
    rho_frame s 1 (cartanHom ((b l.2)^2))⁻¹ (cartanHom (v l)) (mean (fun e=>cartanHom (c e)) l)

def circleFamily (n : ℕ) (b : ℕ → Fin 4 → Circle) : ∀k,Field (scaleIndex n k):=
  fun k l=>cartanHom (b k l.2)

def extendCircle (n : ℕ) (c : RootIndex n → Circle) (e : Link 4 (doubleIndex n)) : Circle:=
  Additive.toMul (extendFree n (fun i=>Additive.ofMul (c i)) e)

lemma extendCircle_index (n : ℕ) (c : RootIndex n → Circle)
    (s : (Link 4 n ⊕ Link 4 n) ⊕ UnusedLink 4 n) :
    extendCircle n c ((blockIndexEquiv 4 n) s)=
      match s with
      | .inl (.inl _)=>1
      | .inl (.inr l)=>c (.inl l)
      | .inr j=>if h : IsTree j.val then 1 else c (.inr ⟨j,h⟩) := by
  unfold extendCircle
  rw [extendFree_index]
  rcases s with (l|l)|j
  · rfl
  · rfl
  · dsimp only
    split_ifs <;> rfl

lemma extendNoise_cartan (n : ℕ) (c : RootIndex n → Circle) (e : Link 4 (doubleIndex n)) :
    extendNoise n (fun i=>cartanHom (c i)) e=cartanHom (extendCircle n c e) := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rw [extendNoise_index,extendCircle_index]
  rcases s with (l|l)|j
  · exact cartanHom.map_one.symm
  · rfl
  · dsimp only
    split_ifs <;> simp only [map_one]

def finestCircle (n : ℕ) : (j : ℕ) → (NoiseIndex n j → Circle) → Link 4 (scaleIndex n (j+1)) → Circle
  | 0,c=>extendCircle n c
  | j+1,c=>extendCircle (scaleIndex n (j+1)) (fun i=>c (.inr i))

lemma finest_freeHistory_circle (n j : ℕ) (b : ℕ → Fin 4 → Circle) (c : NoiseIndex n j → Circle)
    (e : Link 4 (scaleIndex n (j+1))) :
    finestField n j (freeHistory n (circleFamily n b) j (fun i=>cartanHom (c i))) e=
      cartanHom (finestCircle n j c e*b (j+1) e.2) := by
  cases j with
  | zero=>
    change extendNoise n (fun i=>cartanHom (c i)) e*cartanHom (b 1 e.2)=_
    rw [extendNoise_cartan,←cartanHom.map_mul]
    rfl
  | succ j=>
    change extendNoise (scaleIndex n (j+1)) (fun i=>cartanHom (c (.inr i))) e*cartanHom (b (j+2) e.2)=_
    rw [extendNoise_cartan,←cartanHom.map_mul]
    rfl

lemma finest_freeHistory_one_circle (n j : ℕ) (c : NoiseIndex n j → Circle)
    (e : Link 4 (scaleIndex n (j+1))) :
    finestField n j (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c i))) e=
      cartanHom (finestCircle n j c e) := by
  have he:=finest_freeHistory_circle n j (fun _ _=>1) c e
  have hone : circleFamily n (fun _ _=>1)=(fun k=>(1 : Field (scaleIndex n k))) := by
    funext k e
    exact cartanHom.map_one
  simpa only [hone,mul_one] using he

lemma circleFamily_flat (n : ℕ) (b : ℕ → Fin 4 → Circle) (k : ℕ) :
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (circleFamily n b k)=0 :=
  cartanFamily_flat n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) k

lemma circleFamily_block (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (k : ℕ) :
    blockField (circleFamily n b (k+1))=circleFamily n b k := by
  apply cartanFamily_block n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe)
  intro k μ
  simpa only [Circle.coe_pow] using congrArg (fun z : Circle=>(z:ℂ)) (hb k μ)

lemma softPenalty_cartan_twist_compatible {n : ℕ} (v : Link 4 n → Circle)
    (c : Link 4 (doubleIndex n) → Circle) (a b : Fin 4 → Circle) (hab : ∀μ,(b μ)^2=a μ) :
    softPenalty (fun l=>cartanHom (v l*a l.2)) (fun e=>cartanHom (c e*b e.2))=
      softPenalty (fun l=>cartanHom (v l)) (fun e=>cartanHom (c e)) := by
  have ha : a=fun μ=>(b μ)^2:=funext (fun μ=>(hab μ).symm)
  rw [ha]
  exact softPenalty_cartan_twist v c b

lemma density_cartan_twist_compatible {n : ℕ} (s : ℝ) (v : Link 4 n → Circle)
    (c : Link 4 (doubleIndex n) → Circle) (a b : Fin 4 → Circle) (hab : ∀μ,(b μ)^2=a μ) :
    SU2WilsonAveragedBlock.density n s ((fun l=>cartanHom (v l*a l.2)),(fun e=>cartanHom (c e*b e.2)))=
      SU2WilsonAveragedBlock.density n s ((fun l=>cartanHom (v l)),(fun e=>cartanHom (c e))) := by
  have ha : a=fun μ=>(b μ)^2:=funext (fun μ=>(hab μ).symm)
  rw [ha]
  exact density_cartan_twist s v c b

lemma finest_circle_field (n j : ℕ) (b : ℕ → Fin 4 → Circle) (c : NoiseIndex n j → Circle) :
    finestField n j (freeHistory n (circleFamily n b) j (fun i=>cartanHom (c i)))=
      fun e=>cartanHom (finestCircle n j c e*b (j+1) e.2) := by
  funext e
  exact finest_freeHistory_circle n j b c e

lemma finest_one_circle_field (n j : ℕ) (c : NoiseIndex n j → Circle) :
    finestField n j (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c i)))=
      fun e=>cartanHom (finestCircle n j c e) := by
  funext e
  exact finest_freeHistory_one_circle n j c e

/-- All classical mismatches are independent of the compatible flat toron on torus-valued fluctuations. -/
theorem historyPenalty_neutral (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) : ∀j (c : NoiseIndex n j → Circle),
    historyPenalty n j (circleFamily n b 0,freeHistory n (circleFamily n b) j (fun i=>cartanHom (c i)))=
      historyPenalty n j (1,freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c i))) := by
  intro j
  induction j with
  | zero=>
    intro c
    change softPenalty (circleFamily n b 0)
      (finestField n 0 (freeHistory n (circleFamily n b) 0 (fun i=>cartanHom (c i))))=
      softPenalty 1 (finestField n 0 (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) 0 (fun i=>cartanHom (c i))))
    rw [finest_circle_field,finest_one_circle_field]
    simpa only [Pi.one_apply,one_mul,map_one,circleFamily] using!
      softPenalty_cartan_twist_compatible (1 : Link 4 n → Circle) (finestCircle n 0 c) (b 0) (b 1) (hb 0)
  | succ j ih=>
    intro c
    change softPenalty
      (finestField n j (freeHistory n (circleFamily n b) j (fun i=>cartanHom (c (.inl i)))))
      (finestField n (j+1) (freeHistory n (circleFamily n b) (j+1) (fun i=>cartanHom (c i))))+
      historyPenalty n j (circleFamily n b 0,freeHistory n (circleFamily n b) j (fun i=>cartanHom (c (.inl i))))=_
    rw [ih,finest_circle_field,finest_circle_field]
    erw [softPenalty_cartan_twist_compatible
      (finestCircle n j (fun i=>c (.inl i))) (finestCircle n (j+1) c)
      (b (j+1)) (b (j+2)) (hb (j+1))]
    change _=softPenalty
      (finestField n j (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c (.inl i)))))
      (finestField n (j+1) (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) (j+1) (fun i=>cartanHom (c i))))+_
    rw [finest_one_circle_field,finest_one_circle_field]
    rfl

/-- All finite-parameter kernels, including their exact center normalizers, are invariant. -/
theorem historyKernel_neutral (n : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (s : ℝ) : ∀j (c : NoiseIndex n j → Circle),
    historyKernel n s j (circleFamily n b 0,freeHistory n (circleFamily n b) j (fun i=>cartanHom (c i)))=
      historyKernel n s j (1,freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c i))) := by
  intro j
  induction j with
  | zero=>
    intro c
    change SU2WilsonAveragedBlock.density n s (circleFamily n b 0,
      finestField n 0 (freeHistory n (circleFamily n b) 0 (fun i=>cartanHom (c i))))=
      SU2WilsonAveragedBlock.density n s (1,
        finestField n 0 (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) 0 (fun i=>cartanHom (c i))))
    rw [finest_circle_field,finest_one_circle_field]
    simpa only [Pi.one_apply,one_mul,map_one,circleFamily] using!
      density_cartan_twist_compatible s (1 : Link 4 n → Circle) (finestCircle n 0 c) (b 0) (b 1) (hb 0)
  | succ j ih=>
    intro c
    change SU2WilsonAveragedBlock.density (scaleIndex n (j+1)) s
      (finestField n j (freeHistory n (circleFamily n b) j (fun i=>cartanHom (c (.inl i)))),
       finestField n (j+1) (freeHistory n (circleFamily n b) (j+1) (fun i=>cartanHom (c i))))*
      historyKernel n s j (circleFamily n b 0,freeHistory n (circleFamily n b) j (fun i=>cartanHom (c (.inl i))))=_
    rw [ih,finest_circle_field,finest_circle_field]
    erw [density_cartan_twist_compatible s
      (finestCircle n j (fun i=>c (.inl i))) (finestCircle n (j+1) c)
      (b (j+1)) (b (j+2)) (hb (j+1))]
    change _=SU2WilsonAveragedBlock.density (scaleIndex n (j+1)) s
      (finestField n j (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c (.inl i)))),
       finestField n (j+1) (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) (j+1) (fun i=>cartanHom (c i))))*_
    rw [finest_one_circle_field,finest_one_circle_field]
    rfl

lemma finest_action_neutral (n j : ℕ) (b : ℕ → Fin 4 → Circle) (c : NoiseIndex n j → Circle) :
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
      (finestField n j (freeHistory n (circleFamily n b) j (fun i=>cartanHom (c i))))=
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
      (finestField n j (freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c i)))) := by
  rw [finest_circle_field,finest_one_circle_field]
  exact action_cartan_twist (finestCircle n j c) (b (j+1))

/-- Exact nonlinear neutral-sector identity for the entire classical history. -/
theorem historyAction_neutral (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (α : ℝ) (c : NoiseIndex n j → Circle) :
    historyAction n j α (circleFamily n b 0,freeHistory n (circleFamily n b) j (fun i=>cartanHom (c i)))=
      historyAction n j α (1,freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c i))) := by
  simp only [historyAction,ContinuousMap.coe_mk,finest_action_neutral,historyPenalty_neutral n b hb]

/-- Exact nonlinear neutral-sector identity for the complete normalized finite-temperature cost. -/
theorem historyCost_neutral (n j : ℕ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (β α : ℝ) (c : NoiseIndex n j → Circle) :
    historyCost n j β α (circleFamily n b 0,freeHistory n (circleFamily n b) j (fun i=>cartanHom (c i)))=
      historyCost n j β α (1,freeHistory n (fun k=>(1 : Field (scaleIndex n k))) j (fun i=>cartanHom (c i))) := by
  simp only [historyCost,ContinuousMap.coe_mk,finest_action_neutral,historyKernel_neutral n b hb]

def neutralVector (r : ℝ) : Vector:=WithLp.toLp 2 ![0,0,r]

lemma imaginary_neutralVector (r : ℝ) : imaginary (neutralVector r)=((r*Complex.I:ℂ):ℍ) := by
  apply Quaternion.ext <;> simp [imaginary,neutralVector]

/-- The actual exponential chart on the neutral Lie direction lands in the exact maximal torus. -/
lemma expChart_neutralVector (r : ℝ) : expChart (neutralVector r)=cartanHom (Circle.exp r) := by
  apply quaternion_injective
  rw [quaternion_expChart,imaginary_neutralVector,quaternion_cartanHom,Circle.coe_exp]
  simpa only [Complex.exp_eq_exp_ℂ] using! (NormedSpace.map_exp Quaternion.ofComplex
    Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional (r*Complex.I)).symm

lemma neutralVector_smul (t r : ℝ) : neutralVector (t*r)=t • neutralVector r := by
  ext i
  fin_cases i <;> simp [neutralVector]

def neutralNoise (n j : ℕ) (a : NoiseIndex n j → ℝ) : HistoryTangent n j:=fun i=>neutralVector (a i)

lemma neutral_noise_exp (n j : ℕ) (a : NoiseIndex n j → ℝ) (t : ℝ) :
    (fun i=>expChart (t • neutralNoise n j a i))=fun i=>cartanHom (Circle.exp (t*a i)) := by
  funext i
  rw [neutralNoise,←neutralVector_smul,expChart_neutralVector]

/-- Neutral Taylor coefficients agree with identity, deduced from an exact nonlinear equality. -/
theorem freeTangentAction_neutral (n j : ℕ) (α : ℝ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : NoiseIndex n j → ℝ) :
    freeTangentAction n j α (circleFamily n b) (neutralNoise n j a)=
      freeTangentAction n j α (fun k=>(1 : Field (scaleIndex n k))) (neutralNoise n j a) := by
  rw [freeTangentAction_eq_deriv2 n j α _ (circleFamily_flat n b) (circleFamily_block n b hb),
    freeTangentAction_eq_deriv2 n j α _ (fun k=>SU2WilsonAveragedLimit.action_one (scaleIndex n k))
      (fun k=>by funext l; simp [blockField])]
  have he : (fun t : ℝ=>historyAction n j α
      (circleFamily n b 0,freeRay n j (circleFamily n b) (neutralNoise n j a) t))=
      fun t : ℝ=>historyAction n j α
        (1,freeRay n j (fun k=>(1 : Field (scaleIndex n k))) (neutralNoise n j a) t) := by
    funext t
    simp only [freeRay,neutral_noise_exp]
    exact historyAction_neutral n j b hb α (fun i=>Circle.exp (t*a i))
  rw [he]

lemma rotateTangent_add (n j : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (A B : HistoryTangent n j) :
    rotateTangent n G j (A+B)=rotateTangent n G j A+rotateTangent n G j B := by
  funext i
  exact map_add _ _ _

lemma rotateTangent_sub (n j : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (A B : HistoryTangent n j) :
    rotateTangent n G j (A-B)=rotateTangent n G j A-rotateTangent n G j B := by
  funext i
  exact map_sub _ _ _

lemma freeTangentAction_parallelogram (n j : ℕ) (α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (A C : HistoryTangent n j) :
    freeTangentAction n j α B (A+C)+freeTangentAction n j α B (A-C)=
      2*(freeTangentAction n j α B A+freeTangentAction n j α B C) := by
  simp only [freeTangentAction,rotateTangent_add,rotateTangent_sub,
    fixedTangentAction_eq_hessian,iteratedFDeriv_two_apply,map_add,map_sub,
    add_apply,sub_apply]
  ring

lemma gauge_freeHistory_constant (n : ℕ) (B : ∀k,Field (scaleIndex n k)) (g : SU2)
    (hB : ∀k,WilsonDyadicGeometry.gaugeAct (fun _=>g) (B k)=B k) :
    ∀j (u : NoiseConfig n j),
      historyGaugeAct n (fun _ _=>g) j (freeHistory n B j u)=
        freeHistory n B j (fun i=>g*u i*g⁻¹) := by
  have he {k : ℕ} (u : RootConfig k) (e : Link 4 (doubleIndex k)) :=
    extendNoise_map k (fun _ v=>g*v*g⁻¹) (fun _=>by group) u e
  intro j
  induction j with
  | zero=>
    intro u
    funext e
    change g*(extendNoise n u e*B 1 e)*g⁻¹=extendNoise n (fun i=>g*u i*g⁻¹) e*B 1 e
    rw [he]
    have hb:=congrFun (hB 1) e
    change g*B 1 e*g⁻¹=B 1 e at hb
    calc
      _=(g*extendNoise n u e*g⁻¹)*(g*B 1 e*g⁻¹):=by group
      _=_:=by rw [hb]
  | succ j ih=>
    intro u
    apply Prod.ext
    · funext e
      change g*(extendNoise (scaleIndex n (j+1)) (fun i=>u (.inr i)) e*B (j+2) e)*g⁻¹=
        extendNoise (scaleIndex n (j+1)) (fun i=>g*u (.inr i)*g⁻¹) e*B (j+2) e
      rw [he]
      have hb:=congrFun (hB (j+2)) e
      change g*B (j+2) e*g⁻¹=B (j+2) e at hb
      calc
        _=(g*extendNoise (scaleIndex n (j+1)) (fun i=>u (.inr i)) e*g⁻¹)*(g*B (j+2) e*g⁻¹):=by group
        _=_:=by rw [hb]
    · exact ih (fun i=>u (.inl i))

lemma gauge_freeRay_constant (n j : ℕ) (B : ∀k,Field (scaleIndex n k)) (g : SU2)
    (hB : ∀k,WilsonDyadicGeometry.gaugeAct (fun _=>g) (B k)=B k)
    (A : HistoryTangent n j) (t : ℝ) :
    historyGaugeAct n (fun _ _=>g) j (freeRay n j B A t)=
      freeRay n j B (fun i=>adjointEquiv g (A i)) t := by
  rw [freeRay,gauge_freeHistory_constant n B g hB]
  congr 1
  funext i
  simpa only [map_smul] using (expChart_adjointEquiv g (t • A i)).symm

/-- Global stabilizers of the flat background act by actual tangent symmetries. -/
lemma freeTangentAction_adjoint (n j : ℕ) (α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (g : SU2)
    (hB : ∀k,WilsonDyadicGeometry.gaugeAct (fun _=>g) (B k)=B k) (A : HistoryTangent n j) :
    freeTangentAction n j α B (fun i=>adjointEquiv g (A i))=freeTangentAction n j α B A := by
  rw [freeTangentAction_eq_deriv2 n j α B hflat hblock,
    freeTangentAction_eq_deriv2 n j α B hflat hblock]
  have he : (fun t : ℝ=>historyAction n j α (B 0,freeRay n j B (fun i=>adjointEquiv g (A i)) t))=
      fun t : ℝ=>historyAction n j α (B 0,freeRay n j B A t) := by
    funext t
    have hc:=historyAction_gauge n j (fun _ _=>g) (fun _ _=>rfl) α (B 0) (freeRay n j B A t)
    rw [hB 0,gauge_freeRay_constant n j B g hB] at hc
    exact hc
  rw [he]

def flipElement : SU2:=SU2WilsonAveragedFlat.cartan Complex.I (by simp)

def flipVector (A : Vector) : Vector:=WithLp.toLp 2 ![-A 0,-A 1,A 2]

lemma cartan_commute (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    Commute (SU2WilsonAveragedFlat.cartan u hu) (SU2WilsonAveragedFlat.cartan v hv) := by
  apply quaternion_injective
  simp only [quaternion_mul,SU2WilsonAveragedFlat.quaternion_cartan,←Quaternion.coeComplex_mul]
  exact congrArg (fun z : ℂ=>(z:ℍ)) (mul_comm u v)

lemma gauge_cartanFamily_flip (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) (k : ℕ) :
    WilsonDyadicGeometry.gaugeAct (fun _=>flipElement) (cartanFamily n u hu k)=cartanFamily n u hu k := by
  funext l
  have hc : Commute flipElement (cartanFamily n u hu k l) :=
    cartan_commute Complex.I (u k l.2) (by simp) (hu k l.2)
  change flipElement * cartanFamily n u hu k l * flipElement⁻¹ = cartanFamily n u hu k l
  rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

lemma adjoint_flipElement (A : Vector) : adjointEquiv flipElement A=flipVector A := by
  have he:=congrArg vectorL (imaginary_adjointEquiv flipElement A)
  rw [vectorL_imaginary] at he
  refine he.trans ?_
  have hg : quaternion flipElement=(Complex.I:ℍ):=
    SU2WilsonAveragedFlat.quaternion_cartan _ _
  have hgi : quaternion (flipElement⁻¹)=-(Complex.I:ℍ):=by
    rw [SU2WilsonAveragedLinearization.quaternion_inv_star,hg,SU2WilsonAveragedFlat.star_complex]
    apply Quaternion.ext <;> simp
  rw [frame_apply,hg,hgi]
  ext i
  fin_cases i <;> simp [flipVector,imaginary,vectorL]

/-- Conjugation by the exact Cartan half-turn reverses only the two charged directions. -/
theorem freeTangentAction_flip (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ) (A : HistoryTangent n j) :
    freeTangentAction n j α (cartanFamily n u hu) (fun i=>flipVector (A i))=
      freeTangentAction n j α (cartanFamily n u hu) A := by
  have he:=freeTangentAction_adjoint n j α (cartanFamily n u hu)
    (cartanFamily_flat n u hu) (cartanFamily_block n u hu hu2) flipElement
    (gauge_cartanFamily_flip n u hu) A
  simpa only [adjoint_flipElement] using he

lemma flip_neutral_add_charged (r : ℝ) (z : ℂ) :
    flipVector (neutralVector r+chargedVector z)=neutralVector r-chargedVector z := by
  ext i
  fin_cases i <;> simp [flipVector,neutralVector,chargedVector]

/-- No mixed neutral/charged term is omitted: it vanishes by an exact global stabilizer symmetry. -/
theorem freeTangentAction_split (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (hu2 : ∀k μ,(u (k+1) μ)^2=u k μ)
    (a : NoiseIndex n j → ℝ) (z : NoiseIndex n j → ℂ) :
    freeTangentAction n j α (cartanFamily n u hu) (neutralNoise n j a+chargedNoise n j z)=
      freeTangentAction n j α (cartanFamily n u hu) (neutralNoise n j a)+
      freeTangentAction n j α (cartanFamily n u hu) (chargedNoise n j z) := by
  have hp:=freeTangentAction_parallelogram n j α (cartanFamily n u hu) (neutralNoise n j a) (chargedNoise n j z)
  have hf:=freeTangentAction_flip n j α u hu hu2 (neutralNoise n j a+chargedNoise n j z)
  have he : (fun i=>flipVector ((neutralNoise n j a+chargedNoise n j z) i))=
      neutralNoise n j a-chargedNoise n j z := by
    funext i
    exact flip_neutral_add_charged (a i) (z i)
  rw [he] at hf
  linarith only [hp,hf]

/-- Complete three-color real-space identity, with a background-independent neutral part. -/
theorem freeTangentAction_color_decomposition (n j : ℕ) (α : ℝ) (b : ℕ → Fin 4 → Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : NoiseIndex n j → ℝ) (z : NoiseIndex n j → ℂ) :
    freeTangentAction n j α (circleFamily n b) (neutralNoise n j a+chargedNoise n j z)=
      freeTangentAction n j α (fun k=>(1 : Field (scaleIndex n k))) (neutralNoise n j a)+
      (1/2:ℝ)*(MaxwellAveragedBackground.energy (fun μ=>(b (j+1) μ:ℂ)^2) (finestAmplitude n j z)+
        α*chargedPenalty n (fun k μ=>(b k μ:ℂ)) j z) := by
  have hscale (k : ℕ) (μ : Fin 4) : (b (k+1) μ:ℂ)^2=(b k μ:ℂ):=by
    simpa only [Circle.coe_pow] using congrArg (fun w : Circle=>(w:ℂ)) (hb k μ)
  rw [show circleFamily n b=cartanFamily n (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) from rfl,
    freeTangentAction_split n j α _ _ hscale,freeTangentAction_charged n j α _ _ hscale]
  change _+_=_+_
  erw [freeTangentAction_neutral n j α b hb]

/-- One neutral real coordinate and the two charged real coordinates, with the actual axis order. -/
def colorEquiv : Vector ≃ᵐ ℝ × ℂ:=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3=>ℝ) 2).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin 2=>ℝ) (Equiv.swap 0 1)).trans
          Complex.measurableEquivPi.symm)))

lemma measurePreserving_colorEquiv : MeasurePreserving colorEquiv volume volume := by
  have hq:= (Complex.volume_preserving_equiv_pi.symm).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 2=>ℝ) (Equiv.swap 0 1))
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod hq).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3=>ℝ) 2).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

lemma colorEquiv_apply (A : Vector) : colorEquiv A=(A 2,(A 1:ℂ)+(A 0:ℂ)*Complex.I) := by
  rfl

def joinColor (r : ℝ) (z : ℂ) : Vector:=WithLp.toLp 2 ![z.im,z.re,r]

lemma colorEquiv_symm (p : ℝ × ℂ) : colorEquiv.symm p=joinColor p.1 p.2 := by
  apply colorEquiv.injective
  rw [colorEquiv.apply_symm_apply,colorEquiv_apply]
  apply Prod.ext
  · rfl
  · apply Complex.ext <;> simp [joinColor]

/-- The true product Lebesgue measure splits into one neutral and two charged colors, with no factor. -/
theorem integral_joinColor {ι : Type*} [Fintype ι] (F : (ι → Vector) → ℝ) :
    (∫A : ι → Vector,F A)=
      ∫p : (ι → ℝ) × (ι → ℂ),F (fun i=>joinColor (p.1 i) (p.2 i)) := by
  let e : (ι → Vector) ≃ᵐ (ι → ℝ) × (ι → ℂ):=
    (MeasurableEquiv.piCongrRight (fun _ : ι=>colorEquiv)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℂ ι)
  have hm : MeasurePreserving e volume volume:=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℂ ι).comp
      (measurePreserving_pi (fun _ : ι=>(volume : Measure Vector)) (fun _=>volume)
        (fun _=>measurePreserving_colorEquiv))
  have he (p : (ι → ℝ) × (ι → ℂ)) : e.symm p=(fun i=>joinColor (p.1 i) (p.2 i)) := by
    funext i
    exact colorEquiv_symm (p.1 i,p.2 i)
  simpa only [he] using (hm.symm.integral_comp' F).symm

lemma joinColor_eq (r : ℝ) (z : ℂ) : joinColor r z=neutralVector r+SU2WilsonAveragedFlat.chargedVector z := by
  ext i
  fin_cases i <;> simp [joinColor,neutralVector,SU2WilsonAveragedFlat.chargedVector]

lemma joinColor_noise (n j : ℕ) (a : NoiseIndex n j → ℝ) (z : NoiseIndex n j → ℂ) :
    (fun i=>joinColor (a i) (z i))=neutralNoise n j a+chargedNoise n j z := by
  funext i
  exact joinColor_eq (a i) (z i)

def chargedTangentAction (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) (z : NoiseIndex n j → ℂ) : ℝ:=
  (1/2:ℝ)*(MaxwellAveragedBackground.energy (fun μ=>(u (j+1) μ)^2) (finestAmplitude n j z)+α*chargedPenalty n u j z)

def chargedPartition (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : ℝ:=
  ∫z : NoiseIndex n j → ℂ,Real.exp (-chargedTangentAction n j α u z)

def neutralPartition (n j : ℕ) (α : ℝ) : ℝ:=
  ∫a : NoiseIndex n j → ℝ,Real.exp (-freeTangentAction n j α
    (fun k=>(1 : SU2WilsonAveragedBlock.Field (scaleIndex n k))) (neutralNoise n j a))

lemma circleFamily_one (n : ℕ) : circleFamily n (fun _ _=>1)=(fun k=>(1 : SU2WilsonAveragedBlock.Field (scaleIndex n k))) := by
  funext k e
  exact cartanHom.map_one

/-- The actual full Gaussian prefactor factors with the exact product Lebesgue measure. -/
theorem historyTangentPartition_color_factorization {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    historyTangentPartition n j α (circleFamily n b 0)=
      neutralPartition n j α*chargedPartition n j α (fun k μ=>(b k μ:ℂ)) := by
  rw [←freeTangentPartition_eq hα n j (circleFamily n b) (circleFamily_flat n b 0),
    integral_joinColor (fun A=>Real.exp (-freeTangentAction n j α (circleFamily n b) A))]
  simp_rw [joinColor_noise,freeTangentAction_color_decomposition n j α b hb,neg_add,Real.exp_add]
  exact integral_prod_mul
    (fun a : NoiseIndex n j → ℝ=>Real.exp (-freeTangentAction n j α
      (fun k=>(1 : SU2WilsonAveragedBlock.Field (scaleIndex n k))) (neutralNoise n j a)))
    (fun z : NoiseIndex n j → ℂ=>Real.exp (-chargedTangentAction n j α (fun k μ=>(b k μ:ℂ)) z))

lemma neutralPartition_pos {α : ℝ} (hα : 0<α) (n j : ℕ) : 0<neutralPartition n j α := by
  have hb : ∀k μ,((fun _ _=>1 : ℕ → Fin 4 → Circle) (k+1) μ)^2=1:=by intros;simp
  have he:=historyTangentPartition_color_factorization hα n j (fun _ _=>1) hb
  rw [circleFamily_one] at he
  have hz:=historyTangentPartition_pos hα n j 1 (SU2WilsonAveragedLimit.action_one n)
  have hc : 0≤chargedPartition n j α (fun _ _=>1):=integral_nonneg (fun _=>(Real.exp_pos _).le)
  rw [he] at hz
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hc)) hz

lemma chargedPartition_pos {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    0<chargedPartition n j α (fun k μ=>(b k μ:ℂ)) := by
  have hz:=historyTangentPartition_pos hα n j (circleFamily n b 0) (circleFamily_flat n b 0)
  rw [historyTangentPartition_color_factorization hα n j b hb] at hz
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (neutralPartition_pos hα n j).le (not_lt.mp hn))) hz

/-- Background-independent neutral determinants cancel in the actual Haar tangent ratio. -/
theorem historyTangentPartition_ratio_charged {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    historyTangentPartition n j α (circleFamily n b 0)/historyTangentPartition n j α 1=
      chargedPartition n j α (fun k μ=>(b k μ:ℂ))/chargedPartition n j α (fun _ _=>1) := by
  have hi:=historyTangentPartition_color_factorization hα n j (fun _ _=>1) (by intros;simp)
  rw [circleFamily_one] at hi
  rw [historyTangentPartition_color_factorization hα n j b hb,hi]
  exact mul_div_mul_left _ _ (neutralPartition_pos hα n j).ne'

/-- The actual finite-depth free-energy limit contains exactly the complete charged Gaussian ratio. -/
theorem tendsto_generatedFreeEnergy_charged {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    Tendsto (fun t : ℝ=>generatedFreeEnergy n j ((t^2)⁻¹) α (circleFamily n b 0))
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (-Real.log (chargedPartition n j α (fun k μ=>(b k μ:ℂ))/chargedPartition n j α (fun _ _=>1)))) := by
  rw [←historyTangentPartition_ratio_charged hα n j b hb]
  exact tendsto_generatedFreeEnergy_history_flat hα n j (circleFamily n b 0) (circleFamily_flat n b 0)

lemma integrable_charged_density {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    Integrable (fun z : NoiseIndex n j → ℂ=>Real.exp (-chargedTangentAction n j α (fun k μ=>(b k μ:ℂ)) z)) := by
  by_contra hn
  have hz:=chargedPartition_pos hα n j b hb
  unfold chargedPartition at hz
  rw [integral_undef hn] at hz
  exact lt_irrefl _ hz

lemma integrable_neutral_density {α : ℝ} (hα : 0<α) (n j : ℕ) :
    Integrable (fun a : NoiseIndex n j → ℝ=>Real.exp (-freeTangentAction n j α
      (fun k=>(1 : SU2WilsonAveragedBlock.Field (scaleIndex n k))) (neutralNoise n j a))) := by
  by_contra hn
  have hz:=neutralPartition_pos hα n j
  unfold neutralPartition at hz
  rw [integral_undef hn] at hz
  exact lt_irrefl _ hz

/-- Explicit nonvacuous compatible constant Cartan roots at every scale. -/
def circleRoots (θ : Fin 4 → ℝ) (k : ℕ) (μ : Fin 4) : Circle:=Circle.exp (θ μ/(2:ℝ)^k)

lemma circleRoots_square (θ : Fin 4 → ℝ) (k : ℕ) (μ : Fin 4) :
    (circleRoots θ (k+1) μ)^2=circleRoots θ k μ := by
  have he : θ μ/(2:ℝ)^(k+1)+θ μ/(2:ℝ)^(k+1)=θ μ/(2:ℝ)^k := by
    rw [pow_succ]
    field_simp
    ring
  simp only [circleRoots,pow_two,←Circle.exp_add,he]

lemma extendFree_tree {W : Type*} [Zero W] (n : ℕ) (a : RootIndex n → W)
    (e : Link 4 (doubleIndex n)) (he : IsTree e) : extendFree n a e=0 := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rw [extendFree_index]
  rcases s with (l|l)|i
  · rfl
  · exact False.elim (not_isTree_second l (by simpa only [blockIndexEquiv_second] using he))
  · dsimp only
    rw [dite_eq_left (by simpa only [blockIndexEquiv_unused] using he)]

lemma connector_variation_of_tree_zero {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (hA : ∀e,IsTree e → A e=0)
    (t : ℝ) (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    connector (SU2WilsonAveragedFlat.variation u hu A t) x ε=
      connector (fun e=>SU2WilsonAveragedFlat.cartan (u e.2) (hu e.2)) x ε := by
  rw [SU2WilsonAveragedLinearization.connector_eq_coordinateGauge,
    SU2WilsonAveragedLinearization.connector_eq_coordinateGauge]
  have he:=coordinateGauge_congr (SU2WilsonAveragedFlat.variation u hu A t)
    (fun e=>SU2WilsonAveragedFlat.cartan (u e.2) (hu e.2)) (fun e he=>by
      simp only [SU2WilsonAveragedFlat.variation,hA e he,chargedVector_zero,
        smul_zero,expChart_zero,one_mul])
  exact congrFun he _

/-- On the actual rooted amplitudes, every connector derivative vanishes, rather than being dropped. -/
lemma connectorSum_of_tree_zero {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (hA : ∀e,IsTree e → A e=0)
    (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    SU2WilsonAveragedFlat.connectorSum u A x ε=0 := by
  have hd:=SU2WilsonAveragedFlat.hasDerivAt_walk u hu (SU2WilsonAveragedFlat.variation u hu A) A
    (SU2WilsonAveragedFlat.variation_zero u hu A) (SU2WilsonAveragedFlat.hasDerivAt_variation u hu A)
    (doubleSite x) (directions ε)
  have hc : (fun t : ℝ=>quaternion (walk (SU2WilsonAveragedFlat.variation u hu A t) (doubleSite x) (directions ε)))=
      fun _ : ℝ=>quaternion (connector (fun e=>SU2WilsonAveragedFlat.cartan (u e.2) (hu e.2)) x ε) := by
    funext t
    exact congrArg quaternion (connector_variation_of_tree_zero u hu A hA t x ε)
  have hz : SU2WilsonAveragedFlat.charged (SU2WilsonAveragedFlat.connectorSum u A x ε)*
      (SU2WilsonAveragedFlat.walkBackground u (directions ε):ℍ)=0 := by
    unfold SU2WilsonAveragedFlat.connectorSum
    rw [←hd.deriv,hc]
    simp only [deriv_const]
  have hn:=congrArg norm hz
  rw [norm_mul,SU2WilsonAveragedFlat.norm_charged,SU2WilsonAveragedFlat.norm_complex,
    SU2WilsonAveragedFlat.norm_walkBackground u hu,mul_one,norm_zero] at hn
  exact norm_eq_zero.mp hn

/-- The actual anchored derivative equals the full translate average on these tree-fixed coordinates. -/
theorem block_of_tree_zero {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀μ,‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (hA : ∀e,IsTree e → A e=0) :
    SU2WilsonAveragedFlat.block u A=MaxwellAveragedBackground.block (fun μ=>(u μ)^2) A := by
  rw [SU2WilsonAveragedFlat.block_eq_sub_gradient]
  have hc : SU2WilsonAveragedFlat.connectorMean u A=0 := by
    funext x
    simp only [SU2WilsonAveragedFlat.connectorMean,connectorSum_of_tree_zero u hu A hA,
      sum_const_zero,mul_zero,Pi.zero_apply]
  rw [hc]
  funext l
  simp only [Pi.sub_apply,MaxwellAveragedBackground.gradient,Pi.zero_apply,mul_zero,sub_zero]

lemma finestAmplitude_tree {W : Type*} [Zero W] (n j : ℕ) (a : NoiseIndex n j → W)
    (e : Link 4 (scaleIndex n (j+1))) (he : IsTree e) : finestAmplitude n j a e=0 := by
  cases j with
  | zero=>exact extendFree_tree n a e he
  | succ j=>exact extendFree_tree (scaleIndex n (j+1)) (fun i=>a (.inr i)) e he

/-- The complete charged mismatch in the actual chart is exactly the full translate average. -/
theorem chargedMismatch_eq_unanchored (n j : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀k μ,‖u k μ‖=1) (a : NoiseIndex n j → ℂ) :
    chargedMismatch n j u a=
      ∑l : Link 4 (scaleIndex n j),‖parentAmplitude n j a l-
        MaxwellAveragedBackground.block (fun μ=>(u (j+1) μ)^2) (finestAmplitude n j a) l‖^2 := by
  have he:=block_of_tree_zero (n:=scaleIndex n j) (u (j+1)) (hu (j+1)) (finestAmplitude n j a)
    (finestAmplitude_tree n j a)
  unfold chargedMismatch
  rw [he]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCartanJets
