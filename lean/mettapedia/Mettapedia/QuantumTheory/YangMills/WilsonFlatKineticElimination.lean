import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticComparison
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCoercivity
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussian
import Mettapedia.Analysis.HilbertQuadraticElimination

/-!
# All-flat rooted Gaussian elimination for the actual Wilson block

The actual three-color rooted Haar coordinates give a real row operator
containing the finest Wilson curl and every parent-child mismatch. Its
squared norm is the genuine joint Hessian at every flat retained field.
The unchanged normalized-kernel cost has exactly half this norm as its
pointwise thermal tangent. No Cartan frame or trivial winding is required.

Orthogonal projection eliminates every finer rooted variable exactly.
The Gaussian integral retains the complete background-dependent tangent
partition. Its Schur cost is at least alpha/(2(alpha+32)) times the coarse
covariant Wilson curvature, uniformly in volume and elimination depth.
For alpha at least four one may use the coefficient 1/18. Adding the next soft
block tangent gives a root-coordinate gap of four times the existing
uniformConditionalRate(4), and two times that rate under any selected
leading plaquette-curvature tilt of strength at most 1/64.

These are complete leading Gaussian comparisons and a pointwise joint-cost
limit. They do not assert a volume-uniform marginal Laplace error, a
finite-beta generated Hessian bound, a curved or spatially weighted reserve,
a normalized nonlinear source moment, or payment of bad-field regions.
The background partition is not replaced by the identity partition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticElimination
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedClassical
open SU2WilsonAveragedPaths SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedLaplace WilsonFlatKineticComparison
open WilsonConditionalCoercivity

private instance : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

/-! ## Physical rooted coordinates and the actual block derivative -/

/-- Physical left tangents on the 49 actual free links per cell; tree tangents vanish. -/
def rootJet (n : ℕ) (a : Tangent n) : Link 4 (doubleIndex n) → ℍ :=
  rootedExtension n (fun i => imaginary (a i))

lemma rootJet_re_zero (n : ℕ) (a : Tangent n) (e : Link 4 (doubleIndex n)) :
    (rootJet n a e).re=0 := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|j
  all_goals simp only [rootJet,rootedExtension,Equiv.symm_apply_apply]
  · rfl
  · exact imaginary_re _
  · split_ifs
    · rfl
    · exact imaginary_re _

lemma imaginary_rootJet (n : ℕ) (a : Tangent n) :
    (fun e => imaginary (vectorL (rootJet n a e)))=rootJet n a := by
  funext e
  rw [imaginary_vectorL]
  apply Quaternion.ext
  · exact (rootJet_re_zero n a e).symm
  · rfl
  · rfl
  · rfl

/-- The rooted tangent realizes the existing nonlinear Haar chart exactly along every real ray. -/
lemma rootVariation_eq (n : ℕ) (V : Field n) (a : Tangent n) (t : ℝ) :
    leftVariation (referenceLift V) (rootJet n a) t = rootedChart n V (t • a) := by
  rw [rootedChart,rootedSection_eq_extendNoise]
  funext e
  change expChart (t • vectorL (rootJet n a e))*referenceLift V e =
    extendNoise n (fun i => expChart ((t • a) i)) e*referenceLift V e
  congr 1
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|j
  · simp only [rootJet,rootedExtension,Equiv.symm_apply_apply,vectorL.map_zero,
      smul_zero,expChart_zero,extendNoise_index]
  · simp only [rootJet,rootedExtension,Equiv.symm_apply_apply,vectorL_imaginary,
      extendNoise_index,Pi.smul_apply]
  · simp only [rootJet,rootedExtension,Equiv.symm_apply_apply,extendNoise_index]
    split_ifs <;> simp only [vectorL.map_zero,smul_zero,expChart_zero,vectorL_imaginary,Pi.smul_apply]

/-- The independent-root counting mass has its exact physical normalization. -/
lemma rootJet_mass (n : ℕ) (a : Tangent n) :
    countingMass (rootJet n a)=SU2HaarLaplace.coordinateMass a := by
  unfold countingMass rootJet
  rw [rootedExtension_mass]
  simp only [norm_imaginary,SU2HaarLaplace.coordinateMass]

def rootJetL (n : ℕ) : Tangent n →ₗ[ℝ] (Link 4 (doubleIndex n) → ℍ) where
  toFun := rootJet n
  map_add' a b := by
    funext e
    obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
    rcases s with (l|l)|j
    all_goals simp only [rootJet,rootedExtension,Equiv.symm_apply_apply,Pi.add_apply]
    · simp only [add_zero]
    · exact map_add _ _ _
    · split_ifs <;> simp only [map_add,add_zero]
  map_smul' r a := by
    funext e
    obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
    rcases s with (l|l)|j
    all_goals simp only [rootJet,rootedExtension,Equiv.symm_apply_apply,Pi.smul_apply,RingHom.id_apply]
    · simp only [smul_zero]
    · exact map_smul _ _ _
    · split_ifs <;> simp only [map_smul,smul_zero]

/-- The actual polar-block derivative in the rooted physical coordinates. -/
def rootBlockL (n : ℕ) (V : Field n) : Tangent n →ₗ[ℝ] (Link 4 n → ℍ) where
  toFun a l := (fderiv ℝ (fun b : Tangent n => mean (rootedChart n V b) l) 0) a *
    star (quaternion (V l))
  map_add' a b := by funext l; simp only [map_add,add_mul,Pi.add_apply]
  map_smul' r a := by funext l; simp only [map_smul,smul_mul_assoc,Pi.smul_apply,RingHom.id_apply]

/-- The linear map is the derivative of the actual polar block at the flat rooted reference. -/
lemma blockDerivative_rootJet (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (a : Tangent n) :
    blockDerivative (referenceLift V) (rootJet n a) = rootBlockL n V a := by
  have hf : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift V)=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hV,mul_zero]
  funext l
  have hd := block_hasDerivAt_of_flat (leftVariation (referenceLift V) (rootJet n a))
    (contDiffAt_leftVariation _ _) (by rwa [leftVariation_zero]) l
  have hm : HasDerivAt (fun t : ℝ => mean (rootedChart n V (t • a)) l)
      ((fderiv ℝ (fun b : Tangent n => mean (rootedChart n V b) l) 0) a) 0 := by
    have hc := ((contDiff_mean_rootedChart n V l).differentiable (by simp)).differentiableAt (x:=0) |>.hasFDerivAt
    have hc' : HasFDerivAt (fun b : Tangent n => mean (rootedChart n V b) l)
        (fderiv ℝ (fun b : Tangent n => mean (rootedChart n V b) l) 0) ((fun t : ℝ => t • a) 0) := by
      simpa only [zero_smul] using hc
    simpa only [Function.comp_def,id_eq,one_smul] using
      hc'.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℝ)).smul_const a)
  unfold blockDerivative leftJet rootBlockL
  dsimp only
  rw [hd.deriv]
  simp_rw [rootVariation_eq]
  rw [hm.deriv]
  congr 2
  rw [zero_smul,rootedChart_zero,block_eq_blockField_of_flat _ hf,blockField_referenceLift]

/-! ## The complete real row operator -/

/-- Retained and every integrated rooted variable use the actual three real Lie directions. -/
abbrev Input (n j : ℕ) := (Link 4 n → Vector) × HistoryTangent n j

def pullL {ι κ E : Type*} [AddCommGroup E] [Module ℝ E] (f : ι → κ) :
    (κ → E) →ₗ[ℝ] (ι → E) := LinearMap.pi (fun i => LinearMap.proj (f i))

def oldL (n j : ℕ) : Input n (j+1) →ₗ[ℝ] Input n j :=
  (LinearMap.fst ℝ _ _).prod ((pullL Sum.inl).comp (LinearMap.snd ℝ _ _))

def newL (n j : ℕ) : Input n (j+1) →ₗ[ℝ] Tangent (scaleIndex n (j+1)) :=
  (pullL Sum.inr).comp (LinearMap.snd ℝ _ _)

def finestL (n : ℕ) (j : ℕ) : HistoryTangent n j →ₗ[ℝ] (Link 4 (scaleIndex n (j+1)) → ℍ) :=
  match j with
  | 0 => rootJetL n
  | j+1 => (rootJetL (scaleIndex n (j+1))).comp (pullL Sum.inr)

def retainedL (n j : ℕ) : Input n j →ₗ[ℝ] (Link 4 n → ℍ) :=
  (LinearMap.pi (fun l => imaginary.comp (LinearMap.proj l))).comp (LinearMap.fst ℝ _ _)

lemma retainedL_apply (n j : ℕ) (z : Input n j) :
    retainedL n j z=(fun l => imaginary (z.1 l)) := rfl

def historyJets (n : ℕ) : (j : ℕ) → Input n j → JetHistory n (j+1)
  | 0,z => (rootJet n z.2, fun l => imaginary (z.1 l))
  | j+1,z => (rootJet (scaleIndex n (j+1)) (fun i => z.2 (.inr i)),
      historyJets n j (z.1,fun i => z.2 (.inl i)))

lemma historyJets_finest (n j : ℕ) (z : Input n j) :
    jetFinest n (j+1) (historyJets n j z)=finestL n j z.2 := by cases j <;> rfl

lemma historyJets_coarse (n : ℕ) : ∀ j (z : Input n j),
    jetCoarse n (j+1) (historyJets n j z)=retainedL n j z := by
  intro j
  induction j with
  | zero => intro z; rfl
  | succ j ih => intro z; exact ih (z.1,fun i => z.2 (.inl i))

lemma historyJets_pure (n : ℕ) : ∀ j (z : Input n j),PureHistory n (j+1) (historyJets n j z) := by
  intro j
  induction j with
  | zero => intro z; exact ⟨rootJet_re_zero _ _,fun l => imaginary_re _⟩
  | succ j ih => intro z; exact ⟨rootJet_re_zero _ _,ih _⟩

open _root_.Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussian (PenaltyRow penaltyRowFintype RowIndex)

def penaltyL (n : ℕ) (V : Field n) : (j : ℕ) → Input n j →ₗ[ℝ] (PenaltyRow n j → ℍ)
  | 0 => retainedL n 0 - (rootBlockL n V).comp (LinearMap.snd ℝ _ _)
  | j+1 => LinearMap.pi (fun r => Sum.elim
      (fun l => (LinearMap.proj l).comp
        ((finestL n j).comp ((pullL Sum.inl).comp (LinearMap.snd ℝ _ _)) -
          (rootBlockL (scaleIndex n (j+1)) (referenceFamily n V (j+1))).comp (newL n j)))
      (fun r => (LinearMap.proj r).comp ((penaltyL n V j).comp (oldL n j))) r)

lemma referenceFamily_flat (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∀ k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (referenceFamily n V k)=0 := by
  intro k
  induction k with
  | zero => exact hV
  | succ k ih =>
    change SU2WilsonAssembly.ScaleTwo.totalAction _ (referenceLift (referenceFamily n V k))=0
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,ih,mul_zero]

lemma sum_penaltyL (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∀ j (z : Input n j), (∑ r,‖penaltyL n V j z r‖^2)=
      jetPenalty n (referenceFamily n V) (j+1) (historyJets n j z) := by
  have hflat := referenceFamily_flat n V hV
  intro j
  induction j with
  | zero =>
    intro z
    simp only [jetPenalty,historyJets,jetMismatch,jetFinest,referenceFamily,zero_add]
    rw [blockDerivative_rootJet n V hV]
    rfl
  | succ j ih =>
    intro z
    change (∑ r : Link 4 (scaleIndex n (j+1)) ⊕ PenaltyRow n j, ‖penaltyL n V (j+1) z r‖^2)=_
    rw [Fintype.sum_sum_type]
    simp only [penaltyL,LinearMap.pi_apply,Sum.elim_inl,Sum.elim_inr,LinearMap.comp_apply,
      LinearMap.proj_apply,LinearMap.sub_apply,Pi.sub_apply,ih]
    change countingMass (finestL n j (fun i => z.2 (.inl i)) -
      rootBlockL (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i => z.2 (.inr i))) +
      jetPenalty n (referenceFamily n V) (j+1) (historyJets n j (oldL n j z)) = _
    simp only [jetPenalty,jetMismatch,historyJets,historyJets_finest]
    rw [show referenceFamily n V (j+2)=referenceLift (referenceFamily n V (j+1)) from rfl,
      blockDerivative_rootJet _ _ (hflat (j+1))]
    exact add_comm _ _

def curlL {n : ℕ} (B : Field n) : (Link 4 n → ℍ) →ₗ[ℝ] (Plaquette 4 n → ℍ) where
  toFun := fieldCurl B
  map_add' a b := by funext p; exact fieldCurl_add B a b p
  map_smul' r a := by
    funext p
    simp only [fieldCurl,Pi.smul_apply,adjointAction_smul,RingHom.id_apply,smul_add,smul_sub]

abbrev Rows (n j : ℕ) := PiLp 2 (fun _ : RowIndex n j => ℍ)

def rowL (n j : ℕ) (α : ℝ) (V : Field n) : Input n j →ₗ[ℝ] Rows n j :=
  (WithLp.linearEquiv 2 ℝ (RowIndex n j → ℍ)).symm.toLinearMap.comp
    (LinearMap.pi (fun r => Sum.elim
      (fun p => (LinearMap.proj p).comp
        ((curlL (referenceFamily n V (j+1))).comp ((finestL n j).comp (LinearMap.snd ℝ _ _))))
      (fun k => Real.sqrt α • ((LinearMap.proj k).comp (penaltyL n V j))) r))

/-- The real row norm retains the complete finest curvature and every actual soft mismatch. -/
lemma rowL_norm_sq {α : ℝ} (hα : 0≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (z : Input n j) :
    ‖rowL n j α V z‖^2=fieldEnergy (referenceFamily n V (j+1)) (jetFinest n (j+1) (historyJets n j z)) +
      α*jetPenalty n (referenceFamily n V) (j+1) (historyJets n j z) := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  simp only [rowL,LinearMap.comp_apply,LinearEquiv.coe_coe,WithLp.coe_symm_linearEquiv,
    LinearMap.pi_apply,Sum.elim_inl,Sum.elim_inr,LinearMap.proj_apply,LinearMap.snd_apply,
    LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt hα,←Finset.mul_sum,historyJets_finest]
  rw [sum_penaltyL n V hV]
  rfl

/-- The physical coarse curvature lower bound precedes volume, depth and every flat retained field. -/
lemma rowL_coercivity {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (z : Input n j) :
    MaxwellAveragedSoft.softRate α*fieldEnergy V (retainedL n j z) ≤ ‖rowL n j α V z‖^2 := by
  rw [rowL_norm_sq hα.le n j V hV]
  have h := uniform_reference_history_coercivity hα n V hV (j+1) (historyJets n j z) (historyJets_pure n j z)
  rwa [historyJets_coarse] at h

/-! ## Exact Gaussian elimination -/

/-- Elimination varies every finer rooted noise while retaining the entire physical coarse tangent. -/
def noiseRows (n j : ℕ) (α : ℝ) (V : Field n) : HistoryTangent n j →ₗ[ℝ] Rows n j :=
  (rowL n j α V).comp (LinearMap.inr ℝ _ _)

def retainedRows (n j : ℕ) (α : ℝ) (V : Field n) : (Link 4 n → Vector) →ₗ[ℝ] Rows n j :=
  (rowL n j α V).comp (LinearMap.inl ℝ _ _)

lemma rowL_split (n j : ℕ) (α : ℝ) (V : Field n) (A : Link 4 n → Vector) (a : HistoryTangent n j) :
    rowL n j α V (A,a)=noiseRows n j α V a+retainedRows n j α V A := by
  change rowL n j α V (A,a)=rowL n j α V (0,a)+rowL n j α V (A,0)
  rw [←map_add]
  congr 1
  simp

/-- The full real Gaussian Schur cost, including every root, color, winding and intermediate mismatch. -/
def generatedQuadratic (n j : ℕ) (α : ℝ) (V : Field n) (A : Link 4 n → Vector) : ℝ :=
  Mettapedia.Analysis.HilbertQuadraticElimination.eliminated (noiseRows n j α V) (retainedRows n j α V A)/2

/-- Uniform all-flat Schur coercivity after eliminating every finer root coordinate. -/
theorem generatedQuadratic_lower {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Link 4 n → Vector) :
    MaxwellAveragedSoft.softRate α/2*fieldEnergy V (fun l => imaginary (A l)) ≤ generatedQuadratic n j α V A := by
  have h := Mettapedia.Analysis.HilbertQuadraticElimination.lower_eliminated (noiseRows n j α V) (retainedRows n j α V A)
    (c:=MaxwellAveragedSoft.softRate α*fieldEnergy V (fun l => imaginary (A l)))
    (fun a => by simpa only [←rowL_split,retainedL_apply] using rowL_coercivity hα n j V hV (A,a))
  unfold generatedQuadratic
  linarith only [h]

lemma integral_generatedQuadratic (n j : ℕ) (α : ℝ) (V : Field n) (A : Link 4 n → Vector) :
    (∫ a : HistoryTangent n j, Real.exp (-‖rowL n j α V (A,a)‖^2/2)) =
      Real.exp (-generatedQuadratic n j α V A)*
        (∫ a : HistoryTangent n j, Real.exp (-‖noiseRows n j α V a‖^2/2)) := by
  simp_rw [rowL_split]
  simpa only [generatedQuadratic,neg_div] using Mettapedia.Analysis.HilbertQuadraticElimination.integral_elimination (noiseRows n j α V) (retainedRows n j α V A) (volume : Measure (HistoryTangent n j))

/-! ## Genuine joint Hessians and normalized-kernel tangents -/

lemma finest_fixedRay_eq (n j : ℕ) (V : Field n) (a : HistoryTangent n j) (t : ℝ) :
    finestField n j (fixedRay n j V a t)=
      leftVariation (referenceFamily n V (j+1)) (finestL n j a) t := by
  cases j with
  | zero => exact (rootVariation_eq n V a t).symm
  | succ j => exact (rootVariation_eq (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i => a (.inr i)) t).symm


lemma curvatureJet_leftVariation {n : ℕ} (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (D : Link 4 n → ℍ)
    (hD : ∀ e,(D e).re=0) :
    curvatureJet (leftVariation V D)=fieldEnergy V D := by
  rw [curvatureJet_eq_fieldEnergy _ (contDiffAt_leftVariation _ _)
    (by rwa [leftVariation_zero]),leftVariation_zero]
  congr 1
  funext e
  exact leftJet_leftVariation V D hD e

lemma finestL_re_zero (n j : ℕ) (a : HistoryTangent n j) :
    ∀ e,(finestL n j a e).re=0 := by
  cases j <;> exact rootJet_re_zero _ _

lemma historyWilsonJet_eq (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (a : HistoryTangent n j) :
    historyWilsonJet n j (fixedRay n j V a)=fieldEnergy (referenceFamily n V (j+1)) (finestL n j a) := by
  change curvatureJet (fun t => finestField n j (fixedRay n j V a t))=_
  simp_rw [finest_fixedRay_eq]
  exact curvatureJet_leftVariation _ (referenceFamily_flat n V hV (j+1)) _ (finestL_re_zero n j a)

lemma historyPenaltyJet_eq (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∀ j (z : Input n j), historyPenaltyJet n j
      (leftVariation V (retainedL n j z)) (fixedRay n j V z.2) =
        jetPenalty n (referenceFamily n V) (j+1) (historyJets n j z) := by
  intro j
  induction j with
  | zero =>
    intro z
    change softJetEnergy (leftVariation V (retainedL n 0 z))
      (rootedChart n V ∘ (fun t : ℝ => t • z.2))=_
    have he : (rootedChart n V ∘ (fun t : ℝ => t • z.2)) =
        leftVariation (referenceLift V) (rootJet n z.2) := by
      funext t; exact (rootVariation_eq n V z.2 t).symm
    rw [he]
    have h := softJetEnergy_leftVariation (referenceLift V)
      (referenceFamily_flat n V hV 1) (retainedL n 0 z)
      (fun l => imaginary_re _) (rootJet n z.2)
    rw [blockField_referenceLift] at h
    simpa only [jetPenalty,jetMismatch,historyJets,jetFinest,zero_add,referenceFamily,retainedL_apply] using h
  | succ j ih =>
    intro z
    change softJetEnergy (fun t => finestField n j (fixedRay n j V (fun i => z.2 (.inl i)) t))
      (fun t => finestField n (j+1) (fixedRay n (j+1) V z.2 t)) +
      historyPenaltyJet n j (leftVariation V (retainedL n (j+1) z))
        (fixedRay n j V (fun i => z.2 (.inl i))) = _
    simp_rw [finest_fixedRay_eq]
    have h := softJetEnergy_leftVariation (referenceLift (referenceFamily n V (j+1)))
      (referenceFamily_flat n V hV (j+2)) (finestL n j (fun i => z.2 (.inl i)))
      (finestL_re_zero _ _ _) (finestL n (j+1) z.2)
    rw [blockField_referenceLift] at h
    change softJetEnergy (leftVariation (referenceFamily n V (j+1)) (finestL n j (fun i => z.2 (.inl i))))
      (leftVariation (referenceLift (referenceFamily n V (j+1))) (finestL n (j+1) z.2)) + _ = _
    rw [h]
    have ih' := ih (z.1,fun i => z.2 (.inl i))
    change historyPenaltyJet n j (leftVariation V (retainedL n (j+1) z))
      (fixedRay n j V (fun i => z.2 (.inl i)))=_ at ih'
    rw [ih']
    change countingMass (finestL n j (fun i => z.2 (.inl i)) -
        blockDerivative (referenceLift (referenceFamily n V (j+1))) (finestL n (j+1) z.2)) +
      jetPenalty n (referenceFamily n V) (j+1) (historyJets n j (z.1,fun i => z.2 (.inl i))) =
      jetPenalty n (referenceFamily n V) (j+1) (historyJets n j (z.1,fun i => z.2 (.inl i))) +
        countingMass (jetFinest n (j+1) (historyJets n j (z.1,fun i => z.2 (.inl i))) -
          blockDerivative (referenceLift (referenceFamily n V (j+1))) (finestL n (j+1) z.2))
    rw [historyJets_finest]
    exact add_comm _ _

lemma aligned_coarse_change (n : ℕ) : ∀ j (V W : ℝ → Field n) (h : ℝ → History n j),
    V 0=W 0 → AlignedHistoryCurve n j V h → AlignedHistoryCurve n j W h := by
  intro j
  induction j with
  | zero => intro V W h h0 hh; exact ⟨hh.1,by simpa only [h0] using hh.2⟩
  | succ j ih => intro V W h h0 hh; exact ⟨hh.1,hh.2.1,ih V W _ h0 hh.2.2⟩

/-- The row form is the genuine ordered joint second derivative in the exact rooted Haar chart. -/
theorem joint_hessian {n j : ℕ} {α : ℝ} (hα : 0≤α) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (z : Input n j) :
    HasDerivAt (deriv (fun t => historyAction n j α
      (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t)))
      (‖rowL n j α V z‖^2) 0 := by
  have hh := aligned_coarse_change n j (fun _ => V)
    (leftVariation V (retainedL n j z)) (fixedRay n j V z.2)
    (by rw [leftVariation_zero]) (aligned_fixedRay n j V z.2)
  have h := historyAction_hessian_of_alignedCurve α
    (leftVariation V (retainedL n j z)) (fixedRay n j V z.2)
    (contDiff_leftVariation _ _) hh
    (by rw [finest_fixedRay_eq,leftVariation_zero]; exact referenceFamily_flat n V hV (j+1))
  have he : ‖rowL n j α V z‖^2=historyWilsonJet n j (fixedRay n j V z.2)+
      α*historyPenaltyJet n j (leftVariation V (retainedL n j z)) (fixedRay n j V z.2) := by
    rw [historyWilsonJet_eq n j V hV,historyPenaltyJet_eq n V hV j z]
    rw [rowL_norm_sq hα n j V hV,historyJets_finest]
  rwa [←he] at h

lemma noiseRows_norm_sq {α : ℝ} (hα : 0≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (a : HistoryTangent n j) :
    ‖noiseRows n j α V a‖^2=2*fixedTangentAction n j α V a := by
  have h := (joint_hessian hα V hV (0,a)).deriv
  have hv (t : ℝ) : leftVariation V (retainedL n j (0,a)) t=V := by
    funext l
    simp only [leftVariation,retainedL,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.pi_apply,
      map_zero,smul_zero,expChart_zero,one_mul]
  simp_rw [hv] at h
  change deriv (deriv (fun t : ℝ => fixedChartAction n j α V (t • a))) 0=‖noiseRows n j α V a‖^2 at h
  unfold fixedTangentAction
  rw [h]
  ring

/-- Exact Gaussian marginal with the complete background-dependent Haar tangent partition. -/
lemma integral_generatedQuadratic_eq_partition {α : ℝ} (hα : 0≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Link 4 n → Vector) :
    (∫ a : HistoryTangent n j, Real.exp (-‖rowL n j α V (A,a)‖^2/2)) =
      Real.exp (-generatedQuadratic n j α V A)*fixedTangentPartition n j α V := by
  rw [integral_generatedQuadratic]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  rw [noiseRows_norm_sq hα n j V hV]
  congr 1
  ring

/-- The partition-normalized Gaussian marginal is exactly the exponential of the Schur cost. -/
theorem normalized_gaussian_generated {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Link 4 n → Vector) :
    (∫ a : HistoryTangent n j, Real.exp (-‖rowL n j α V (A,a)‖^2/2))/fixedTangentPartition n j α V =
      Real.exp (-generatedQuadratic n j α V A) := by
  rw [integral_generatedQuadratic_eq_partition hα.le n j V hV]
  exact mul_div_cancel_right₀ _ (fixedTangentPartition_pos hα n j V hV).ne'

lemma joint_action_tangent {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (z : Input n j) :
    Tendsto (fun t : ℝ => (t^2)⁻¹*historyAction n j α
      (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (‖rowL n j α V z‖^2/2)) := by
  let f (t : ℝ) := historyAction n j α (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t)
  have hh := aligned_coarse_change n j (fun _ => V)
    (leftVariation V (retainedL n j z)) (fixedRay n j V z.2)
    (by rw [leftVariation_zero]) (aligned_fixedRay n j V z.2)
  have hf : ContDiffAt ℝ 2 f 0 := by
    exact (contDiffAt_action (fun t => finestField n j (fixedRay n j V z.2 t))
      (fun e => (contDiff_finest_fixedRay n j V z.2 e).contDiffAt)).add
      (contDiffAt_const.mul (contDiffAt_historyPenalty_of_alignedCurve n j
        (leftVariation V (retainedL n j z)) (fixedRay n j V z.2) (contDiff_leftVariation _ _) hh))
  have h0 : f 0=0 := by
    dsimp only [f]
    rw [leftVariation_zero]
    change historyAction n j α (V,fixedChart n j V ((0:ℝ) • z.2))=0
    rw [zero_smul,fixedChart_zero,historyAction_one,hV,mul_zero]
  have hm : IsLocalMin f 0 := by
    change ∀ᶠ t : ℝ in 𝓝 (0:ℝ),f 0≤f t
    filter_upwards [] with t
    rw [h0]
    exact historyAction_nonneg n j hα.le _
  have h := SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hf h0 hm.deriv_eq_zero
  simpa only [f,(joint_hessian hα.le V hV z).deriv] using h

/-- All actual finite-parameter kernel normalizers have their proved zero tangent correction. -/
lemma joint_normalizer_tangent {α : ℝ} (hα : 0≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (z : Input n j) :
    Tendsto (fun t : ℝ => historyCost n j ((t^2)⁻¹) α
      (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t)-
        (t^2)⁻¹*historyAction n j α (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (0:ℝ)) := by
  have hs : Tendsto (fun t : ℝ => t • z.2) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (0:HistoryTangent n j)) := by
    simpa only [zero_smul,id_eq] using
      ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0:ℝ)) (𝓝 0)).smul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => z.2) (𝓝 0) (𝓝 z.2))).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ => SU2WilsonAveragedNormalizer.historyCurvatureSum n j (fixedRay n j V z.2 t))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (0:ℝ)) := by
    have h := ((SU2WilsonAveragedHaarHistory.continuous_historyCurvatureSum n j).comp
      (continuous_fixedChart n j V)).continuousAt.tendsto.comp hs
    simpa only [fixedRay,fixedChart_zero,SU2WilsonAveragedHaarHistory.historyCurvatureSum_one_zero n j V hV,Function.comp_def] using h
  have he : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      0≤historyCost n j ((t^2)⁻¹) α (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t)-
        (t^2)⁻¹*historyAction n j α (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t) ∧
      historyCost n j ((t^2)⁻¹) α (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t)-
        (t^2)⁻¹*historyAction n j α (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t)≤
          16384*SU2WilsonAveragedNormalizer.historyCurvatureSum n j (fixedRay n j V z.2 t) := by
    filter_upwards [hc.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2048))] with t ht
    exact SU2WilsonAveragedNormalizer.historyCost_error n (mul_nonneg hα (inv_nonneg.mpr (sq_nonneg t))) j
      (leftVariation V (retainedL n j z) t) (fixedRay n j V z.2 t)
      (wellCentered_of_historyCurvatureSum_le n j _ ht.le)
  exact squeeze_zero' (he.mono (fun _ h => h.1)) (he.mono (fun _ h => h.2))
    (by simpa only [mul_zero] using hc.const_mul 16384)

/-- The row form is the true pointwise thermal tangent of the unchanged normalized-kernel cost. -/
theorem joint_cost_tangent {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (z : Input n j) :
    Tendsto (fun t : ℝ => historyCost n j ((t^2)⁻¹) α
      (leftVariation V (retainedL n j z) t,fixedRay n j V z.2 t))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (‖rowL n j α V z‖^2/2)) := by
  have h := (joint_action_tangent hα n j V hV z).add (joint_normalizer_tangent hα.le n j V hV z)
  simpa only [add_zero,add_sub_cancel] using h

/-! ## Uniform conditional reserves and selected physical sources -/

lemma softRate_four_le {α : ℝ} (hα : 4≤α) : (1/9:ℝ)≤MaxwellAveragedSoft.softRate α := by
  unfold MaxwellAveragedSoft.softRate
  apply (le_div_iff₀ (by linarith : 0<α+32)).mpr
  linarith only [hα]

/-- At any fixed alpha at least four, one eighteenth of the coarse curvature survives every finite elimination depth. -/
theorem generatedQuadratic_lower_four {α : ℝ} (hα : 4≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Link 4 n → Vector) :
    (1/18:ℝ)*fieldEnergy V (fun l => imaginary (A l))≤generatedQuadratic n j α V A := by
  have h := generatedQuadratic_lower (by linarith : 0<α) n j V hV A
  have hm := mul_le_mul_of_nonneg_right (softRate_four_le hα) (fieldEnergy_nonneg V (fun l => imaginary (A l)))
  linarith only [h,hm]

lemma leftVariation_zero_tangent {n : ℕ} (V : Field n) (t : ℝ) :
    leftVariation V 0 t=V := by
  funext l
  simp only [leftVariation,Pi.zero_apply,map_zero,smul_zero,expChart_zero,one_mul]

lemma root_classical_gap (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (a : Tangent n) :
    WilsonConditionalKinetic.kineticRate 4*SU2HaarLaplace.coordinateMass a ≤
      fieldEnergy (referenceLift V) (rootJet n a)+4*countingMass (rootBlockL n V a) := by
  have hf := referenceFamily_flat n V hV 1
  have h := (classicalAction_hessian_leftVariation 4 (referenceLift V) hf 0
    (fun _ => rfl) (rootJet n a) (rootJet_re_zero n a)).deriv
  simp_rw [blockField_referenceLift,leftVariation_zero_tangent,rootVariation_eq] at h
  rw [blockDerivative_rootJet n V hV] at h
  simp only [zero_sub,countingMass,Pi.neg_apply,norm_neg] at h
  have hg := WilsonConditionalKinetic.classicalAction_second_lower (by norm_num : (0:ℝ)<4)
    n V a (θ:=0) (by norm_num) (fun p => by
      rw [flat_holonomy V hV p,quaternion_one,sub_self,norm_zero])
  simp only [mul_zero,sub_zero] at hg
  change WilsonConditionalKinetic.kineticRate 4*SU2HaarLaplace.coordinateMass a ≤
    deriv (deriv (fun t : ℝ => classicalAction 4 V (rootedChart n V (t • a)))) 0 at hg
  rwa [h] at hg

lemma kineticRate_four_eq : WilsonConditionalKinetic.kineticRate 4/9=
    4*SU2WilsonAveragedStiffness.uniformConditionalRate 4 := by
  rw [SU2WilsonAveragedStiffness.uniformConditionalRate_eq (by norm_num : (0:ℝ)<4)]
  norm_num [WilsonConditionalKinetic.kineticRate]
  ring

/-- The complete generated Gaussian prior plus the next actual soft-block tangent has a depth-uniform massive root-coordinate gap. -/
theorem generated_conditional_coercivity {α δ : ℝ} (hα : 4≤α) (hδ : 4≤δ)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (a : Tangent n) :
    4*SU2WilsonAveragedStiffness.uniformConditionalRate 4*SU2HaarLaplace.coordinateMass a ≤
      2*generatedQuadratic (doubleIndex n) j α (referenceLift V) (fun e => vectorL (rootJet n a e))+
        δ*countingMass (rootBlockL n V a) := by
  have hf := referenceFamily_flat n V hV 1
  have hg := generatedQuadratic_lower_four hα (doubleIndex n) j (referenceLift V) hf
    (fun e => vectorL (rootJet n a e))
  rw [imaginary_rootJet] at hg
  have hk := root_classical_gap n V hV a
  have hd := mul_le_mul_of_nonneg_right hδ (countingMass_nonneg (rootBlockL n V a))
  have hn := countingMass_nonneg (rootBlockL n V a)
  rw [←kineticRate_four_eq]
  nlinarith only [hg,hk,hd,hn]

/-- Any selected physical plaquette curvature source; no restriction on the size or geometry of the selection. -/
def selectedEnergy {n : ℕ} (V : Field n) (T : Finset (Plaquette 4 n)) (D : Link 4 n → ℍ) : ℝ :=
  ∑ p ∈ T,‖fieldCurl V D p‖^2

lemma selectedEnergy_nonneg {n : ℕ} (V : Field n) (T : Finset (Plaquette 4 n)) (D : Link 4 n → ℍ) :
    0≤selectedEnergy V T D := sum_nonneg (fun _ _ => sq_nonneg _)

lemma selectedEnergy_le {n : ℕ} (V : Field n) (T : Finset (Plaquette 4 n)) (D : Link 4 n → ℍ) :
    selectedEnergy V T D≤fieldEnergy V D :=
  sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)

/-- Selected leading physical curvature sources retain a positive one-step conditional gap after elimination. -/
theorem generated_conditional_coercivity_tilted {α δ t : ℝ} (hα : 4≤α) (hδ : 4≤δ)
    (ht0 : 0≤t) (ht : t≤1/64) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) (a : Tangent n) :
    2*SU2WilsonAveragedStiffness.uniformConditionalRate 4*SU2HaarLaplace.coordinateMass a ≤
      2*generatedQuadratic (doubleIndex n) j α (referenceLift V) (fun e => vectorL (rootJet n a e))-
        t*selectedEnergy (referenceLift V) T (rootJet n a)+δ*countingMass (rootBlockL n V a) := by
  have hf := referenceFamily_flat n V hV 1
  have hg := generatedQuadratic_lower_four hα (doubleIndex n) j (referenceLift V) hf
    (fun e => vectorL (rootJet n a e))
  rw [imaginary_rootJet] at hg
  have hk := root_classical_gap n V hV a
  have hd := mul_le_mul_of_nonneg_right hδ (countingMass_nonneg (rootBlockL n V a))
  have hn := countingMass_nonneg (rootBlockL n V a)
  have hE := fieldEnergy_nonneg (referenceLift V) (rootJet n a)
  have hS := mul_le_mul (selectedEnergy_le (referenceLift V) T (rootJet n a)) ht ht0 hE
  have hr : WilsonConditionalKinetic.kineticRate 4=
      36*SU2WilsonAveragedStiffness.uniformConditionalRate 4 := by
    linarith only [kineticRate_four_eq]
  rw [hr] at hk
  nlinarith only [hg,hk,hd,hn,hS,hE]

end Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticElimination
