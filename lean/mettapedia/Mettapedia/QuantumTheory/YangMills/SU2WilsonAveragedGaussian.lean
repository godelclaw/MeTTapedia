import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mettapedia.ProbabilityTheory.GaussianMatrixIntegral
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCartanJets

/-!
# The complete charged Gaussian matrix of the averaged Wilson history

The actual Wilson charged tangent is one half the squared norm of a
complex row operator. Its rows contain the finest plaquette curl exactly
once and every intermediate parent-child block mismatch. On the actual
free coordinates the connector derivatives vanish by an identity proved
in `SU2WilsonAveragedCartanJets`; the full translate average remains.

For positive alpha and compatible constant Cartan roots at all levels,
the complete Gram matrix is positive definite. Its explicit coordinate
coercivity rate is `2 * fixedNoiseRate alpha j / pi^2`, chosen before
volume and background, with its dependence on depth retained.

The Gaussian matrix integral formula gives the exact determinant ratio
in the actual normalized Haar free-energy limit at every fixed volume
and depth. A smaller background determinant implies actual negative free
energies at arbitrarily large beta. No determinant ordering, Fourier or
Schur identification, volume-uniform finite-beta error, or nonlinear
spatial estimate is asserted here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace ComplexOrder Matrix
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussian
open SU2WilsonAveragedCartanJets SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedRootedHistory SU2WilsonAveragedEntropy SU2WilsonAveragedRooted
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedLaplace

theorem fixedTangentAction_lower {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : SU2WilsonAveragedBlock.Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    (2*fixedNoiseRate α j/Real.pi^2)*SU2HaarLaplace.coordinateMass A≤fixedTangentAction n j α V A := by
  let C : ℝ:=fixedNoiseFactor α j*(curvatureAmplification α j+1)
  have hC : 0<C:=by
    have hR:=curvatureAmplification_pos hα j
    have hF:=fixedNoiseFactor_pos hα j
    dsimp only [C]
    positivity
  have hl : ∀ᶠt : ℝ in 𝓝[Ioi (0:ℝ)] 0,
      (2*fixedNoiseRate α j/Real.pi^2)*SU2HaarLaplace.coordinateMass A≤
        (t^2)⁻¹*fixedChartAction n j α V (t • A) := by
    filter_upwards [self_mem_nhdsWithin,
      (SU2HaarLaplace.logDomain_smul_eventually A).filter_mono nhdsWithin_le_nhds] with t ht hdom
    change 0<t at ht
    have he:=SU2HaarLaplace.coordinatePotential_expChart_lower hdom
    rw [SU2HaarLaplace.coordinateMass_smul] at he
    have hd:=fixed_noise_le_historyAction hα n j V (fun i=>expChart ((t • A) i))
    have h : (2/Real.pi^2)*(t^2*SU2HaarLaplace.coordinateMass A)≤
        C*fixedChartAction n j α V (t • A):=he.trans hd
    have hp:=mul_le_mul_of_nonneg_left h
      (div_nonneg (inv_nonneg.mpr (sq_nonneg t)) hC.le)
    have h0 : ((t^2)⁻¹/C)*((2/Real.pi^2)*(t^2*SU2HaarLaplace.coordinateMass A))=
        (2*fixedNoiseRate α j/Real.pi^2)*SU2HaarLaplace.coordinateMass A := by
      unfold fixedNoiseRate C
      field_simp [ne_of_gt ht,ne_of_gt hC,Real.pi_ne_zero]
    have h1 : ((t^2)⁻¹/C)*(C*fixedChartAction n j α V (t • A))=
        (t^2)⁻¹*fixedChartAction n j α V (t • A) := by
      field_simp [ne_of_gt hC]
    rwa [h0,h1] at hp
  exact ge_of_tendsto (tendsto_fixedClassical_tangent hα n j V hV A) hl

lemma coordinateMass_rotate (n j : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (A : HistoryTangent n j) :
    SU2HaarLaplace.coordinateMass (rotateTangent n G j A)=SU2HaarLaplace.coordinateMass A := by
  unfold SU2HaarLaplace.coordinateMass rotateTangent
  simp only [(adjointEquiv _).norm_map]

theorem freeTangentAction_lower {α : ℝ} (hα : 0<α) (n j : ℕ)
    (B : ∀k,SU2WilsonAveragedBlock.Field (scaleIndex n k))
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n (B 0)=0) (A : HistoryTangent n j) :
    (2*fixedNoiseRate α j/Real.pi^2)*SU2HaarLaplace.coordinateMass A≤freeTangentAction n j α B A := by
  have h:=fixedTangentAction_lower hα n j (B 0) hB (rotateTangent n (matchingFrames n B) j A)
  rw [coordinateMass_rotate] at h
  exact h

lemma coordinateMass_charged (n j : ℕ) (a : NoiseIndex n j → ℂ) :
    SU2HaarLaplace.coordinateMass (chargedNoise n j a)=∑i,‖a i‖^2 := by
  unfold SU2HaarLaplace.coordinateMass chargedNoise
  apply Finset.sum_congr rfl
  intro i _
  rw [←norm_imaginary,SU2WilsonAveragedFlat.imaginary_chargedVector,SU2WilsonAveragedFlat.norm_charged]

/-- Explicit coercivity at each fixed depth, before volume and every compatible flat holonomy. -/
theorem chargedTangentAction_lower {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : NoiseIndex n j → ℂ) :
    (2*fixedNoiseRate α j/Real.pi^2)*(∑i,‖a i‖^2)≤chargedTangentAction n j α (fun k μ=>(b k μ:ℂ)) a := by
  have h:=freeTangentAction_lower hα n j (circleFamily n b) (circleFamily_flat n b 0) (chargedNoise n j a)
  rw [coordinateMass_charged] at h
  have hscale (k : ℕ) (μ : Fin 4) : (b (k+1) μ:ℂ)^2=(b k μ:ℂ):=by
    simpa only [Circle.coe_pow] using congrArg (fun z : Circle=>(z:ℂ)) (hb k μ)
  erw [freeTangentAction_charged n j α (fun k μ=>(b k μ:ℂ)) (fun k μ=>(b k μ).norm_coe) hscale] at h
  exact h

/-- Restriction of actual free coordinates, as a complex linear map. -/
def pullL {ι κ : Type*} (f : ι → κ) : (κ → ℂ) →ₗ[ℂ] (ι → ℂ):=
  LinearMap.pi (fun i=>LinearMap.proj (f i))

@[simp] lemma pullL_apply {ι κ : Type*} (f : ι → κ) (a : κ → ℂ) (i : ι) : pullL f a i=a (f i):=rfl

def extendL (n : ℕ) : (RootIndex n → ℂ) →ₗ[ℂ] (Link 4 (doubleIndex n) → ℂ) where
  toFun:=extendFree n
  map_add' a b:=by
    funext e
    obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
    simp only [Pi.add_apply,extendFree_index]
    rcases s with (l|l)|i
    · simp only [zero_add]
    · rfl
    · dsimp only
      split_ifs <;> simp only [zero_add]
  map_smul' c a:=by
    funext e
    exact extendFree_map n (fun z : ℂ=>c • z) (smul_zero c) a e

@[simp] lemma extendL_apply (n : ℕ) (a : RootIndex n → ℂ) (e : Link 4 (doubleIndex n)) :
    extendL n a e=extendFree n a e:=rfl

def finestL (n : ℕ) : (j : ℕ) → (NoiseIndex n j → ℂ) →ₗ[ℂ] (Link 4 (scaleIndex n (j+1)) → ℂ)
  | 0=>extendL n
  | j+1=>(extendL (scaleIndex n (j+1))).comp (pullL Sum.inr)

lemma finestL_apply (n j : ℕ) (a : NoiseIndex n j → ℂ) : finestL n j a=finestAmplitude n j a := by
  cases j <;> rfl

def parentL (n : ℕ) : (j : ℕ) → (NoiseIndex n j → ℂ) →ₗ[ℂ] (Link 4 (scaleIndex n j) → ℂ)
  | 0=>0
  | j+1=>(finestL n j).comp (pullL Sum.inl)

lemma parentL_apply (n j : ℕ) (a : NoiseIndex n j → ℂ) : parentL n j a=parentAmplitude n j a := by
  cases j with
  | zero=>rfl
  | succ j=>exact finestL_apply n j (fun i=>a (.inl i))

/-- The finite complex Maxwell curl uses the actual plaquette order. -/
def curlL {n : ℕ} (ζ : Fin 4 → ℂ) : (Link 4 n → ℂ) →ₗ[ℂ] (Plaquette 4 n → ℂ):=
  LinearMap.pi (fun p=>LinearMap.proj (p.1,p.2.1.1)+ζ p.2.1.1 • LinearMap.proj (p.1+step p.2.1.1,p.2.1.2)-
    ζ p.2.1.2 • LinearMap.proj (p.1+step p.2.1.2,p.2.1.1)-LinearMap.proj (p.1,p.2.1.2))

lemma curlL_apply {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 n → ℂ) (p : Plaquette 4 n) :
    curlL ζ A p=MaxwellAveragedBackground.curlAt ζ A p.1 p.2.1.1 p.2.1.2 :=rfl

/-- Every translated path and its background phase are retained. -/
def blockL {n : ℕ} (ζ : Fin 4 → ℂ) : (Link 4 (doubleIndex n) → ℂ) →ₗ[ℂ] (Link 4 n → ℂ):=
  LinearMap.pi (fun l=>(1/16:ℂ) • ∑ε : MaxwellAveragedBlock.Cell 4,MaxwellAveragedBackground.cellPhase ζ ε •
    (LinearMap.proj (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+
      ζ l.2 • LinearMap.proj (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)))

lemma blockL_apply {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 (doubleIndex n) → ℂ) :
    blockL ζ A=MaxwellAveragedBackground.block ζ A := by
  funext l
  simp only [blockL,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.add_apply,
    LinearMap.proj_apply,smul_eq_mul,MaxwellAveragedBackground.block]

def PenaltyRow (n : ℕ) : ℕ → Type
  | 0=>Link 4 n
  | j+1=>Link 4 (scaleIndex n (j+1)) ⊕ PenaltyRow n j

instance penaltyRowFintype (n : ℕ) : (j : ℕ) → Fintype (PenaltyRow n j)
  | 0=>inferInstanceAs (Fintype (Link 4 n))
  | j+1=>letI:=penaltyRowFintype n j
         inferInstanceAs (Fintype (Link 4 (scaleIndex n (j+1)) ⊕ PenaltyRow n j))

def mismatchL (n j : ℕ) (u : ℕ → Fin 4 → ℂ) :
    (NoiseIndex n j → ℂ) →ₗ[ℂ] (Link 4 (scaleIndex n j) → ℂ):=
  parentL n j-(blockL (fun μ=>(u (j+1) μ)^2)).comp (finestL n j)

lemma mismatchL_apply (n j : ℕ) (u : ℕ → Fin 4 → ℂ) (a : NoiseIndex n j → ℂ) :
    mismatchL n j u a=parentAmplitude n j a-
      MaxwellAveragedBackground.block (fun μ=>(u (j+1) μ)^2) (finestAmplitude n j a) := by
  simp only [mismatchL,LinearMap.sub_apply,LinearMap.comp_apply,parentL_apply,blockL_apply]
  erw [finestL_apply]

lemma mismatchL_mass (n j : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1)
    (a : NoiseIndex n j → ℂ) :
    (∑l,‖mismatchL n j u a l‖^2)=chargedMismatch n j u a := by
  rw [mismatchL_apply,chargedMismatch_eq_unanchored n j u hu]
  rfl

def penaltyL (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    (j : ℕ) → (NoiseIndex n j → ℂ) →ₗ[ℂ] (PenaltyRow n j → ℂ)
  | 0=>mismatchL n 0 u
  | j+1=>LinearMap.pi (fun r=>match r with
    | .inl l=>(LinearMap.proj l).comp (mismatchL n (j+1) u)
    | .inr k=>(LinearMap.proj k).comp ((penaltyL n u j).comp (pullL Sum.inl)))

/-- Every earlier mismatch remains a separate matrix row. -/
lemma penaltyL_mass (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) :
    ∀j (a : NoiseIndex n j → ℂ),(∑r,‖penaltyL n u j a r‖^2)=chargedPenalty n u j a := by
  intro j
  induction j with
  | zero=>intro a;exact mismatchL_mass n 0 u hu a
  | succ j ih=>
    intro a
    change (∑r : Link 4 (scaleIndex n (j+1)) ⊕ PenaltyRow n j,‖penaltyL n u (j+1) a r‖^2)=_
    rw [Fintype.sum_sum_type]
    change (∑l,‖mismatchL n (j+1) u a l‖^2)+
      (∑r,‖penaltyL n u j (fun i=>a (.inl i)) r‖^2)=_
    rw [mismatchL_mass n (j+1) u hu,ih]
    rfl

abbrev RowIndex (n j : ℕ):=Plaquette 4 (scaleIndex n (j+1)) ⊕ PenaltyRow n j

/-- The actual full coupled quadratic row operator, with its finest bare term counted exactly once. -/
def rowL (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    (NoiseIndex n j → ℂ) →ₗ[ℂ] (RowIndex n j → ℂ):=
  LinearMap.pi (fun r=>match r with
    | .inl p=>(LinearMap.proj p).comp ((curlL (fun μ=>(u (j+1) μ)^2)).comp (finestL n j))
    | .inr k=>(Real.sqrt α:ℂ) • (LinearMap.proj k).comp (penaltyL n u j))

/-- Exact matrix row norm of the actual Wilson charged tangent, including its factor one half. -/
theorem chargedTangentAction_eq_rowNorm {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) (a : NoiseIndex n j → ℂ) :
    chargedTangentAction n j α u a=(1/2:ℝ)*(∑r : RowIndex n j,‖rowL n j α u a r‖^2) := by
  rw [Fintype.sum_sum_type]
  change _=(1/2:ℝ)*((∑p : Plaquette 4 (scaleIndex n (j+1)),
    ‖curlL (fun μ=>(u (j+1) μ)^2) (finestL n j a) p‖^2)+
    ∑r : PenaltyRow n j,‖(Real.sqrt α:ℂ)*penaltyL n u j a r‖^2)
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg α),Real.sq_sqrt hα]
  rw [←Finset.mul_sum,penaltyL_mass n u hu j a,finestL_apply]
  rfl

def rowMatrix (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : Matrix (RowIndex n j) (NoiseIndex n j) ℂ:=
  LinearMap.toMatrix' (rowL n j α u)

lemma rowMatrix_mulVec (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) (a : NoiseIndex n j → ℂ) :
    Matrix.mulVec (rowMatrix n j α u) a=rowL n j α u a :=LinearMap.toMatrix'_mulVec _ _

def gramMatrix (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : Matrix (NoiseIndex n j) (NoiseIndex n j) ℂ:=
  (rowMatrix n j α u).conjTranspose*rowMatrix n j α u

lemma rowL_eq_zero_iff {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (a : NoiseIndex n j → ℂ) :
    rowL n j α (fun k μ=>(b k μ:ℂ)) a=0 ↔ a=0 := by
  constructor
  · intro ha
    have hlo:=chargedTangentAction_lower hα n j b hb a
    have h0 : chargedTangentAction n j α (fun k μ=>(b k μ:ℂ)) a=0 := by
      rw [chargedTangentAction_eq_rowNorm hα.le n j _ (fun k μ=>(b k μ).norm_coe),ha]
      simp
    rw [h0] at hlo
    have hc : 0<2*fixedNoiseRate α j/Real.pi^2:=by
      have hf:=fixedNoiseRate_pos hα j
      positivity
    have hm : (∑i,‖a i‖^2)≤0:=by
      by_contra hn
      exact (not_lt_of_ge hlo) (mul_pos hc (lt_of_not_ge hn))
    funext i
    have hi : ‖a i‖^2≤∑r,‖a r‖^2:=Finset.single_le_sum (fun r _=>sq_nonneg ‖a r‖) (Finset.mem_univ i)
    have hn : ‖a i‖=0:=by nlinarith only [hi,hm,norm_nonneg (a i)]
    exact norm_eq_zero.mp hn
  · rintro rfl
    exact map_zero _

lemma rowL_injective {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    Function.Injective (rowL n j α (fun k μ=>(b k μ:ℂ))) := by
  intro a c hac
  have hz : rowL n j α (fun k μ=>(b k μ:ℂ)) (a-c)=0 := by rw [map_sub,hac,sub_self]
  exact sub_eq_zero.mp ((rowL_eq_zero_iff hα n j b hb (a-c)).mp hz)

/-- No physical mode is removed: the actual full coupled matrix is positive definite. -/
theorem gramMatrix_posDef {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    (gramMatrix n j α (fun k μ=>(b k μ:ℂ))).PosDef := by
  unfold gramMatrix
  apply Matrix.PosDef.conjTranspose_mul_self
  intro a c hac
  apply rowL_injective hα n j b hb
  simpa only [rowMatrix_mulVec] using hac

theorem gramMatrix_det_pos {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    0<(gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det :=
  (gramMatrix_posDef hα n j b hb).det_pos

lemma gramMatrix_quadratic (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) (a : NoiseIndex n j → ℂ) :
    star a ⬝ᵥ (gramMatrix n j α u *ᵥ a)=((∑r : RowIndex n j,‖rowL n j α u a r‖^2 : ℝ):ℂ) := by
  unfold gramMatrix
  rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star,rowMatrix_mulVec]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]

/-- The complete actual charged Hessian has this exact finite Gram matrix, with its Wilson normalization. -/
theorem chargedTangentAction_eq_gram {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) (a : NoiseIndex n j → ℂ) :
    chargedTangentAction n j α u a=(1/2:ℝ)*(star a ⬝ᵥ (gramMatrix n j α u *ᵥ a)).re := by
  rw [gramMatrix_quadratic,Complex.ofReal_re,chargedTangentAction_eq_rowNorm hα n j u hu]

lemma gramMatrix_det_re_pos {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    0<(gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det.re :=
  (Complex.pos_iff.mp (gramMatrix_det_pos hα n j b hb)).1

open SU2WilsonAveragedCartanJets SU2WilsonAveragedHaarHistory SU2WilsonAveragedEntropy
open SU2WilsonAveragedHaarFrames
open Mettapedia.ProbabilityTheory SU2WilsonAveragedLaplace

lemma chargedPartition_eq_matrix {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (u : ℕ → Fin 4 → ℂ) (hu : ∀k μ,‖u k μ‖=1) :
    chargedPartition n j α u=GaussianMatrixIntegral.partition (gramMatrix n j α u) := by
  unfold chargedPartition GaussianMatrixIntegral.partition
  apply integral_congr_ae
  filter_upwards [] with z
  rw [chargedTangentAction_eq_gram hα n j u hu z,GaussianMatrixIntegral.density]
  congr 1
  ring

/-- Exact determinant ratio for the complete actual charged history matrix. -/
theorem chargedPartition_ratio_det {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    chargedPartition n j α (fun k μ=>(b k μ:ℂ))/chargedPartition n j α (fun _ _=>1)=
      (gramMatrix n j α (fun _ _=>1)).det.re/(gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det.re := by
  rw [chargedPartition_eq_matrix hα.le n j _ (fun k μ=>(b k μ).norm_coe),
    chargedPartition_eq_matrix hα.le n j _ (by intros;norm_num)]
  exact GaussianMatrixIntegral.partition_ratio _ _ (gramMatrix_posDef hα n j b hb)
    (gramMatrix_posDef hα n j (fun _ _=>1) (by intros;simp))

theorem historyTangentPartition_ratio_det {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    historyTangentPartition n j α (circleFamily n b 0)/historyTangentPartition n j α 1=
      (gramMatrix n j α (fun _ _=>1)).det.re/(gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det.re := by
  rw [historyTangentPartition_ratio_charged hα n j b hb,chargedPartition_ratio_det hα n j b hb]

/-- The actual Haar free-energy limit, with every mismatch and determinant retained. -/
theorem tendsto_generatedFreeEnergy_det {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    Tendsto (fun t : ℝ=>generatedFreeEnergy n j ((t^2)⁻¹) α (circleFamily n b 0))
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (Real.log (gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det.re-
        Real.log (gramMatrix n j α (fun _ _=>1)).det.re)) := by
  have h:=tendsto_generatedFreeEnergy_charged hα n j b hb
  rw [chargedPartition_ratio_det hα n j b hb] at h
  have h1:=gramMatrix_det_re_pos hα n j (fun _ _=>1) (by intros;simp)
  simp only [Circle.coe_one] at h1
  have hb0:=gramMatrix_det_re_pos hα n j b hb
  rw [Real.log_div h1.ne' hb0.ne'] at h
  simpa only [neg_sub] using h

/-- An eventual nonnegative flat-field estimate requires this exact determinant ordering. -/
theorem gramMatrix_det_ge_of_eventual_nonnegative {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (hG : ∀ᶠβ : ℝ in atTop,0≤generatedFreeEnergy n j β α (circleFamily n b 0)) :
    (gramMatrix n j α (fun _ _=>1)).det.re≤(gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det.re := by
  have he:=historyTangentPartition_le_of_eventual_nonnegative hα n j
    (circleFamily n b 0) (circleFamily_flat n b 0) hG
  have hz:=historyTangentPartition_pos hα n j 1 (SU2WilsonAveragedLimit.action_one n)
  have hr:historyTangentPartition n j α (circleFamily n b 0)/historyTangentPartition n j α 1≤1:=
    (div_le_one hz).mpr he
  rw [historyTangentPartition_ratio_det hα n j b hb] at hr
  exact (div_le_one (gramMatrix_det_re_pos hα n j b hb)).mp hr

/-- A strictly smaller background determinant would produce actual negative free energies at arbitrarily large beta. -/
theorem frequently_negative_of_gramMatrix_det_lt {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (hd : (gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det.re<(gramMatrix n j α (fun _ _=>1)).det.re) :
    ∃ᶠβ : ℝ in atTop,generatedFreeEnergy n j β α (circleFamily n b 0)<0 := by
  by_contra hn
  have hG : ∀ᶠβ : ℝ in atTop,0≤generatedFreeEnergy n j β α (circleFamily n b 0) := by
    simpa only [not_lt] using Filter.not_frequently.mp hn
  exact not_lt_of_ge (gramMatrix_det_ge_of_eventual_nonnegative hα n j b hb hG) hd


end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussian
