import Mettapedia.ProbabilityTheory.GaussianGaugeElimination
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaugeCoordinates

/-!
# Diagonal propagator for the actual averaged Wilson Gaussian step

The complete sixteen-alias transform is unitary, including its half-momentum
phases and factor `1/4`. The raw full-cell average diagonalizes the smoothed
Feynman covariance with factor `1/16`. The explicit gauge coordinates identify
both the actual 49-direction conditional determinant and generated precision.
Fine and coarse scalar gauge factors are retained throughout.

Positive fine propagator weights and a nonzero coarse covariant gradient
suffice; matrix invertibility and transport identities are proved from these
hypotheses. The bare Maxwell symbol agrees with the weighted physical
projection. The coarse covariant zero mode requires a separate continuation;
it is not inverted here. These are precision and determinant identities,
before any real or complex Gaussian moment convention. No determinant sign,
nonlinear relative-entropy estimate, or exchange of volume and beta limits
is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaugePropagator
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias SU2WilsonAveragedGaugeCoordinates
open MaxwellAveragedBackground (cellPhase)

def walshMatrix : Matrix Corner Corner ℤ := fun ε δ=>
  (-1)^(∑μ : Fin 4,(ε μ).val*(δ μ).val)

set_option maxHeartbeats 6400000 in
lemma walshMatrix_gram : walshMatrix.transpose*walshMatrix=16 • (1 : Matrix Corner Corner ℤ) := by
  decide

def complexWalshMatrix : Matrix Corner Corner ℂ := walshMatrix.map (Int.castRingHom ℂ)

lemma complexWalshMatrix_gram :
    complexWalshMatrix.conjTranspose*complexWalshMatrix=(16:ℂ) • (1 : Matrix Corner Corner ℂ) := by
  ext ε δ
  have h:=congrArg (Int.castRingHom ℂ) (congrFun (congrFun walshMatrix_gram ε) δ)
  simpa [complexWalshMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply,
    Matrix.map_apply,Matrix.one_apply,Pi.smul_apply,smul_eq_mul,nsmul_eq_mul,Complex.star_def] using h

def normalizedWalshMatrix : Matrix Corner Corner ℂ := (1/4:ℂ) • complexWalshMatrix

lemma normalizedWalshMatrix_gram : normalizedWalshMatrix.conjTranspose*normalizedWalshMatrix=1 := by
  rw [normalizedWalshMatrix,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,complexWalshMatrix_gram,smul_smul]
  norm_num

def aliasBasePhase (n : ℕ) (p : Site 4 n) (μ : Fin 4) : ℂ :=
  (Circle.exp (Real.pi*((p μ).val/(n+3:ℝ))):ℂ)

def aliasCellFrame (n : ℕ) (p : Site 4 n) : Matrix Corner Corner ℂ := fun δ ε=>
  (1/4:ℂ)*momentumChar (doubleIndex n) (aliasMomentum n p ε) (offset n δ)

lemma aliasCellFrame_eq (n : ℕ) (p : Site 4 n) :
    aliasCellFrame n p=Matrix.diagonal (cellPhase (aliasBasePhase n p))*normalizedWalshMatrix := by
  ext δ ε
  rw [Matrix.diagonal_mul]
  simp only [aliasCellFrame,aliasMomentum_offset,aliasBasePhase,normalizedWalshMatrix,
    Matrix.smul_apply,smul_eq_mul,complexWalshMatrix,Matrix.map_apply,walshMatrix,
    map_pow,map_neg,map_one]
  have hex : (∑μ : Fin 4,(ε μ).val*(δ μ).val)=∑μ : Fin 4,(δ μ).val*(ε μ).val := by
    apply sum_congr rfl
    intro μ _
    exact Nat.mul_comm _ _
  have hp : (∏μ : Fin 4,(((Circle.exp (Real.pi*((p μ).val/(n+3:ℝ))):ℂ)*(-1)^(ε μ).val)^(δ μ).val))=
      cellPhase (aliasBasePhase n p) δ*((-1:ℂ)^(∑μ : Fin 4,(δ μ).val*(ε μ).val)) := by
    simp only [mul_pow,prod_mul_distrib,←pow_mul]
    rw [prod_pow_eq_pow_sum,hex]
    rfl
  rw [hp]
  ring

lemma aliasCellFrame_gram (n : ℕ) (p : Site 4 n) :
    (aliasCellFrame n p).conjTranspose*aliasCellFrame n p=1 := by
  let D:=Matrix.diagonal (cellPhase (aliasBasePhase n p))
  have hdiag : D.conjTranspose*D=1 := by
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    have he : (fun δ : Corner=>star (cellPhase (aliasBasePhase n p) δ)*cellPhase (aliasBasePhase n p) δ)=1 := by
      funext δ
      have hn:=MaxwellAveragedBackground.norm_cellPhase (aliasBasePhase n p)
        (fun μ=>(Circle.exp (Real.pi*((p μ).val/(n+3:ℝ)))).norm_coe) δ
      rw [Complex.star_def,Complex.conj_mul',hn]
      norm_num
    simp only [Pi.star_apply]
    rw [he]
    change Matrix.diagonal (fun _ : Corner=>(1:ℂ))=1
    exact Matrix.diagonal_one
  rw [aliasCellFrame_eq,Matrix.conjTranspose_mul]
  change normalizedWalshMatrix.conjTranspose*D.conjTranspose*(D*normalizedWalshMatrix)=1
  rw [Matrix.mul_assoc _ D.conjTranspose,←Matrix.mul_assoc D.conjTranspose,hdiag,Matrix.one_mul,
    normalizedWalshMatrix_gram]

lemma norm_det_aliasCellFrame (n : ℕ) (p : Site 4 n) : ‖(aliasCellFrame n p).det‖=1 := by
  have h : ‖(aliasCellFrame n p).det‖^2=1 := by
    rw [←Complex.normSq_eq_norm_sq,
      ←Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.gram_det_re,
      aliasCellFrame_gram,Matrix.det_one]
    rfl
  have hn:=norm_nonneg ((aliasCellFrame n p).det)
  nlinarith

lemma amplitude_character {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (hχ : restrictChar χ=ψ) :
    amplitude ψ (fun δ _=>χ (offset n δ))=(fun l : Link 4 (doubleIndex n)=>χ l.1) := by
  funext l
  have hx : MaxwellAveragedBlock.cellPoint (lowerSite l.1) (parity l.1)=l.1 := by
    rw [cellPoint_eq_embed,embed_lowerSite_parity]
  have h:=char_cellPoint χ (lowerSite l.1) (parity l.1)
  rw [hχ,hx] at h
  exact h.symm

lemma aliasOffset_step {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (hχ : restrictChar χ=ψ) (ε : Corner) (μ : Fin 4) :
    wrap ψ ε μ*χ (offset n (SU2WilsonAveragedFourier.flip ε μ))=
      χ (offset n ε)*χ (step μ) := by
  have h:=amplitude_shift ψ (fun δ _=>χ (offset n δ))
    (MaxwellAveragedBlock.cellPoint (0 : Site 4 n) ε) μ 0
  rw [amplitude_character χ ψ hχ] at h
  simp only [lowerSite_cellPoint,parity_cellPoint,AddChar.map_zero_eq_one,one_mul] at h
  change χ (MaxwellAveragedBlock.cellPoint (0 : Site 4 n) ε+step μ)=
    wrap ψ ε μ*χ (offset n (SU2WilsonAveragedFourier.flip ε μ)) at h
  rw [AddChar.map_add_eq_mul,char_cellPoint,AddChar.map_zero_eq_one,one_mul] at h
  exact h.symm

lemma cellGradient_character {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (hχ : restrictChar χ=ψ) (ζ : Fin 4 → ℂ) (ε : Corner) (μ : Fin 4) :
    cellGradient ψ ζ (fun δ=>χ (offset n δ)) ε μ=
      χ (offset n ε)*modeGradient ζ χ μ := by
  rw [cellGradient,mul_assoc,aliasOffset_step χ ψ hχ]
  unfold modeGradient
  ring

lemma coarseGradient_alias {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (hχ : restrictChar χ=ψ) (ζ : Fin 4 → ℂ) (μ : Fin 4) :
    coarseGradient ψ ζ μ=(modeGradient ζ χ μ+1)^2-1 := by
  rw [coarseGradient,←hχ,restrictChar_step]
  unfold modeGradient
  ring

lemma fine_gradient_ne_zero {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (hχ : restrictChar χ=ψ) (ζ : Fin 4 → ℂ)
    (hd : coarseGradient ψ ζ≠0) : modeGradient ζ χ≠0 := by
  intro hz
  apply hd
  funext μ
  rw [coarseGradient_alias χ ψ hχ,congrFun hz μ,Pi.zero_apply]
  norm_num

lemma modeLaplacian_pos {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient ζ ψ≠0) : 0<modeLaplacian ζ ψ := by
  obtain ⟨μ,hμ⟩ : ∃μ,modeGradient ζ ψ μ≠0 := by
    by_contra hn
    apply hd
    funext μ
    have h : ∀μ,modeGradient ζ ψ μ=0 := by simpa only [not_exists,not_not] using hn
    exact h μ
  have hsum : 0<∑μ : Fin 4,‖modeGradient ζ ψ μ‖^2 :=
    sum_pos' (fun μ _=>sq_nonneg _) ⟨μ,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hμ)⟩
  rw [modeLaplacian_eq_normSum]
  exact Complex.zero_lt_real.mpr hsum

def fullGradientMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    Matrix (Corner × Fin 4) Corner ℂ := fun e δ=>
  ζ e.2*wrap ψ e.1 e.2*(if SU2WilsonAveragedFourier.flip e.1 e.2=δ then 1 else 0)-
    (if e.1=δ then 1 else 0)

lemma fullGradientMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (φ : Corner → ℂ) (e : Corner × Fin 4) :
    (fullGradientMatrix ψ ζ *ᵥ φ) e=cellGradient ψ ζ φ e.1 e.2 := by
  simp only [Matrix.mulVec,dotProduct,fullGradientMatrix,sub_mul,sum_sub_distrib,
    mul_assoc,ite_mul,one_mul,zero_mul]
  rw [←mul_sum,←mul_sum]
  simp only [sum_ite_eq,mem_univ,ite_true,cellGradient]
  ring

lemma fullGradientMatrix_alias (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (e : Corner × Fin 4) (ε : Corner) :
    (fullGradientMatrix (momentumChar n p) ζ*aliasCellFrame n p) e ε=
      aliasCellFrame n p e.1 ε*
        modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) e.2 := by
  change (fullGradientMatrix (momentumChar n p) ζ *ᵥ ((1/4:ℂ) •
      (fun δ=>momentumChar (doubleIndex n) (aliasMomentum n p ε) (offset n δ)))) e=
    ((1/4:ℂ)*momentumChar (doubleIndex n) (aliasMomentum n p ε) (offset n e.1))*
      modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) e.2
  rw [fullGradientMatrix_mulVec,cellGradient_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [cellGradient_character _ _ (aliasMomentum_restrict n p ε)]
  ring

lemma cellBlock_smul {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (c : ℂ) (A : Corner → Fin 4 → ℂ) (μ : Fin 4) :
    cellBlock ψ ζ (c • A) μ=c*cellBlock ψ ζ A μ := by
  unfold cellBlock
  have he (ε : Corner) :
      cellPhase ζ ε*((c • A) ε μ+ζ μ*wrap ψ ε μ*(c • A) (SU2WilsonAveragedFourier.flip ε μ) μ)=
      c*(cellPhase ζ ε*(A ε μ+ζ μ*wrap ψ ε μ*A (SU2WilsonAveragedFourier.flip ε μ) μ)) := by
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  rw [←mul_sum]
  ring

def rawAverageL {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    ((Corner × Fin 4) → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun A:=cellBlock ψ ζ (fun ε μ=>A (ε,μ))
  map_add' A B:=by
    funext μ
    exact cellBlock_add ψ ζ (fun ε μ=>A (ε,μ)) (fun ε μ=>B (ε,μ)) μ
  map_smul' c A:=by
    funext μ
    exact cellBlock_smul ψ ζ c (fun ε μ=>A (ε,μ)) μ

def rawAverageMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    Matrix (Fin 4) (Corner × Fin 4) ℂ:=LinearMap.toMatrix' (rawAverageL ψ ζ)

lemma rawAverageMatrix_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (A : Corner × Fin 4 → ℂ) :
    rawAverageMatrix ψ ζ *ᵥ A=cellBlock ψ ζ (fun ε μ=>A (ε,μ)) :=
  LinearMap.toMatrix'_mulVec _ _

def meanMatrix (ζ : Fin 4 → ℂ) : Matrix Unit Corner ℂ:=fun _ ε=>(1/16:ℂ)*cellPhase ζ ε

def coarseGaugeMatrix {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) : Matrix (Fin 4) Unit ℂ :=
  fun μ _=>coarseGradient ψ ζ μ

lemma meanMatrix_mulVec (ζ : Fin 4 → ℂ) (φ : Corner → ℂ) :
    (meanMatrix ζ *ᵥ φ) ()=cellMean ζ φ := by
  simp only [Matrix.mulVec,dotProduct,meanMatrix,cellMean,mul_assoc,Finset.mul_sum]

lemma rawAverage_gradient (n : ℕ) (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    rawAverageMatrix ψ ζ*fullGradientMatrix ψ ζ=coarseGaugeMatrix ψ ζ*meanMatrix ζ := by
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  have hg : fullGradientMatrix ψ ζ *ᵥ φ=(fun e : Corner × Fin 4=>cellGradient ψ ζ φ e.1 e.2) := by
    funext e
    exact fullGradientMatrix_mulVec ψ ζ φ e
  rw [hg,rawAverageMatrix_mulVec]
  funext μ
  change cellBlock ψ ζ (cellGradient ψ ζ φ) μ=
    ∑_ : Unit,coarseGradient ψ ζ μ*(meanMatrix ζ *ᵥ φ) ()
  rw [cellBlock_gradient,meanMatrix_mulVec]
  simp only [Finset.univ_unique,Finset.sum_singleton]

def rootEmbedding : Matrix (Corner × Fin 4) FreeCell ℂ :=
  LinearMap.toMatrix' (LinearMap.pi (fun e : Corner × Fin 4=>profileL e))

lemma rootEmbedding_mulVec (z : FreeCell → ℂ) : rootEmbedding *ᵥ z=(fun e : Corner × Fin 4=>freeProfile z e.1 e.2) := by
  rw [rootEmbedding,LinearMap.toMatrix'_mulVec]
  funext e
  rw [LinearMap.pi_apply,profileL_apply]

lemma rawAverage_root {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    rawAverageMatrix ψ ζ*rootEmbedding=cellBlockMatrix ψ ζ := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  rw [←Matrix.mulVec_mulVec,rootEmbedding_mulVec,rawAverageMatrix_mulVec,cellBlockMatrix_mulVec]
  funext μ
  exact (cellBlockL_apply ψ ζ z μ).symm

open scoped Kronecker

def linkCellFrame (n : ℕ) (p : Site 4 n) : Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ :=
  aliasCellFrame n p ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)

lemma linkCellFrame_gram (n : ℕ) (p : Site 4 n) :
    (linkCellFrame n p).conjTranspose*linkCellFrame n p=1 := by
  rw [linkCellFrame,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ←Matrix.mul_kronecker_mul,aliasCellFrame_gram,Matrix.one_mul,Matrix.one_kronecker_one]

lemma linkCellFrame_mulVec (n : ℕ) (p : Site 4 n) (A : Corner × Fin 4 → ℂ)
    (δ : Corner) (μ : Fin 4) :
    (linkCellFrame n p *ᵥ A) (δ,μ)=∑ε : Corner,aliasCellFrame n p δ ε*A (ε,μ) := by
  simp only [Matrix.mulVec,dotProduct,linkCellFrame,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,mul_one,mul_zero,zero_mul,
    sum_ite_eq,mem_univ,ite_true]

def rawSymbol {n : ℕ} (ζ : Fin 4 → ℂ) (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (μ : Fin 4) : ℂ:=cellMean ζ (fun δ=>χ (offset n δ))*(1+ζ μ*χ (step μ))

lemma cellBlock_character {n : ℕ} (χ : AddChar (Site 4 (doubleIndex n)) ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (hχ : restrictChar χ=ψ) (ζ : Fin 4 → ℂ)
    (v : Fin 4 → ℂ) (μ : Fin 4) :
    cellBlock ψ ζ (fun δ ν=>χ (offset n δ)*v ν) μ=rawSymbol ζ χ μ*v μ := by
  unfold cellBlock
  have he (ε : Corner) :
      cellPhase ζ ε*(χ (offset n ε)*v μ+ζ μ*wrap ψ ε μ*
        (χ (offset n (SU2WilsonAveragedFourier.flip ε μ))*v μ))=
      (cellPhase ζ ε*χ (offset n ε))*((1+ζ μ*χ (step μ))*v μ) := by
    have hh : ζ μ*wrap ψ ε μ*(χ (offset n (SU2WilsonAveragedFourier.flip ε μ))*v μ)=
        ζ μ*(wrap ψ ε μ*χ (offset n (SU2WilsonAveragedFourier.flip ε μ)))*v μ := by ring
    rw [hh,aliasOffset_step χ ψ hχ]
    ring
  simp_rw [he]
  rw [←sum_mul]
  unfold rawSymbol cellMean
  ring

def rawAliasMatrix (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) : Matrix (Fin 4) (Corner × Fin 4) ℂ :=
  fun μ e=>if e.2=μ then (1/4:ℂ)*rawSymbol ζ (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) μ else 0

lemma rawAverage_alias (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) :
    rawAverageMatrix (momentumChar n p) ζ*linkCellFrame n p=rawAliasMatrix n p ζ := by
  ext μ e
  rcases e with ⟨ε,ν⟩
  change (rawAverageMatrix (momentumChar n p) ζ *ᵥ (fun e=>linkCellFrame n p e (ε,ν))) μ=_
  rw [rawAverageMatrix_mulVec]
  have he : (fun (δ : Corner) (κ : Fin 4)=>linkCellFrame n p (δ,κ) (ε,ν))=
      (1/4:ℂ) • (fun δ κ=>momentumChar (doubleIndex n) (aliasMomentum n p ε) (offset n δ)*
        (Pi.single ν (1:ℂ) : Fin 4 → ℂ) κ) := by
    funext δ κ
    simp only [linkCellFrame,Matrix.kronecker_apply,Matrix.one_apply,aliasCellFrame,
      Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    by_cases h : κ=ν
    · subst κ
      simp only [ite_true,mul_one]
    · have hh : ν≠κ:=Ne.symm h
      simp only [h,hh,ite_false,mul_zero]
  rw [he,cellBlock_smul,cellBlock_character _ _ (aliasMomentum_restrict n p ε)]
  unfold rawAliasMatrix
  by_cases h : ν=μ
  · subst μ
    simp only [Pi.single_eq_same,ite_true,mul_one]
  · simp only [Pi.single_apply,h,Ne.symm h,ite_false,mul_zero]

lemma linkCellFrame_mul_adjoint (n : ℕ) (p : Site 4 n) :
    linkCellFrame n p*(linkCellFrame n p).conjTranspose=1 :=
  _root_.mul_eq_one_comm.mp (linkCellFrame_gram n p)

lemma aliasCellFrame_mul_adjoint (n : ℕ) (p : Site 4 n) :
    aliasCellFrame n p*(aliasCellFrame n p).conjTranspose=1 :=
  _root_.mul_eq_one_comm.mp (aliasCellFrame_gram n p)

def aliasGradientMatrix (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) :
    Matrix (Corner × Fin 4) Corner ℂ:=fun e ε=>
  if e.1=ε then modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2 else 0

lemma fullGradientMatrix_diagonalized (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) :
    fullGradientMatrix (momentumChar n p) ζ*aliasCellFrame n p=
      linkCellFrame n p*aliasGradientMatrix n p ζ := by
  ext e ε
  rw [fullGradientMatrix_alias]
  symm
  rcases e with ⟨δ,μ⟩
  change (linkCellFrame n p *ᵥ (fun f=>aliasGradientMatrix n p ζ f ε)) (δ,μ)=_
  rw [linkCellFrame_mulVec]
  simp only [aliasGradientMatrix,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

def aliasGaugeWeight (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (ε : Corner) : ℂ :=
  ∑μ : Fin 4,star (modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ)*
    w (ε,μ)*modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ

lemma aliasGradientMatrix_gram (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) (w : Corner × Fin 4 → ℂ) :
    (aliasGradientMatrix n p ζ).conjTranspose*Matrix.diagonal w*aliasGradientMatrix n p ζ=
      Matrix.diagonal (aliasGaugeWeight n p ζ w) := by
  ext ε δ
  change (∑e : Corner × Fin 4,
      ((aliasGradientMatrix n p ζ).conjTranspose*Matrix.diagonal w) ε e*
        aliasGradientMatrix n p ζ e δ)=_
  simp_rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type]
  by_cases h : ε=δ
  · subst δ
    have he (a : Corner) (μ : Fin 4) :
        star (aliasGradientMatrix n p ζ (a,μ) ε)*w (a,μ)*aliasGradientMatrix n p ζ (a,μ) ε=
        if a=ε then star (modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ)*
          w (ε,μ)*modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ else 0 := by
      by_cases ha : a=ε
      · subst a;simp only [aliasGradientMatrix,ite_true]
      · simp only [aliasGradientMatrix,ha,ite_false,star_zero,zero_mul,mul_zero]
    simp_rw [he]
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,ite_true,Matrix.diagonal_apply_eq,aliasGaugeWeight]
  · have he (a : Corner) (μ : Fin 4) :
        star (aliasGradientMatrix n p ζ (a,μ) ε)*w (a,μ)*aliasGradientMatrix n p ζ (a,μ) δ=0 := by
      by_cases ha : a=ε
      · subst a
        simp only [aliasGradientMatrix,h,ite_false,mul_zero]
      · simp only [aliasGradientMatrix,ha,ite_false,star_zero,zero_mul]
    simp_rw [he]
    simp only [sum_const_zero,Matrix.diagonal_apply_ne _ h]

def feynmanMatrix (n : ℕ) (p : Site 4 n) (w : Corner × Fin 4 → ℂ) :
    Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ :=
  linkCellFrame n p*Matrix.diagonal w*(linkCellFrame n p).conjTranspose

lemma fullGaugeGram_diagonalized (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) (w : Corner × Fin 4 → ℂ) :
    (aliasCellFrame n p).conjTranspose*
      ((fullGradientMatrix (momentumChar n p) ζ).conjTranspose*feynmanMatrix n p w*
        fullGradientMatrix (momentumChar n p) ζ)*aliasCellFrame n p=
      Matrix.diagonal (aliasGaugeWeight n p ζ w) := by
  have he : (aliasCellFrame n p).conjTranspose*
      ((fullGradientMatrix (momentumChar n p) ζ).conjTranspose*feynmanMatrix n p w*
        fullGradientMatrix (momentumChar n p) ζ)*aliasCellFrame n p=
      (fullGradientMatrix (momentumChar n p) ζ*aliasCellFrame n p).conjTranspose*
        feynmanMatrix n p w*(fullGradientMatrix (momentumChar n p) ζ*aliasCellFrame n p) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,fullGradientMatrix_diagonalized,feynmanMatrix]
  calc
    _=(aliasGradientMatrix n p ζ).conjTranspose*
        ((linkCellFrame n p).conjTranspose*linkCellFrame n p)*Matrix.diagonal w*
        ((linkCellFrame n p).conjTranspose*linkCellFrame n p)*aliasGradientMatrix n p ζ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _=_:=by simp only [linkCellFrame_gram,Matrix.mul_one,Matrix.one_mul,aliasGradientMatrix_gram]


open Mettapedia.ProbabilityTheory.GaussianGaugeElimination
open Mettapedia.ProbabilityTheory.GaussianSchurComplement


lemma feynmanMatrix_inverse (n : ℕ) (p : Site 4 n) (w : Corner × Fin 4 → ℂ)
    (hw : ∀e,w e≠0) :
    (feynmanMatrix n p w)⁻¹=feynmanMatrix n p (fun e=>(w e)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  dsimp only [feynmanMatrix]
  calc
    _=linkCellFrame n p*(Matrix.diagonal w*
        ((linkCellFrame n p).conjTranspose*linkCellFrame n p)*
        Matrix.diagonal (fun e=>(w e)⁻¹))*(linkCellFrame n p).conjTranspose := by
      simp only [Matrix.mul_assoc]
    _=1 := by
      rw [linkCellFrame_gram,Matrix.mul_one,←diagonal_inverse w hw,
        Matrix.mul_nonsing_inv _ (by
          rw [Matrix.det_diagonal]
          exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr (fun e _=>hw e))),
        Matrix.mul_one,linkCellFrame_mul_adjoint]

def rawAliasVariance (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (v : Corner × Fin 4 → ℂ) (μ : Fin 4) : ℂ:=
  (1/16:ℂ)*∑ε : Corner,
    rawSymbol ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ*
      v (ε,μ)*star (rawSymbol ζ (momentumChar (doubleIndex n) (aliasMomentum n p ε)) μ)

lemma rawAliasMatrix_covariance (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (v : Corner × Fin 4 → ℂ) :
    rawAliasMatrix n p ζ*Matrix.diagonal v*(rawAliasMatrix n p ζ).conjTranspose=
      Matrix.diagonal (rawAliasVariance n p ζ v) := by
  ext μ ν
  change (∑e : Corner × Fin 4,(rawAliasMatrix n p ζ*Matrix.diagonal v) μ e*
    (rawAliasMatrix n p ζ).conjTranspose e ν)=_
  simp_rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type]
  by_cases h : μ=ν
  · subst ν
    simp only [rawAliasMatrix,apply_ite star,star_zero,star_mul,star_ofNat,star_div₀,star_one,
      ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true,
      Matrix.diagonal_apply_eq,rawAliasVariance]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro ε _
    ring
  · have he (ε : Corner) (κ : Fin 4) :
        rawAliasMatrix n p ζ μ (ε,κ)*v (ε,κ)*star (rawAliasMatrix n p ζ ν (ε,κ))=0 := by
      by_cases hk : κ=μ
      · subst κ
        simp only [rawAliasMatrix,h,ite_false,star_zero,mul_zero]
      · simp only [rawAliasMatrix,hk,ite_false,zero_mul]
    simp_rw [he]
    simp only [sum_const_zero,Matrix.diagonal_apply_ne _ h]

lemma rawAverage_feynman_inverse (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,w e≠0) :
    rawAverageMatrix (momentumChar n p) ζ*(feynmanMatrix n p w)⁻¹*
        (rawAverageMatrix (momentumChar n p) ζ).conjTranspose=
      Matrix.diagonal (rawAliasVariance n p ζ (fun e=>(w e)⁻¹)) := by
  rw [feynmanMatrix_inverse n p w hw]
  dsimp only [feynmanMatrix]
  have he : rawAverageMatrix (momentumChar n p) ζ*
      (linkCellFrame n p*Matrix.diagonal (fun e=>(w e)⁻¹)*(linkCellFrame n p).conjTranspose)*
      (rawAverageMatrix (momentumChar n p) ζ).conjTranspose=
      (rawAverageMatrix (momentumChar n p) ζ*linkCellFrame n p)*Matrix.diagonal (fun e=>(w e)⁻¹)*
        (rawAverageMatrix (momentumChar n p) ζ*linkCellFrame n p).conjTranspose := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,rawAverage_alias,rawAliasMatrix_covariance]

lemma actual_covariance_diagonal (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,w e≠0) (a : ℂ) :
    covariance (feynmanMatrix n p w) (rawAverageMatrix (momentumChar n p) ζ) a=
      Matrix.diagonal (fun μ=>a⁻¹+rawAliasVariance n p ζ (fun e=>(w e)⁻¹) μ) := by
  rw [covariance,rawAverage_feynman_inverse n p ζ w hw]
  ext μ ν
  by_cases h : μ=ν
  · subst ν
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,Matrix.diagonal_apply_eq,smul_eq_mul,mul_one]
  · simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne h,Matrix.diagonal_apply_ne _ h,smul_eq_mul,mul_zero,add_zero]

def scalarBasis (ζ : Fin 4 → ℂ) : Matrix Corner FullGaugeIndex ℂ:=
  (scalarCoordinateMatrix ζ).submatrix gaugeSiteEquiv.symm id

def jointTransport {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ) :
    Matrix ((Corner × Fin 4) ⊕ Unit) JointIndex ℂ:=
  (jointCoordinateMatrix ψ ζ).submatrix jointFineEquiv.symm id

lemma scalarBasis_mulVec (ζ : Fin 4 → ℂ) (g : FullGaugeIndex → ℂ) (ε : Corner) :
    (scalarBasis ζ *ᵥ g) ε=fullGaugePotential ζ (fun i=>g (.inl i)) (g (.inr ())) ε := by
  have hg : Sum.elim (fun i=>g (.inl i)) (fun _ : Unit=>g (.inr ()))=g := by
    funext i;cases i with
    | inl i=>rfl
    | inr u=>cases u;rfl
  have h:=scalarCoordinateMatrix_mulVec_actual ζ (fun i=>g (.inl i)) (g (.inr ()))
    (gaugeSiteEquiv.symm ε)
  rw [hg,Equiv.apply_symm_apply] at h
  exact h

lemma jointTransport_mulVec {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) (w : JointIndex → ℂ) (e : (Corner × Fin 4) ⊕ Unit) :
    (jointTransport ψ ζ *ᵥ w) e=
      Sum.elim (fun l : Corner × Fin 4=>
        (freeProfile (fun i=>w (.inl i))+cellGradient ψ ζ
          (fullGaugePotential ζ (fun i=>w (.inr (.inl i))) (w (.inr (.inr ()))))) l.1 l.2)
        (fun _ : Unit=>-cellMean ζ
          (fullGaugePotential ζ (fun i=>w (.inr (.inl i))) (w (.inr (.inr ()))))) e := by
  have hw : Sum.elim (fun i=>w (.inl i))
      (Sum.elim (fun i=>w (.inr (.inl i))) (fun _ : Unit=>w (.inr (.inr ()))))=w := by
    funext i;cases i with
    | inl i=>rfl
    | inr i=>cases i with
      | inl i=>rfl
      | inr u=>cases u;rfl
  have h:=jointCoordinateMatrix_mulVec_actual ψ ζ hζ (fun i=>w (.inl i))
    (fun i=>w (.inr (.inl i))) (w (.inr (.inr ()))) (jointFineEquiv.symm e)
  rw [hw,Equiv.apply_symm_apply] at h
  exact h

lemma jointTransport_fine {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) :
    (jointTransport ψ ζ).submatrix Sum.inl id=
      join rootEmbedding (fullGradientMatrix ψ ζ*scalarBasis ζ) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [join_mulVec]
  funext e
  change (jointTransport ψ ζ *ᵥ w) (.inl e)=_
  rw [jointTransport_mulVec ψ ζ hζ,Sum.elim_inl,rootEmbedding_mulVec,←Matrix.mulVec_mulVec]
  simp only [Pi.add_apply]
  rw [fullGradientMatrix_mulVec]
  have hs : scalarBasis ζ *ᵥ (fun i=>w (.inr i))=
      fullGaugePotential ζ (fun i=>w (.inr (.inl i))) (w (.inr (.inr ()))) := by
    funext ε
    exact scalarBasis_mulVec ζ (fun i=>w (.inr i)) ε
  change _=freeProfile (fun i=>w (.inl i)) e.1 e.2+
    cellGradient ψ ζ (scalarBasis ζ *ᵥ (fun i=>w (.inr i))) e.1 e.2
  rw [hs]

lemma jointTransport_source {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,ζ μ≠0) :
    join (rawAverageMatrix ψ ζ) (coarseGaugeMatrix ψ ζ)*jointTransport ψ ζ=
      join (cellBlockMatrix ψ ζ) (0 : Matrix (Fin 4) FullGaugeIndex ℂ) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [←Matrix.mulVec_mulVec,join_mulVec,join_mulVec,Matrix.zero_mulVec,add_zero,
    cellBlockMatrix_mulVec]
  funext μ
  have hf : (fun l : Corner × Fin 4=>(jointTransport ψ ζ *ᵥ w) (.inl l))=
      (fun l : Corner × Fin 4=>(freeProfile (fun i=>w (.inl i))+cellGradient ψ ζ
        (fullGaugePotential ζ (fun i=>w (.inr (.inl i))) (w (.inr (.inr ()))))) l.1 l.2) := by
    funext l
    exact jointTransport_mulVec ψ ζ hζ w (.inl l)
  have hc : (fun u : Unit=>(jointTransport ψ ζ *ᵥ w) (.inr u))=
      (fun _ : Unit=>-cellMean ζ
        (fullGaugePotential ζ (fun i=>w (.inr (.inl i))) (w (.inr (.inr ()))))) := by
    funext u
    exact jointTransport_mulVec ψ ζ hζ w (.inr u)
  change (rawAverageMatrix ψ ζ *ᵥ (fun l=>(jointTransport ψ ζ *ᵥ w) (.inl l))) μ+
    (coarseGaugeMatrix ψ ζ *ᵥ (fun u=>(jointTransport ψ ζ *ᵥ w) (.inr u))) μ=_
  rw [hf,hc]
  change (rawAverageMatrix ψ ζ *ᵥ (fun l=>_)) μ+
    ∑_ : Unit,coarseGradient ψ ζ μ*(-cellMean ζ _)=_
  rw [rawAverageMatrix_mulVec]
  simp only [univ_unique,sum_singleton]
  rw [raw_average_compensated]
  exact (cellBlockL_apply ψ ζ _ μ).symm

lemma norm_det_jointTransport {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) :
    ‖((jointTransport ψ ζ).submatrix jointFineEquiv id).det‖=1 := by
  simpa only [jointTransport,Matrix.submatrix_submatrix,Equiv.symm_comp_self,
    Function.id_comp,Matrix.submatrix_id_id] using norm_det_jointCoordinateMatrix ψ ζ hζ



lemma linkCellFrame_unit (n : ℕ) (p : Site 4 n) : IsUnit (linkCellFrame n p) := by
  exact isUnit_iff_exists_inv.mpr ⟨(linkCellFrame n p).conjTranspose,linkCellFrame_mul_adjoint n p⟩

lemma aliasCellFrame_unit (n : ℕ) (p : Site 4 n) : IsUnit (aliasCellFrame n p) :=
  unit_of_norm_det _ (norm_det_aliasCellFrame n p)

lemma norm_det_linkCellFrame (n : ℕ) (p : Site 4 n) : ‖(linkCellFrame n p).det‖=1 := by
  have h : ‖(linkCellFrame n p).det‖^2=1 := by
    rw [←Complex.normSq_eq_norm_sq,
      ←Mettapedia.ProbabilityTheory.GaussianMatrixIntegral.gram_det_re,
      linkCellFrame_gram,Matrix.det_one]
    rfl
  nlinarith [norm_nonneg ((linkCellFrame n p).det)]

lemma feynmanMatrix_det (n : ℕ) (p : Site 4 n) (w : Corner × Fin 4 → ℂ) :
    (feynmanMatrix n p w).det=∏e,w e := by
  have h:=volume_preserving_congruence_det (Matrix.diagonal w) (linkCellFrame n p).conjTranspose
    (by simpa only [Matrix.det_conjTranspose,Complex.star_def,Complex.norm_conj] using norm_det_linkCellFrame n p)
  simpa only [Matrix.conjTranspose_conjTranspose,Matrix.det_diagonal,feynmanMatrix] using h

lemma fullGaugeGram_det (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) (w : Corner × Fin 4 → ℂ) :
    ((fullGradientMatrix (momentumChar n p) ζ).conjTranspose*feynmanMatrix n p w*
      fullGradientMatrix (momentumChar n p) ζ).det=∏ε,aliasGaugeWeight n p ζ w ε := by
  have h:=congrArg Matrix.det (fullGaugeGram_diagonalized n p ζ w)
  rw [volume_preserving_congruence_det _ _ (norm_det_aliasCellFrame n p),Matrix.det_diagonal] at h
  exact h

lemma feynmanMatrix_posDef (n : ℕ) (p : Site 4 n) (w : Corner × Fin 4 → ℂ)
    (hw : ∀e,0<w e) : (feynmanMatrix n p w).PosDef := by
  exact (Matrix.PosDef.diagonal hw).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr (linkCellFrame_unit n p))

lemma actual_conditional_posDef (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e) {a : ℂ} (ha : 0≤a) :
    (conditional (feynmanMatrix n p w) (rawAverageMatrix (momentumChar n p) ζ) a).PosDef :=
  (feynmanMatrix_posDef n p w hw).add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self _).smul ha)

lemma aliasGaugeWeight_pos (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e)
    (hd : coarseGradient (momentumChar n p) ζ≠0) (ε : Corner) :
    0<aliasGaugeWeight n p ζ w ε := by
  exact weightedGradient_pos _ _ (fun μ=>hw (ε,μ))
    (fine_gradient_ne_zero _ _ (aliasMomentum_restrict n p ε) ζ hd)

lemma fullGaugeGram_posDef (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e)
    (hd : coarseGradient (momentumChar n p) ζ≠0) :
    ((fullGradientMatrix (momentumChar n p) ζ).conjTranspose*feynmanMatrix n p w*
      fullGradientMatrix (momentumChar n p) ζ).PosDef := by
  have h : ((aliasCellFrame n p).conjTranspose*
      ((fullGradientMatrix (momentumChar n p) ζ).conjTranspose*feynmanMatrix n p w*
        fullGradientMatrix (momentumChar n p) ζ)*aliasCellFrame n p).PosDef := by
    rw [fullGaugeGram_diagonalized]
    exact Matrix.PosDef.diagonal (aliasGaugeWeight_pos n p ζ w hw hd)
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (aliasCellFrame_unit n p)).mp h

lemma norm_det_scalarBasis (ζ : Fin 4 → ℂ) :
    ‖((scalarBasis ζ).submatrix gaugeSiteEquiv id).det‖=1 := by
  simp only [scalarBasis,Matrix.submatrix_submatrix,Equiv.symm_comp_self,Function.id_comp,
    Matrix.submatrix_id_id,det_scalarCoordinateMatrix,norm_one]

lemma scalarBasis_injective (ζ : Fin 4 → ℂ) : Function.Injective (scalarBasis ζ).mulVec := by
  intro v w h
  have hv : IsUnit (scalarCoordinateMatrix ζ):=by
    rw [Matrix.isUnit_iff_isUnit_det,det_scalarCoordinateMatrix]
    exact isUnit_one
  apply Matrix.mulVec_injective_iff_isUnit.mpr hv
  funext e
  have he:=congrFun h (gaugeSiteEquiv e)
  change (scalarCoordinateMatrix ζ *ᵥ v) (gaugeSiteEquiv.symm (gaugeSiteEquiv e))=
    (scalarCoordinateMatrix ζ *ᵥ w) (gaugeSiteEquiv.symm (gaugeSiteEquiv e)) at he
  simpa only [Equiv.symm_apply_apply] using he

lemma actual_fullGaugeBasis_posDef (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e)
    (hd : coarseGradient (momentumChar n p) ζ≠0) :
    ((fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ).conjTranspose*feynmanMatrix n p w*
      (fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ)).PosDef := by
  have h:=(fullGaugeGram_posDef n p ζ w hw hd).conjTranspose_mul_mul_same
    (scalarBasis_injective ζ)
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using h

/-- The actual 49 free cell coordinates and all sixteen scalar gauge variables
instantiate the exact quotient determinant. The fine Feynman and gauge forms
are positive, rather than assumed invertible. -/
theorem actual_quotient_det (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e)
    (hd : coarseGradient (momentumChar n p) ζ≠0) {a : ℂ} (ha : 0<a) :
    ((fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ).conjTranspose*feynmanMatrix n p w*
      (fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ)).det*
      (rootEmbedding.conjTranspose*
        gaugePrecision (feynmanMatrix n p w) (fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ)*
        rootEmbedding+a • ((cellBlockMatrix (momentumChar n p) ζ).conjTranspose*
          cellBlockMatrix (momentumChar n p) ζ)).det=
      (feynmanMatrix n p w).det*a^4*
        (covariance (feynmanMatrix n p w) (rawAverageMatrix (momentumChar n p) ζ) a).det*
        ((coarseGaugeMatrix (momentumChar n p) ζ).conjTranspose*
          (covariance (feynmanMatrix n p w) (rawAverageMatrix (momentumChar n p) ζ) a)⁻¹*
          coarseGaugeMatrix (momentumChar n p) ζ).det := by
  have hn : ∀μ,ζ μ≠0:=fun μ=>norm_ne_zero_iff.mp (by rw [hζ μ];norm_num)
  exact quotient_det _ _ _ (ne_of_gt ha) (jointTransport (momentumChar n p) ζ) rootEmbedding
    (fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ) (cellBlockMatrix (momentumChar n p) ζ)
    jointFineEquiv (norm_det_jointTransport _ ζ hζ) (jointTransport_fine _ ζ hn)
    (jointTransport_source _ ζ hn) (feynmanMatrix_posDef n p w hw).isUnit
    (actual_conditional_posDef n p ζ w hw ha.le).isUnit (actual_fullGaugeBasis_posDef n p ζ w hw hd).isUnit



lemma fullGradientMatrix_recover (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ) :
    fullGradientMatrix (momentumChar n p) ζ=
      linkCellFrame n p*aliasGradientMatrix n p ζ*(aliasCellFrame n p).conjTranspose := by
  have h:=congrArg (fun M=>M*(aliasCellFrame n p).conjTranspose)
    (fullGradientMatrix_diagonalized n p ζ)
  simpa only [Matrix.mul_assoc,aliasCellFrame_mul_adjoint,Matrix.mul_one] using h

lemma actual_physicalMatrix_diagonalized (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) :
    gaugePrecision (feynmanMatrix n p w) (fullGradientMatrix (momentumChar n p) ζ)=
      linkCellFrame n p*gaugePrecision (Matrix.diagonal w) (aliasGradientMatrix n p ζ)*
        (linkCellFrame n p).conjTranspose := by
  rw [fullGradientMatrix_recover]
  rw [gaugePrecision_basis _ _ _ ((Matrix.isUnit_conjTranspose _).mpr (aliasCellFrame_unit n p))]
  exact gaugePrecision_unitary_left _ _ _ (linkCellFrame_gram n p)

/-- Four-component physical precision with its weighted gauge projection. -/
def modePrecision (d w : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ:=
  Matrix.diagonal w-Matrix.of (fun μ ν=>w μ*d μ*(∑ρ : Fin 4,star (d ρ)*w ρ*d ρ)⁻¹*star (d ν)*w ν)

def aliasPhysicalMatrix (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) : Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ:=fun e f=>
  if e.1=f.1 then modePrecision
    (modeGradient ζ (momentumChar (doubleIndex n) (aliasMomentum n p e.1)))
    (fun μ=>w (e.1,μ)) e.2 f.2 else 0

/-- Algebraic diagonal gauge correction. At a vanishing scalar weight this
definition uses only the scalar inverse convention; it does not invert a
singular full gauge matrix. -/
def aliasProjectedMatrix (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) : Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ:=
  Matrix.diagonal w-Matrix.diagonal w*aliasGradientMatrix n p ζ*
    Matrix.diagonal (fun ε=>(aliasGaugeWeight n p ζ w ε)⁻¹)*
      (aliasGradientMatrix n p ζ).conjTranspose*Matrix.diagonal w

lemma aliasProjectedMatrix_eq (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) : aliasProjectedMatrix n p ζ w=aliasPhysicalMatrix n p ζ w := by
  unfold aliasProjectedMatrix
  ext e f
  rcases e with ⟨ε,μ⟩
  rcases f with ⟨δ,ν⟩
  simp only [Matrix.sub_apply,Matrix.mul_diagonal]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  by_cases h : ε=δ
  · subst δ
    simp only [aliasGradientMatrix,apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
      sum_ite_eq,mem_univ,ite_true,aliasPhysicalMatrix,modePrecision,Matrix.sub_apply]
    congr 1
    simp only [Matrix.diagonal,Matrix.of_apply,Prod.mk.injEq,true_and]
  · simp only [aliasGradientMatrix,apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
      sum_ite_eq,mem_univ,ite_true,ite_false,aliasPhysicalMatrix,h,sub_zero]
    exact Matrix.diagonal_apply_ne _ (by intro he;exact h (congrArg Prod.fst he))


lemma alias_physicalMatrix (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hℓ : ∀ε,aliasGaugeWeight n p ζ w ε≠0) :
    gaugePrecision (Matrix.diagonal w) (aliasGradientMatrix n p ζ)=aliasPhysicalMatrix n p ζ w := by
  unfold gaugePrecision
  rw [aliasGradientMatrix_gram,diagonal_inverse _ hℓ]
  exact aliasProjectedMatrix_eq n p ζ w

lemma actual_root_physicalMatrix (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hℓ : ∀ε,aliasGaugeWeight n p ζ w ε≠0) :
    gaugePrecision (feynmanMatrix n p w) (fullGradientMatrix (momentumChar n p) ζ)=
      linkCellFrame n p*aliasPhysicalMatrix n p ζ w*(linkCellFrame n p).conjTranspose := by
  rw [actual_physicalMatrix_diagonalized,alias_physicalMatrix n p ζ w hℓ]

lemma rootEmbedding_entry (e : Corner × Fin 4) (f : FreeCell) :
    rootEmbedding e f=if e=f.val then 1 else 0 := by
  have h:=congrFun (rootEmbedding_mulVec (Pi.single f (1:ℂ))) e
  rw [Matrix.mulVec_single_one] at h
  change rootEmbedding e f=freeProfile (Pi.single f (1:ℂ)) e.1 e.2 at h
  rw [h]
  unfold freeProfile
  by_cases he : IsCellTree e
  · rw [dite_eq_left he]
    have hn : e≠f.val:=by intro h;exact f.property (h ▸ he)
    simp only [hn,ite_false]
  · rw [dite_eq_right he]
    simp [Pi.single_apply,Subtype.ext_iff,eq_comm]

lemma rootEmbedding_restrict (M : Matrix (Corner × Fin 4) (Corner × Fin 4) ℂ) :
    rootEmbedding.conjTranspose*M*rootEmbedding=M.submatrix Subtype.val Subtype.val := by
  ext e f
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,rootEmbedding_entry,apply_ite star,
    star_one,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,
    sum_ite_eq',mem_univ,ite_true,Matrix.submatrix_apply]

lemma spectralMatrix_root_alias (n : ℕ) (p : Site 4 n)
    (K : AddChar (Site 4 (doubleIndex n)) ℂ → Matrix (Fin 4) (Fin 4) ℂ) :
    rootEmbedding.conjTranspose*
      (linkCellFrame n p*Matrix.of (fun e f : Corner × Fin 4=>if e.1=f.1 then
        K (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2 f.2 else 0)*
          (linkCellFrame n p).conjTranspose)*rootEmbedding=aliasMatrix (momentumChar n p) K := by
  rw [rootEmbedding_restrict]
  ext e f
  rw [aliasMatrix_momentum]
  rcases e with ⟨⟨δ,μ⟩,he⟩
  rcases f with ⟨⟨κ,ν⟩,hf⟩
  change ∑a : Corner × Fin 4,
      (linkCellFrame n p*Matrix.of (fun e f : Corner × Fin 4=>if e.1=f.1 then
        K (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2 f.2 else 0)) (δ,μ) a*
          star (linkCellFrame n p (κ,ν) a)=_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.of_apply]
  simp only [linkCellFrame,Matrix.kronecker_apply,Matrix.one_apply,ite_mul,mul_ite,
    mul_zero,zero_mul,mul_one,one_mul,sum_ite_eq',sum_ite_eq,mem_univ,ite_true]
  simp only [aliasCellFrame,star_mul,star_div₀,star_ofNat,star_one]
  rw [mul_sum]
  apply sum_congr rfl
  intro ε _
  simp only [apply_ite star,star_zero,star_mul,star_ofNat,star_div₀,star_one,
    ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
    sum_ite_eq,sum_ite_eq',mem_univ,ite_true]
  ring



lemma actual_freePrecision_alias (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ)
    (hℓ : ∀ε,aliasGaugeWeight n p ζ
      (fun e=>w (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2) ε≠0) :
    rootEmbedding.conjTranspose*gaugePrecision
      (feynmanMatrix n p (fun e=>w (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2))
      (fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ)*rootEmbedding=
    aliasMatrix (momentumChar n p) (fun χ=>modePrecision (modeGradient ζ χ) (w χ)) := by
  rw [gaugePrecision_rectangular_basis _ _ _ gaugeSiteEquiv (norm_det_scalarBasis ζ),
    actual_root_physicalMatrix n p ζ _ hℓ]
  exact spectralMatrix_root_alias n p (fun χ=>modePrecision (modeGradient ζ χ) (w χ))

lemma actual_fullGaugeBasis_det (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) :
    ((fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ).conjTranspose*feynmanMatrix n p w*
      (fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ)).det=
        ∏ε,aliasGaugeWeight n p ζ w ε := by
  have h:=rectangular_congruence_det
    ((fullGradientMatrix (momentumChar n p) ζ).conjTranspose*feynmanMatrix n p w*
      fullGradientMatrix (momentumChar n p) ζ) (scalarBasis ζ) gaugeSiteEquiv (norm_det_scalarBasis ζ)
  rw [fullGaugeGram_det] at h
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using h


lemma rawAliasVariance_nonneg (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (v : Corner × Fin 4 → ℂ) (hv : ∀e,0≤v e) (μ : Fin 4) :
    0≤rawAliasVariance n p ζ v μ := by
  apply mul_nonneg (by norm_num [Complex.le_def,Complex.div_re,Complex.div_im,Complex.normSq] : (0:ℂ)≤1/16)
  apply sum_nonneg
  intro ε _
  exact star_right_conjugate_nonneg (hv (ε,μ)) _

lemma coarseVariance_pos (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e) {a : ℂ} (ha : 0<a) (μ : Fin 4) :
    0<a⁻¹+rawAliasVariance n p ζ (fun e=>(w e)⁻¹) μ :=
  add_pos_of_pos_of_nonneg (inv_pos.mpr ha)
    (rawAliasVariance_nonneg n p ζ _ (fun e=>(inv_pos.mpr (hw e)).le) μ)

lemma coarseGaugeFactor_det {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (v : Fin 4 → ℂ) (hv : ∀μ,v μ≠0) :
    ((coarseGaugeMatrix ψ ζ).conjTranspose*(Matrix.diagonal v)⁻¹*coarseGaugeMatrix ψ ζ).det=
      ∑μ : Fin 4,star (coarseGradient ψ ζ μ)*(v μ)⁻¹*coarseGradient ψ ζ μ := by
  rw [diagonal_inverse v hv,Matrix.det_unique]
  change (∑μ : Fin 4,((coarseGaugeMatrix ψ ζ).conjTranspose*Matrix.diagonal (fun e=>(v e)⁻¹)) () μ*coarseGaugeMatrix ψ ζ μ ())=_
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,coarseGaugeMatrix]

/-- Complete one-cell conditional determinant for the actual Wilson alias
form. The raw averaging noise is explicit, and all gauge factors are retained.
The coarse covariant zero mode is excluded, not inverted. -/
theorem actual_conditional_determinant (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1)
    (w : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) (hw : ∀χ μ,0<w χ μ)
    (hd : coarseGradient (momentumChar n p) ζ≠0) {α : ℝ} (hα : 0<α) :
    let wloc:=fun e : Corner × Fin 4=>w (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2
    let D:=fun μ=>(α:ℂ)⁻¹+rawAliasVariance n p ζ (fun e=>(wloc e)⁻¹) μ
    (∏ε,aliasGaugeWeight n p ζ wloc ε)*
      (cellConditional (momentumChar n p) α ζ
        (fun χ=>modePrecision (modeGradient ζ χ) (w χ))).det=
      (∏e,wloc e)*(α:ℂ)^4*(∏μ,D μ)*
        (∑μ : Fin 4,star (coarseGradient (momentumChar n p) ζ μ)*(D μ)⁻¹*
          coarseGradient (momentumChar n p) ζ μ) := by
  dsimp only
  let wloc:=fun e : Corner × Fin 4=>w (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2
  have hwloc : ∀e,0<wloc e:=fun e=>hw _ _
  have ha : (0:ℂ)<(α:ℂ):=Complex.zero_lt_real.mpr hα
  have hℓ : ∀ε,aliasGaugeWeight n p ζ wloc ε≠0:=
    fun ε=>ne_of_gt (aliasGaugeWeight_pos n p ζ wloc hwloc hd ε)
  have h:=actual_quotient_det n p ζ hζ wloc hwloc hd ha
  rw [actual_fullGaugeBasis_det,actual_freePrecision_alias n p ζ w hℓ,
    feynmanMatrix_det,actual_covariance_diagonal n p ζ wloc (fun e=>ne_of_gt (hwloc e)),
    Matrix.det_diagonal,coarseGaugeFactor_det] at h
  · exact h
  · intro μ
    exact ne_of_gt (coarseVariance_pos n p ζ wloc hwloc ha μ)



lemma coarseGaugeMatrix_injective {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (hd : coarseGradient ψ ζ≠0) : Function.Injective (coarseGaugeMatrix ψ ζ).mulVec := by
  obtain ⟨μ,hμ⟩ : ∃μ,coarseGradient ψ ζ μ≠0 := by
    by_contra hn
    apply hd
    funext μ
    have h : ∀μ,coarseGradient ψ ζ μ=0:=by simpa only [not_exists,not_not] using hn
    exact h μ
  intro v w h
  funext u
  cases u
  have he:=congrFun h μ
  change (∑_ : Unit,coarseGradient ψ ζ μ*v ())=(∑_ : Unit,coarseGradient ψ ζ μ*w ()) at he
  simp only [univ_unique,sum_singleton] at he
  exact mul_left_cancel₀ hμ he

lemma actual_covariance_posDef (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e) {a : ℂ} (ha : 0<a) :
    (covariance (feynmanMatrix n p w) (rawAverageMatrix (momentumChar n p) ζ) a).PosDef := by
  rw [actual_covariance_diagonal n p ζ w (fun e=>ne_of_gt (hw e))]
  exact Matrix.PosDef.diagonal (coarseVariance_pos n p ζ w hw ha)

lemma actual_coarseGaugeFactor_posDef (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e)
    (hd : coarseGradient (momentumChar n p) ζ≠0) {a : ℂ} (ha : 0<a) :
    ((coarseGaugeMatrix (momentumChar n p) ζ).conjTranspose*
      (covariance (feynmanMatrix n p w) (rawAverageMatrix (momentumChar n p) ζ) a)⁻¹*
        coarseGaugeMatrix (momentumChar n p) ζ).PosDef :=
  (actual_covariance_posDef n p ζ w hw ha).inv.conjTranspose_mul_mul_same
    (coarseGaugeMatrix_injective _ ζ hd)

lemma actual_rootConditional_unit (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1) (w : Corner × Fin 4 → ℂ) (hw : ∀e,0<w e)
    (hd : coarseGradient (momentumChar n p) ζ≠0) {a : ℂ} (ha : 0<a) :
    IsUnit (conditional (rootEmbedding.conjTranspose*
        gaugePrecision (feynmanMatrix n p w) (fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ)*
          rootEmbedding) (cellBlockMatrix (momentumChar n p) ζ) a) := by
  have h:=actual_quotient_det n p ζ hζ w hw hd ha
  have hW:=((Matrix.isUnit_iff_isUnit_det _).mp (feynmanMatrix_posDef n p w hw).isUnit)
  have hD:=((Matrix.isUnit_iff_isUnit_det _).mp (actual_covariance_posDef n p ζ w hw ha).isUnit)
  have hF:=((Matrix.isUnit_iff_isUnit_det _).mp (actual_coarseGaugeFactor_posDef n p ζ w hw hd ha).isUnit)
  have hn : (feynmanMatrix n p w).det*a^4*
      (covariance (feynmanMatrix n p w) (rawAverageMatrix (momentumChar n p) ζ) a).det*
      ((coarseGaugeMatrix (momentumChar n p) ζ).conjTranspose*
        (covariance (feynmanMatrix n p w) (rawAverageMatrix (momentumChar n p) ζ) a)⁻¹*
          coarseGaugeMatrix (momentumChar n p) ζ).det≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hW.ne_zero (pow_ne_zero _ (ne_of_gt ha))) hD.ne_zero) hF.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply hn
  rw [←h]
  change _*(conditional (rootEmbedding.conjTranspose*
    gaugePrecision (feynmanMatrix n p w) (fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ)*
      rootEmbedding) (cellBlockMatrix (momentumChar n p) ζ) a).det=0
  rw [hz,mul_zero]

lemma gaugePrecision_coarse {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (ζ : Fin 4 → ℂ)
    (w : Fin 4 → ℂ) :
    gaugePrecision (Matrix.diagonal w) (coarseGaugeMatrix ψ ζ)=modePrecision (coarseGradient ψ ζ) w := by
  let ℓ:=∑μ : Fin 4,star (coarseGradient ψ ζ μ)*w μ*coarseGradient ψ ζ μ
  have he : ((coarseGaugeMatrix ψ ζ).conjTranspose*Matrix.diagonal w*coarseGaugeMatrix ψ ζ) () ()=ℓ := by
    change (∑μ : Fin 4,((coarseGaugeMatrix ψ ζ).conjTranspose*Matrix.diagonal w) () μ*
      coarseGaugeMatrix ψ ζ μ ())=ℓ
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,coarseGaugeMatrix,ℓ]
  have hi : ((coarseGaugeMatrix ψ ζ).conjTranspose*Matrix.diagonal w*coarseGaugeMatrix ψ ζ)⁻¹=
      Matrix.diagonal (fun _ : Unit=>ℓ⁻¹) := by
    rw [Matrix.inv_subsingleton]
    congr 1
    funext u
    cases u
    rw [he,Ring.inverse_eq_inv]
  unfold gaugePrecision
  rw [hi]
  ext μ ν
  simp only [modePrecision,Matrix.sub_apply,Matrix.of_apply]
  refine congrArg₂ (fun x y : ℂ => x - y) rfl ?_
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  simp only [univ_unique,sum_singleton,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.conjTranspose_apply,coarseGaugeMatrix]
  rfl

/-- The exact generated symbol is the weighted physical projection of the
explicit diagonal propagator. All positivity and coordinate hypotheses are
instantiated. This is a precision identity, before choosing a real or complex
Gaussian covariance convention. -/
theorem actual_generated_precision (n : ℕ) (p : Site 4 n) (ζ : Fin 4 → ℂ)
    (hζ : ∀μ,‖ζ μ‖=1)
    (w : AddChar (Site 4 (doubleIndex n)) ℂ → Fin 4 → ℂ) (hw : ∀χ μ,0<w χ μ)
    (hd : coarseGradient (momentumChar n p) ζ≠0) {α : ℝ} (hα : 0<α) :
    let wloc:=fun e : Corner × Fin 4=>w (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2
    let D:=fun μ=>(α:ℂ)⁻¹+rawAliasVariance n p ζ (fun e=>(wloc e)⁻¹) μ
    generatedSymbol α ζ (fun χ=>modePrecision (modeGradient ζ χ) (w χ)) (momentumChar n p)=
      modePrecision (coarseGradient (momentumChar n p) ζ) (fun μ=>(D μ)⁻¹) := by
  dsimp only
  let wloc:=fun e : Corner × Fin 4=>w (momentumChar (doubleIndex n) (aliasMomentum n p e.1)) e.2
  have hwloc : ∀e,0<wloc e:=fun e=>hw _ _
  have ha : (0:ℂ)<(α:ℂ):=Complex.zero_lt_real.mpr hα
  have hn : ∀μ,ζ μ≠0:=fun μ=>norm_ne_zero_iff.mp (by rw [hζ μ];norm_num)
  have hℓ : ∀ε,aliasGaugeWeight n p ζ wloc ε≠0:=
    fun ε=>ne_of_gt (aliasGaugeWeight_pos n p ζ wloc hwloc hd ε)
  have h:=quotient_precision (feynmanMatrix n p wloc) (rawAverageMatrix (momentumChar n p) ζ)
    (coarseGaugeMatrix (momentumChar n p) ζ) (ne_of_gt ha) (jointTransport (momentumChar n p) ζ)
    rootEmbedding (fullGradientMatrix (momentumChar n p) ζ*scalarBasis ζ)
    (cellBlockMatrix (momentumChar n p) ζ) jointFineEquiv (norm_det_jointTransport _ ζ hζ)
    (jointTransport_fine _ ζ hn) (jointTransport_source _ ζ hn)
    (feynmanMatrix_posDef n p wloc hwloc).isUnit (actual_conditional_posDef n p ζ wloc hwloc ha.le).isUnit
    (actual_fullGaugeBasis_posDef n p ζ wloc hwloc hd).isUnit
    (actual_coarseGaugeFactor_posDef n p ζ wloc hwloc hd ha).isUnit
    (actual_rootConditional_unit n p ζ hζ wloc hwloc hd ha)
  rw [actual_freePrecision_alias n p ζ w hℓ,
    actual_covariance_diagonal n p ζ wloc (fun e=>ne_of_gt (hwloc e)),
    diagonal_inverse _ (fun μ=>ne_of_gt (coarseVariance_pos n p ζ wloc hwloc ha μ)),gaugePrecision_coarse] at h
  exact h



lemma modeLaplacian_weight {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ) : (∑ρ : Fin 4,star (modeGradient ζ ψ ρ)*modeLaplacian ζ ψ*modeGradient ζ ψ ρ)=
    (modeLaplacian ζ ψ)^2 := by
  calc
    _=modeLaplacian ζ ψ*(∑ρ : Fin 4,star (modeGradient ζ ψ ρ)*modeGradient ζ ψ ρ):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro ρ _
      ring
    _=_:=by change modeLaplacian ζ ψ*modeLaplacian ζ ψ=_;ring

lemma modePrecision_maxwell {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient ζ ψ≠0) :
    modePrecision (modeGradient ζ ψ) (fun _=>modeLaplacian ζ ψ)=maxwellSymbol ζ ψ := by
  have hLap : modeLaplacian ζ ψ≠0:=ne_of_gt (modeLaplacian_pos ζ ψ hd)
  have he:=modeLaplacian_weight ζ ψ
  rw [maxwellSymbol_hodge]
  ext μ ν
  simp only [modePrecision,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul]
  rw [he]
  by_cases h : μ=ν
  · subst ν
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,mul_one]
    field_simp [hLap]
  · simp only [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h,mul_zero]
    field_simp [hLap]

/-- The complete per-mode determinant factor, including its scalar gauge
factor. This polynomial expression avoids a gratuitous inverse of D. -/
def modeDetFactor (d D : Fin 4 → ℂ) : ℂ :=
  ∑μ : Fin 4,star (d μ)*d μ*∏ν ∈ (univ.erase μ),D ν

lemma modeDetFactor_eq (d D : Fin 4 → ℂ) (hD : ∀μ,D μ≠0) :
    modeDetFactor d D=(∏μ,D μ)*(∑μ : Fin 4,star (d μ)*(D μ)⁻¹*d μ) := by
  unfold modeDetFactor
  rw [mul_sum]
  apply sum_congr rfl
  intro μ _
  have he : (∏ν : Fin 4,D ν)=(∏ν ∈ univ.erase μ,D ν)*D μ :=
    (prod_erase_mul _ _ (mem_univ μ)).symm
  rw [he]
  field_simp [hD μ]

lemma modeDetFactor_bare {n : ℕ} (ζ : Fin 4 → ℂ) (ψ : AddChar (Site 4 n) ℂ)
    (hd : modeGradient ζ ψ≠0) :
    modeDetFactor (modeGradient ζ ψ) (fun _=>(modeLaplacian ζ ψ)⁻¹)=
      ((modeLaplacian ζ ψ)^2)⁻¹ := by
  have hLap : modeLaplacian ζ ψ≠0:=ne_of_gt (modeLaplacian_pos ζ ψ hd)
  rw [modeDetFactor_eq _ _ (fun _=>inv_ne_zero hLap)]
  simp only [prod_const,card_univ,Fintype.card_fin,inv_inv]
  have he:=modeLaplacian_weight ζ ψ
  rw [he]
  field_simp

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaugePropagator
