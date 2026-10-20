import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGaussian
import Mettapedia.ProbabilityTheory.GaussianSchurComplement

/-!
# Exact all-depth Schur elimination of the actual Wilson Haar tangent

Only the finest lattice contributes a bare Maxwell action. Every older
parent-child mismatch remains explicit. Replacing the finest action by an
arbitrary generated precision gives an exact block matrix identity; its
Schur complement has the same history form with the next generated link
action. Positivity passes to the conditional and the remaining precision.

Starting from the actual Wilson Gram matrix, the full determinant equals
the product of every conditional determinant, from finest to coarsest,
with changing volumes and compatible Cartan backgrounds retained. The
actual normalized Haar free-energy limit uses this complete product.

This is finite-dimensional exact elimination. Fourier alias identification,
determinant ordering, and relative finite-beta estimates uniform in volume
are additional obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical ComplexOrder Matrix Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSchur
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedRooted
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedCartanJets SU2WilsonAveragedGaussian
open Mettapedia.ProbabilityTheory.GaussianSchurComplement

def fineMatrix (n j : ℕ) : Matrix (Link 4 (scaleIndex n (j+1))) (NoiseIndex n j) ℂ:=
  LinearMap.toMatrix' (finestL n j)

def penaltyMatrix (n j : ℕ) (u : ℕ → Fin 4 → ℂ) : Matrix (PenaltyRow n j) (NoiseIndex n j) ℂ:=
  LinearMap.toMatrix' (penaltyL n u j)

def rootBlockMatrix (n : ℕ) (ζ : Fin 4 → ℂ) : Matrix (Link 4 n) (RootIndex n) ℂ:=
  LinearMap.toMatrix' ((blockL ζ).comp (extendL n))

lemma fineMatrix_mulVec (n j : ℕ) (a : NoiseIndex n j → ℂ) : fineMatrix n j *ᵥ a=finestL n j a :=
  LinearMap.toMatrix'_mulVec _ _

lemma penaltyMatrix_mulVec (n j : ℕ) (u : ℕ → Fin 4 → ℂ) (a : NoiseIndex n j → ℂ) :
    penaltyMatrix n j u *ᵥ a=penaltyL n u j a := LinearMap.toMatrix'_mulVec _ _

lemma rootBlockMatrix_mulVec (n : ℕ) (ζ : Fin 4 → ℂ) (a : RootIndex n → ℂ) :
    rootBlockMatrix n ζ *ᵥ a=blockL ζ (extendL n a) := LinearMap.toMatrix'_mulVec _ _

lemma sqrt_star_mul {α : ℝ} (hα : 0≤α) :
    star (Real.sqrt α:ℂ)*(Real.sqrt α:ℂ)=(α:ℂ) := by
  rw [Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,←pow_two,Real.sq_sqrt hα]

def oldPrecision (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : Matrix (NoiseIndex n j) (NoiseIndex n j) ℂ:=
  (α:ℂ) • ((fineMatrix n j).conjTranspose*fineMatrix n j+
    (penaltyMatrix n j u).conjTranspose*penaltyMatrix n j u)

def crossCoupling (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    Matrix (NoiseIndex n j) (RootIndex (scaleIndex n (j+1))) ℂ:=
  -((α:ℂ) • ((fineMatrix n j).conjTranspose*rootBlockMatrix (scaleIndex n (j+1))
    (fun μ=>(u (j+2) μ)^2)))

lemma crossCoupling_conjTranspose (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    (crossCoupling n j α u).conjTranspose=
      -((α:ℂ) • ((rootBlockMatrix (scaleIndex n (j+1)) (fun μ=>(u (j+2) μ)^2)).conjTranspose*
        fineMatrix n j)) := by
  simp only [crossCoupling,Matrix.conjTranspose_neg,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

def extendMatrix (n : ℕ) : Matrix (Link 4 (doubleIndex n)) (RootIndex n) ℂ:=
  LinearMap.toMatrix' (extendL n)

def curlMatrix (n : ℕ) (ζ : Fin 4 → ℂ) : Matrix (Plaquette 4 n) (Link 4 n) ℂ:=
  LinearMap.toMatrix' (curlL ζ)

def maxwellPrecision (n : ℕ) (ζ : Fin 4 → ℂ) : Matrix (Link 4 n) (Link 4 n) ℂ:=
  (curlMatrix n ζ).conjTranspose*curlMatrix n ζ

def historyPrecision (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ) :
    Matrix (NoiseIndex n j) (NoiseIndex n j) ℂ:=
  (fineMatrix n j).conjTranspose*A*fineMatrix n j+
    (α:ℂ) • ((penaltyMatrix n j u).conjTranspose*penaltyMatrix n j u)

lemma rowMatrix_stack (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) :
    rowMatrix n j α u=stack (curlMatrix (scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2)*fineMatrix n j)
      ((Real.sqrt α:ℂ) • penaltyMatrix n j u) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  rw [rowMatrix_mulVec,stack_mulVec,←Matrix.mulVec_mulVec,fineMatrix_mulVec,
    Matrix.smul_mulVec,penaltyMatrix_mulVec]
  have hc : curlMatrix (scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2) *ᵥ finestL n j z=
      curlL (fun μ=>(u (j+1) μ)^2) (finestL n j z):=LinearMap.toMatrix'_mulVec _ _
  rw [hc]
  funext r
  cases r <;> rfl

theorem gramMatrix_eq_historyPrecision {α : ℝ} (hα : 0≤α) (n j : ℕ) (u : ℕ → Fin 4 → ℂ) :
    gramMatrix n j α u=historyPrecision n j α u
      (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2)) := by
  rw [gramMatrix,rowMatrix_stack,stack_gram,smul_gram,sqrt_star_mul hα]
  simp only [historyPrecision,maxwellPrecision,Matrix.conjTranspose_mul,Matrix.mul_assoc]

lemma fineMatrix_succ (n j : ℕ) :
    fineMatrix n (j+1)=join (0 : Matrix (Link 4 (scaleIndex n (j+2))) (NoiseIndex n j) ℂ)
      (extendMatrix (scaleIndex n (j+1))) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  rw [fineMatrix_mulVec,join_mulVec,Matrix.zero_mulVec,zero_add]
  exact (LinearMap.toMatrix'_mulVec (extendL (scaleIndex n (j+1))) (z ∘ Sum.inr)).symm

lemma penaltyMatrix_succ (n j : ℕ) (u : ℕ → Fin 4 → ℂ) :
    penaltyMatrix n (j+1) u=Matrix.fromBlocks (fineMatrix n j)
      (-rootBlockMatrix (scaleIndex n (j+1)) (fun μ=>(u (j+2) μ)^2)) (penaltyMatrix n j u) 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  rw [penaltyMatrix_mulVec]
  erw [Matrix.fromBlocks_mulVec]
  simp only [fineMatrix_mulVec,Matrix.neg_mulVec,rootBlockMatrix_mulVec,
    penaltyMatrix_mulVec,Matrix.zero_mulVec,add_zero]
  funext r
  cases r with
  | inl l=>rfl
  | inr r=>rfl

def conditionalPrecision (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ) :
    Matrix (RootIndex n) (RootIndex n) ℂ:=
  (extendMatrix n).conjTranspose*A*extendMatrix n+
    (α:ℂ) • ((rootBlockMatrix n ζ).conjTranspose*rootBlockMatrix n ζ)

def eliminatedPrecision (n : ℕ) (α : ℝ) (ζ : Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ) :
    Matrix (Link 4 n) (Link 4 n) ℂ:=
  (α:ℂ) • 1-(α:ℂ)^2 •
    (rootBlockMatrix n ζ*(conditionalPrecision n α ζ A)⁻¹*(rootBlockMatrix n ζ).conjTranspose)

theorem historyPrecision_succ_blocks (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (A : Matrix (Link 4 (scaleIndex n (j+2))) (Link 4 (scaleIndex n (j+2))) ℂ) :
    historyPrecision n (j+1) α u A=Matrix.fromBlocks (oldPrecision n j α u) (crossCoupling n j α u)
      (crossCoupling n j α u).conjTranspose
      (conditionalPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A) := by
  unfold historyPrecision
  rw [fineMatrix_succ,penaltyMatrix_succ,join_conjTranspose,stack_mul,stack_mul_join,
    Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,
    neg_neg,add_zero]
  erw [Matrix.fromBlocks_smul,Matrix.fromBlocks_add]
  rw [crossCoupling_conjTranspose]
  simp only [oldPrecision,crossCoupling,conditionalPrecision,smul_neg,zero_add]

lemma historyPrecision_schur_eq_generated (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (A : Matrix (Link 4 (scaleIndex n (j+2))) (Link 4 (scaleIndex n (j+2))) ℂ) :
    oldPrecision n j α u-crossCoupling n j α u*
      (conditionalPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)⁻¹*
        (crossCoupling n j α u).conjTranspose=
      historyPrecision n j α u (eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A) := by
  unfold oldPrecision
  rw [crossCoupling_conjTranspose]
  unfold crossCoupling historyPrecision eliminatedPrecision
  simp only [Matrix.mul_neg,Matrix.neg_mul,neg_neg]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,pow_two,Matrix.mul_assoc]
  abel

lemma conditionalPrecision_posDef (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (A : Matrix (Link 4 (scaleIndex n (j+2))) (Link 4 (scaleIndex n (j+2))) ℂ)
    (h : (historyPrecision n (j+1) α u A).PosDef) :
    (conditionalPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A).PosDef := by
  have hB:=historyPrecision_succ_blocks n j α u A ▸ h
  exact hB.submatrix Sum.inr_injective

lemma historyPrecision_eliminated_posDef (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (A : Matrix (Link 4 (scaleIndex n (j+2))) (Link 4 (scaleIndex n (j+2))) ℂ)
    (h : (historyPrecision n (j+1) α u A).PosDef) :
    (historyPrecision n j α u (eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)).PosDef := by
  rw [←historyPrecision_schur_eq_generated]
  exact schur_posDef _ _ _ (historyPrecision_succ_blocks n j α u A ▸ h)
    (conditionalPrecision_posDef n j α u A h)

lemma det_historyPrecision_succ (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (A : Matrix (Link 4 (scaleIndex n (j+2))) (Link 4 (scaleIndex n (j+2))) ℂ)
    (h : (historyPrecision n (j+1) α u A).PosDef) :
    (historyPrecision n (j+1) α u A).det=
      (conditionalPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A).det*
      (historyPrecision n j α u (eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)).det := by
  let _ := (conditionalPrecision_posDef n j α u A h).isUnit.invertible
  have he:=Matrix.det_fromBlocks₂₂ (oldPrecision n j α u) (crossCoupling n j α u)
    (crossCoupling n j α u).conjTranspose
    (conditionalPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)
  rw [Matrix.invOf_eq_nonsing_inv,historyPrecision_schur_eq_generated] at he
  have hg:=congrArg Matrix.det (historyPrecision_succ_blocks n j α u A)
  apply hg.trans
  convert he using 1; congr 1

lemma penaltyMatrix_zero (n : ℕ) (u : ℕ → Fin 4 → ℂ) :
    penaltyMatrix n 0 u=-rootBlockMatrix n (fun μ=>(u 1 μ)^2) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  rw [penaltyMatrix_mulVec,Matrix.neg_mulVec,rootBlockMatrix_mulVec]
  funext l
  change 0-blockL (fun μ=>(u 1 μ)^2) (extendL n z) l=_
  simp only [zero_sub,Pi.neg_apply]

lemma historyPrecision_zero (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ)
    (A : Matrix (Link 4 (doubleIndex n)) (Link 4 (doubleIndex n)) ℂ) :
    historyPrecision n 0 α u A=conditionalPrecision n α (fun μ=>(u 1 μ)^2) A := by
  unfold historyPrecision
  rw [penaltyMatrix_zero]
  simp only [Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have hf : fineMatrix n 0=extendMatrix n := by
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    rw [fineMatrix_mulVec]
    exact (LinearMap.toMatrix'_mulVec (extendL n) z).symm
  rw [hf]
  rfl

def determinantProduct (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : (j : ℕ) →
    Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ → ℂ
  | 0,A=>(conditionalPrecision n α (fun μ=>(u 1 μ)^2) A).det
  | j+1,A=>(conditionalPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A).det*
    determinantProduct n α u j (eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)

theorem det_historyPrecision (n : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : ∀j
    (A : Matrix (Link 4 (scaleIndex n (j+1))) (Link 4 (scaleIndex n (j+1))) ℂ),
    (historyPrecision n j α u A).PosDef →
      (historyPrecision n j α u A).det=determinantProduct n α u j A := by
  intro j
  induction j with
  | zero=>
    intro A _
    simp only [determinantProduct]
    have he:=congrArg (fun M : Matrix (NoiseIndex n 0) (NoiseIndex n 0) ℂ=>M.det)
      (historyPrecision_zero n α u A)
    convert he using 1; congr 1
  | succ j ih=>
    intro A h
    have he:=det_historyPrecision_succ n j α u A h
    have hi:=ih (eliminatedPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A)
      (historyPrecision_eliminated_posDef n j α u A h)
    exact he.trans (congrArg
      (fun z : ℂ=>(conditionalPrecision (scaleIndex n (j+1)) α (fun μ=>(u (j+2) μ)^2) A).det*z) hi)

/-- The complete finest-to-coarsest determinant product for the actual charged Wilson tangent. -/
def chargedDeterminant (n j : ℕ) (α : ℝ) (u : ℕ → Fin 4 → ℂ) : ℂ:=
  determinantProduct n α u j (maxwellPrecision (scaleIndex n (j+1)) (fun μ=>(u (j+1) μ)^2))

theorem det_gramMatrix {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    (gramMatrix n j α (fun k μ=>(b k μ:ℂ))).det=
      chargedDeterminant n j α (fun k μ=>(b k μ:ℂ)) := by
  have he:=gramMatrix_eq_historyPrecision hα.le n j (fun k μ=>(b k μ:ℂ))
  exact (congrArg Matrix.det he).trans
    (det_historyPrecision n α _ j _ (he ▸ gramMatrix_posDef hα n j b hb))

/-- The actual normalized nonlinear Haar limit uses every generated conditional determinant. -/
theorem tendsto_generatedFreeEnergy_schur {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    Tendsto (fun t : ℝ=>SU2WilsonAveragedLaplace.generatedFreeEnergy n j ((t^2)⁻¹) α (circleFamily n b 0))
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (Real.log (chargedDeterminant n j α (fun k μ=>(b k μ:ℂ))).re-
        Real.log (chargedDeterminant n j α (fun _ _=>1)).re)) := by
  have h:=tendsto_generatedFreeEnergy_det hα n j b hb
  have h1:=det_gramMatrix hα n j (fun _ _=>1) (by intros;simp)
  simp only [Circle.coe_one] at h1
  rw [det_gramMatrix hα n j b hb,h1] at h
  exact h

/-- A sign reversal in the complete product would refute eventual flat-field nonnegativity. -/
theorem frequently_negative_of_chargedDeterminant_lt {α : ℝ} (hα : 0<α) (n j : ℕ)
    (b : ℕ → Fin 4 → Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (hd : (chargedDeterminant n j α (fun k μ=>(b k μ:ℂ))).re<
      (chargedDeterminant n j α (fun _ _=>1)).re) :
    ∃ᶠβ : ℝ in atTop,SU2WilsonAveragedLaplace.generatedFreeEnergy n j β α (circleFamily n b 0)<0 := by
  apply frequently_negative_of_gramMatrix_det_lt hα n j b hb
  have h1:=det_gramMatrix hα n j (fun _ _=>1) (by intros;simp)
  simp only [Circle.coe_one] at h1
  simpa only [det_gramMatrix hα n j b hb,h1] using hd

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSchur
