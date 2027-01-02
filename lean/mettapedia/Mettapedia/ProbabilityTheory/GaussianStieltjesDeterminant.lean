import Mettapedia.ProbabilityTheory.GaussianCyclicElimination
import Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.EquivFin

/-!
# Signed spectral comparison for finite Gaussian Stieltjes determinants

A finite resolvent matrix `C + Vᴴ (T-X)⁻¹ V` has an exact cleared block
determinant. When the Hermitian constant is invertible, the same polynomial
is its determinant times the characteristic determinant of
`T + V C⁻¹ Vᴴ`. Every pole and eigenvalue multiplicity is retained.

The perturbation acts through only `card(m)` coordinates. Explicit
linear-map injections prove the negative-eigenvalue bound and threshold
interlacing. Enough low poles and an excluded real interval therefore
supply positive partners for all negative roots. Exact cyclic character
products and signed radius pairing compare the full temporal determinant
products, including zero periodic reference products. No positivity of
`C`, simple-spectrum hypothesis or infinite-volume limit is assumed.

Positive scalar regularizations are eventually nonsingular; the cleared
cyclic determinant product is continuous as the regularization vanishes.
The actual Wilson residue representation and its quantitative hypotheses
are instantiated in the Yang--Mills temporal spectrum module.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter
open scoped Classical Matrix ComplexOrder Topology

namespace Mettapedia.ProbabilityTheory.GaussianStieltjesDeterminant

open Mettapedia.ProbabilityTheory.GaussianCyclicElimination

variable {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]

def poleMatrix (t : p → ℝ) (X : ℂ) : Matrix p p ℂ:=Matrix.diagonal (fun i=>(t i:ℂ)-X)

def resolventMatrix (C : Matrix m m ℂ) (V : Matrix p m ℂ) (t : p → ℝ) (X : ℂ) : Matrix m m ℂ:=
  C+Vᴴ*Matrix.diagonal (fun i=>((t i:ℂ)-X)⁻¹)*V

def spectralMatrix (C : Matrix m m ℂ) (V : Matrix p m ℂ) (t : p → ℝ) : Matrix p p ℂ:=
  Matrix.diagonal (fun i=>(t i:ℂ))+V*C⁻¹*Vᴴ

def blockMatrix (C : Matrix m m ℂ) (V : Matrix p m ℂ) (t : p → ℝ) (X : ℂ) : Matrix (m ⊕ p) (m ⊕ p) ℂ:=
  Matrix.fromBlocks C Vᴴ (-V) (poleMatrix t X)

lemma spectralMatrix_shift (C : Matrix m m ℂ) (V : Matrix p m ℂ) (t : p → ℝ) (X : ℂ) :
    spectralMatrix C V t-X • 1=poleMatrix t X+V*C⁻¹*Vᴴ := by
  ext i j
  by_cases hij : i=j <;>
    simp [spectralMatrix,poleMatrix,Matrix.add_apply,Matrix.sub_apply,Matrix.diagonal_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,hij] <;> ring

lemma spectralMatrix_hermitian (C : Matrix m m ℂ) (hC : C.IsHermitian)
    (V : Matrix p m ℂ) (t : p → ℝ) : (spectralMatrix C V t).IsHermitian := by
  apply Matrix.IsHermitian.add
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [isSelfAdjoint_iff]
  · simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.isHermitian_conjTranspose_mul_mul Vᴴ hC.inv

/-- Polynomial block determinant: no pole denominator is inverted. -/
theorem blockMatrix_det_spectral (C : Matrix m m ℂ) (hC : IsUnit C.det)
    (V : Matrix p m ℂ) (t : p → ℝ) (X : ℂ) :
    (blockMatrix C V t X).det=C.det*(spectralMatrix C V t-X • 1).det := by
  letI : Invertible C:=Matrix.invertibleOfIsUnitDet C hC
  rw [blockMatrix,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,
    Matrix.neg_mul,Matrix.neg_mul,sub_neg_eq_add,←spectralMatrix_shift]

/-- At every nonpole, the same block determinant is the full product of
pole denominators times the actual resolvent determinant. -/
theorem blockMatrix_det_resolvent (C : Matrix m m ℂ) (V : Matrix p m ℂ)
    (t : p → ℝ) (X : ℂ) (hT : ∀i,(t i:ℂ)-X≠0) :
    (blockMatrix C V t X).det=(∏i : p,((t i:ℂ)-X))*(resolventMatrix C V t X).det := by
  have hD : IsUnit (poleMatrix t X).det:=by
    rw [poleMatrix,Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr (fun i _=>hT i))
  letI : Invertible (poleMatrix t X):=Matrix.invertibleOfIsUnitDet (poleMatrix t X) hD
  have hInv : (poleMatrix t X)⁻¹=Matrix.diagonal (fun i=>((t i:ℂ)-X)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    by_cases hij : i=j <;>
      simp [poleMatrix,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply,hij,hT]
  rw [blockMatrix,Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,hInv,
    Matrix.mul_neg,sub_neg_eq_add,poleMatrix,Matrix.det_diagonal]
  rfl

/-- The Hermitian characteristic determinant equals the fully cleared
resolvent determinant; this retains every pole multiplicity. -/
theorem resolvent_spectral_det (C : Matrix m m ℂ) (hC : IsUnit C.det)
    (V : Matrix p m ℂ) (t : p → ℝ) (X : ℂ) (hT : ∀i,(t i:ℂ)-X≠0) :
    (∏i : p,((t i:ℂ)-X))*(resolventMatrix C V t X).det=
      C.det*(spectralMatrix C V t-X • 1).det :=
  (blockMatrix_det_resolvent C V t X hT).symm.trans (blockMatrix_det_spectral C hC V t X)


lemma inverse_character_factor_product (L : ℕ) [NeZero L] (b : ℂ) :
    (∏χ : AddChar (ZMod L) ℂ,(1-b*(χ 1)⁻¹))=1-b^L := by
  have h:=Equiv.prod_comp (negCharEquiv L) (fun χ : AddChar (ZMod L) ℂ=>1-b*χ 1)
  simpa only [negCharEquiv_apply] using h.trans (character_factor_product L b)

/-- Complete massive fine-cycle determinant, including its exact factor two. -/
theorem massive_character_product_pole (L : ℕ) [NeZero L] (r z : ℂ) (hr : r≠0) (hz : z≠0) :
    (∏χ : AddChar (ZMod L) ℂ,(r+r⁻¹-2+cycleSymbol (z*χ 1)))=
      2*(cyclePole L r-cycleCos (z^L)) := by
  have he (χ : AddChar (ZMod L) ℂ) : r+r⁻¹-2+cycleSymbol (z*χ 1)=
      (1-(r*z)*χ 1)*(1-(r/z)*(χ 1)⁻¹)/r := by
    unfold cycleSymbol
    field_simp [hr,hz,(χ.val_isUnit 1).ne_zero]
    ring
  simp_rw [he]
  rw [prod_div_distrib,prod_mul_distrib,character_factor_product,inverse_character_factor_product]
  simp only [prod_const,card_univ,AddChar.card_eq,ZMod.card,mul_pow,div_pow,cyclePole,cycleCos]
  field_simp [hr,hz]
  ring

theorem real_massive_character_product_pole (L : ℕ) [NeZero L] (a : ℝ) (ha : 0<a)
    (z : ℂ) (hz : ‖z‖=1) :
    (∏χ : AddChar (ZMod L) ℂ,((a:ℂ)+cycleSymbol (z*χ 1)))=
      2*(cyclePole L (massRadius a)-cycleCos (z^L)) := by
  have he : (massRadius a:ℂ)+(massRadius a:ℂ)⁻¹-2=(a:ℂ):=by
    exact_mod_cast massRadius_parameter a ha
  simpa only [he] using massive_character_product_pole L (massRadius a) z
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (massRadius_pos a ha))) (unit_phase_ne_zero hz)


lemma hermitian_shift_det (H : Matrix p p ℂ) (hH : H.IsHermitian) (X : ℂ) :
    (H-X • 1).det=∏i : p,((hH.eigenvalues i:ℂ)-X) := by
  have h:=congrArg (fun f : Polynomial ℂ=>f.eval X) hH.charpoly_eq
  rw [Matrix.eval_charpoly] at h
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at h
  have hs : Matrix.scalar p X=X • (1:Matrix p p ℂ) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.scalar,Matrix.diagonal_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul,hij]
  rw [hs] at h
  have hn : H-X • (1:Matrix p p ℂ)=-(X • (1:Matrix p p ℂ)-H) := by abel
  rw [hn,Matrix.det_neg,h]
  calc
    _=(∏_i : p,(-1:ℂ))*(∏i : p,(X-(hH.eigenvalues i:ℂ))):=by
      simp only [prod_const,card_univ]
      congr 1
    _=∏i : p,(-1:ℂ)*(X-(hH.eigenvalues i:ℂ)):=(prod_mul_distrib).symm
    _=_:=by apply prod_congr rfl;intro i _;ring

/-- All roots of the cleared determinant are those of an explicit finite
Hermitian matrix. No positivity of the constant C is assumed. -/
theorem blockMatrix_det_eigenvalues (C : Matrix m m ℂ) (hunit : IsUnit C.det)
    (hC : C.IsHermitian) (V : Matrix p m ℂ) (t : p → ℝ) (X : ℂ) :
    (blockMatrix C V t X).det=C.det*
      ∏i : p,(((spectralMatrix_hermitian C hC V t).eigenvalues i:ℂ)-X) := by
  rw [blockMatrix_det_spectral C hunit,hermitian_shift_det _ (spectralMatrix_hermitian C hC V t)]


lemma spectralMatrix_perturbation_rank (C : Matrix m m ℂ) (V : Matrix p m ℂ) (t : p → ℝ) :
    (spectralMatrix C V t-Matrix.diagonal (fun i=>(t i:ℂ))).rank≤Fintype.card m := by
  have he : spectralMatrix C V t-Matrix.diagonal (fun i=>(t i:ℂ))=V*C⁻¹*Vᴴ := by
    unfold spectralMatrix
    abel
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width V))

lemma conjugation_quadratic (H : Matrix p p ℂ) (W : Matrix p m ℂ) (x : m → ℂ) :
    star (W *ᵥ x) ⬝ᵥ (H *ᵥ (W *ᵥ x))=star x ⬝ᵥ ((Wᴴ*H*W) *ᵥ x) := by
  rw [Mettapedia.ProbabilityTheory.GaussianQuadraticElimination.adjoint_dot]
  simp only [←Matrix.mulVec_mulVec]


lemma diagonal_quadratic (w : p → ℝ) (x : p → ℂ) :
    star x ⬝ᵥ (Matrix.diagonal (fun i=>(w i:ℂ)) *ᵥ x)=
      ∑i : p,(w i:ℂ)*(star (x i)*x i) := by
  simp only [dotProduct,Matrix.mulVec_diagonal,Pi.star_apply]
  apply sum_congr rfl
  intro i _
  ring

lemma complex_star_mul_self_pos {z : ℂ} (hz : z≠0) : 0<star z*z := by
  rw [Complex.star_def,Complex.conj_mul']
  exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hz))

lemma negative_diagonal_quadratic (w : p → ℝ) (hw : ∀i,w i<0) (x : p → ℂ) (hx : x≠0) :
    star x ⬝ᵥ (Matrix.diagonal (fun i=>(w i:ℂ)) *ᵥ x)<0 := by
  rw [diagonal_quadratic]
  have hxi : ∃i,x i≠0 := by
    by_contra hn
    apply hx
    funext i
    have h : ∀i,x i=0:=by simpa only [not_exists,not_not] using hn
    exact h i
  obtain ⟨i,hi⟩:=hxi
  apply sum_neg'
  · intro j _
    exact mul_nonpos_of_nonpos_of_nonneg ((show (w j:ℂ)<0 from by exact_mod_cast hw j)).le (star_mul_self_nonneg _)
  · exact ⟨i,mem_univ _,mul_neg_of_neg_of_pos ((show (w i:ℂ)<0 from by exact_mod_cast hw i)) (complex_star_mul_self_pos hi)⟩

def eigenColumns (H : Matrix p p ℂ) (hH : H.IsHermitian) (s : Finset p) : Matrix p {i // i∈s} ℂ:=
  (hH.eigenvectorUnitary:Matrix p p ℂ).submatrix id Subtype.val

lemma eigenColumns_gram (H : Matrix p p ℂ) (hH : H.IsHermitian) (s : Finset p) :
    (eigenColumns H hH s)ᴴ*eigenColumns H hH s=1 := by
  ext i j
  have h:=congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary) i.val) j.val
  simpa only [eigenColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,
    Matrix.star_eq_conjTranspose,Matrix.one_apply,Subtype.val_inj,id_eq] using h

lemma eigenColumns_action (H : Matrix p p ℂ) (hH : H.IsHermitian) (s : Finset p) :
    H*eigenColumns H hH s=eigenColumns H hH s*Matrix.diagonal (fun i=>(hH.eigenvalues i.val:ℂ)) := by
  ext i j
  rw [Matrix.mul_diagonal]
  change (H *ᵥ ⇑(hH.eigenvectorBasis j.val)) i=
    ⇑(hH.eigenvectorBasis j.val) i*(hH.eigenvalues j.val:ℂ)
  rw [hH.mulVec_eigenvectorBasis]
  exact (RCLike.real_smul_eq_coe_mul (K:=ℂ) _ _).trans (mul_comm _ _)

lemma eigenColumns_precision (H : Matrix p p ℂ) (hH : H.IsHermitian) (s : Finset p) :
    (eigenColumns H hH s)ᴴ*H*eigenColumns H hH s=Matrix.diagonal (fun i=>(hH.eigenvalues i.val:ℂ)) := by
  rw [Matrix.mul_assoc,eigenColumns_action,←Matrix.mul_assoc,eigenColumns_gram,Matrix.one_mul]

lemma spectralMatrix_quadratic_kernel (C : Matrix m m ℂ) (V : Matrix p m ℂ) (t : p → ℝ)
    (ht : ∀i,0≤t i) (w : p → ℂ) (hw : Vᴴ *ᵥ w=0) :
    0≤star w ⬝ᵥ (spectralMatrix C V t *ᵥ w) := by
  have he : spectralMatrix C V t *ᵥ w=Matrix.diagonal (fun i=>(t i:ℂ)) *ᵥ w := by
    simp only [spectralMatrix,Matrix.add_mulVec,←Matrix.mulVec_mulVec,hw,Matrix.mulVec_zero,add_zero]
  rw [he]
  exact (Matrix.PosSemidef.diagonal (fun i=>Complex.zero_le_real.mpr (ht i))).dotProduct_mulVec_nonneg w

/-- A nonnegative diagonal operator plus a perturbation through m coordinates
has at most card(m) negative eigenvalues, counted with multiplicity. -/
theorem spectralMatrix_negative_card_le (C : Matrix m m ℂ) (hC : C.IsHermitian)
    (V : Matrix p m ℂ) (t : p → ℝ) (ht : ∀i,0≤t i) :
    #{i : p | (spectralMatrix_hermitian C hC V t).eigenvalues i<0}≤Fintype.card m := by
  let H:=spectralMatrix C V t
  let hH : H.IsHermitian:=spectralMatrix_hermitian C hC V t
  let s : Finset p:=univ.filter (fun i=>hH.eigenvalues i<0)
  let W:=eigenColumns H hH s
  let F : ({i // i∈s} → ℂ) →ₗ[ℂ] (m → ℂ):=Matrix.toLin' (Vᴴ*W)
  have hker (x : {i // i∈s} → ℂ) (hFx : F x=0) : x=0 := by
    by_contra hx
    have hw : Vᴴ *ᵥ (W *ᵥ x)=0 := by
      change (Vᴴ*W) *ᵥ x=0 at hFx
      rwa [←Matrix.mulVec_mulVec] at hFx
    have hneg : star (W *ᵥ x) ⬝ᵥ (H *ᵥ (W *ᵥ x))<0 := by
      rw [conjugation_quadratic,eigenColumns_precision]
      exact negative_diagonal_quadratic (fun i : {i // i∈s}=>hH.eigenvalues i.val)
        (fun i=>(mem_filter.mp i.property).2) x hx
    have hnonneg:=spectralMatrix_quadratic_kernel C V t ht (W *ᵥ x) hw
    exact not_lt_of_ge hnonneg hneg
  have hinj : Function.Injective F := by
    intro x y hxy
    have hz : F (x-y)=0:=by rw [map_sub,hxy,sub_self]
    exact sub_eq_zero.mp (hker (x-y) hz)
  have hdim:=LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi,Fintype.card_coe] using hdim


lemma positive_diagonal_quadratic (w : p → ℝ) (hw : ∀i,0<w i) (x : p → ℂ) (hx : x≠0) :
    0<star x ⬝ᵥ (Matrix.diagonal (fun i=>(w i:ℂ)) *ᵥ x) := by
  rw [diagonal_quadratic]
  have hxi : ∃i,x i≠0 := by
    by_contra hn
    apply hx
    funext i
    have h : ∀i,x i=0:=by simpa only [not_exists,not_not] using hn
    exact h i
  obtain ⟨i,hi⟩:=hxi
  apply sum_pos'
  · intro j _
    exact mul_nonneg (Complex.zero_lt_real.mpr (hw j)).le (star_mul_self_nonneg _)
  · exact ⟨i,mem_univ _,mul_pos (Complex.zero_lt_real.mpr (hw i)) (complex_star_mul_self_pos hi)⟩

lemma eigenColumns_shift_precision (H : Matrix p p ℂ) (hH : H.IsHermitian) (s : Finset p) (R : ℝ) :
    (eigenColumns H hH s)ᴴ*(H-(R:ℂ) • 1)*eigenColumns H hH s=
      Matrix.diagonal (fun i=>((hH.eigenvalues i.val-R:ℝ):ℂ)) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    eigenColumns_precision,eigenColumns_gram]
  ext i j
  by_cases hij : i=j <;> simp [Matrix.sub_apply,Matrix.diagonal_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,hij]

lemma spectralMatrix_shift_quadratic_kernel (C : Matrix m m ℂ) (V : Matrix p m ℂ) (t : p → ℝ)
    (R : ℝ) (w : p → ℂ) (hw : Vᴴ *ᵥ w=0) (hzero : ∀i,R<t i → w i=0) :
    star w ⬝ᵥ ((spectralMatrix C V t-(R:ℂ) • 1) *ᵥ w)≤0 := by
  have he : (spectralMatrix C V t-(R:ℂ) • 1) *ᵥ w=
      Matrix.diagonal (fun i=>((t i-R:ℝ):ℂ)) *ᵥ w := by
    rw [spectralMatrix_shift,Matrix.add_mulVec,←Matrix.mulVec_mulVec,hw,
      Matrix.mulVec_zero,add_zero]
    congr 1
    ext i j
    simp [poleMatrix]
  rw [he,diagonal_quadratic]
  apply sum_nonpos
  intro i _
  by_cases hi : R<t i
  · simp only [hzero i hi,star_zero,mul_zero]
    exact le_rfl
  · exact mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast sub_nonpos.mpr (le_of_not_gt hi)) (star_mul_self_nonneg _)

/-- Rank-counting interlacing in a threshold form. Every diagonal coordinate
below R survives except for at most card(m) dimensions. Multiplicities count. -/
theorem spectralMatrix_low_card_le (C : Matrix m m ℂ) (hC : C.IsHermitian)
    (V : Matrix p m ℂ) (t : p → ℝ) (R : ℝ) :
    #{i : p | t i≤R}≤Fintype.card m+
      #{i : p | (spectralMatrix_hermitian C hC V t).eigenvalues i≤R} := by
  let H:=spectralMatrix C V t
  let hH : H.IsHermitian:=spectralMatrix_hermitian C hC V t
  let s : Finset p:=univ.filter (fun i=>R<hH.eigenvalues i)
  let r : Finset p:=univ.filter (fun i=>R<t i)
  let W:=eigenColumns H hH s
  let F : ({i // i∈s} → ℂ) →ₗ[ℂ] (m → ℂ) × ({i // i∈r} → ℂ):=
    (Matrix.toLin' (Vᴴ*W)).prod (Matrix.toLin' (W.submatrix Subtype.val id))
  have hker (x : {i // i∈s} → ℂ) (hFx : F x=0) : x=0 := by
    by_contra hx
    have hw : Vᴴ *ᵥ (W *ᵥ x)=0 := by
      have hf:=congrArg Prod.fst hFx
      change (Vᴴ*W) *ᵥ x=0 at hf
      rwa [←Matrix.mulVec_mulVec] at hf
    have hzero (i : p) (hi : R<t i) : (W *ᵥ x) i=0 := by
      have hf:=congrArg (fun v=>v.2 ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩) hFx
      exact hf
    have hpos : 0<star (W *ᵥ x) ⬝ᵥ ((H-(R:ℂ) • 1) *ᵥ (W *ᵥ x)) := by
      rw [conjugation_quadratic,eigenColumns_shift_precision]
      exact positive_diagonal_quadratic (fun i : {i // i∈s}=>hH.eigenvalues i.val-R)
        (fun i=>sub_pos.mpr (mem_filter.mp i.property).2) x hx
    have hnonpos:=spectralMatrix_shift_quadratic_kernel C V t R (W *ᵥ x) hw hzero
    exact not_lt_of_ge hnonpos hpos
  have hinj : Function.Injective F := by
    intro x y hxy
    have hz : F (x-y)=0:=by rw [map_sub,hxy,sub_self]
    exact sub_eq_zero.mp (hker (x-y) hz)
  have hdim:=LinearMap.finrank_le_finrank_of_injective hinj
  have hc : s.card≤Fintype.card m+r.card := by
    simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] using hdim
  have ht:=Finset.card_filter_add_card_filter_not (s:=univ) (fun i : p=>t i≤R)
  have hHc:=Finset.card_filter_add_card_filter_not (s:=univ) (fun i : p=>hH.eigenvalues i≤R)
  simp only [not_le,card_univ] at ht hHc
  change #{i : p | t i≤R}≤Fintype.card m+#{i : p | hH.eigenvalues i≤R}
  change #{i : p | R<hH.eigenvalues i}≤Fintype.card m+#{i : p | R<t i} at hc
  omega


lemma massRadius_inv_le (a : ℝ) (ha : 0<a) :
    (massRadius a)⁻¹≤(1+Real.sqrt a)^2 := by
  have hr:=massRadius_pos a ha
  have hr1:=massRadius_lt_one a ha
  have hs:=Real.sqrt_nonneg a
  have hs2:=Real.sq_sqrt ha.le
  have hq:=massRadius_quadratic a ha
  have hp:=massRadius_parameter a ha
  have har : a*massRadius a≤a:=by nlinarith
  have hd : 1-massRadius a≤Real.sqrt a:=by nlinarith
  nlinarith

lemma real_cyclePole_le_exp (L : ℕ) (a : ℝ) (ha : 0<a) :
    ((massRadius a)^L+((massRadius a)^L)⁻¹)/2≤Real.exp (2*(L:ℝ)*Real.sqrt a) := by
  have hr:=massRadius_pos a ha
  have hr1:=massRadius_lt_one a ha
  have hs:=Real.sqrt_nonneg a
  have hi : massRadius a≤(massRadius a)⁻¹:=by
    exact (le_trans hr1.le ((one_le_inv₀ hr).mpr hr1.le))
  have he : (massRadius a)⁻¹≤Real.exp (2*Real.sqrt a) := by
    calc
      _≤(1+Real.sqrt a)^2:=massRadius_inv_le a ha
      _≤(Real.exp (Real.sqrt a))^2:=by
        gcongr
        simpa only [add_comm] using Real.add_one_le_exp (Real.sqrt a)
      _=Real.exp (2*Real.sqrt a):=by rw [←Real.exp_nat_mul];norm_num
  have hp : (massRadius a)^L≤((massRadius a)⁻¹)^L := by gcongr
  calc
    _≤((massRadius a)⁻¹)^L:=by rw [←inv_pow];linarith
    _≤(Real.exp (2*Real.sqrt a))^L:=by gcongr
    _=Real.exp (2*(L:ℝ)*Real.sqrt a):=by rw [←Real.exp_nat_mul];congr 1;ring

lemma cyclePole_bounded_mass (L : ℕ) [NeZero L] (a : ℝ) (ha : 0<a)
    (hmass : (L:ℝ)^2*a≤11*Real.pi^2) :
    ((massRadius a)^L+((massRadius a)^L)⁻¹)/2<Real.exp 32 := by
  apply lt_of_le_of_lt (real_cyclePole_le_exp L a ha)
  apply Real.exp_lt_exp.mpr
  have hsq : ((L:ℝ)*Real.sqrt a)^2≤11*Real.pi^2 := by
    rw [mul_pow,Real.sq_sqrt ha.le]
    exact hmass
  have hpos : 0≤(L:ℝ)*Real.sqrt a:=by positivity
  have hπ:=Real.pi_pos
  have hπ4:=Real.pi_le_four
  have hnear : (L:ℝ)*Real.sqrt a<4*Real.pi:=by nlinarith
  nlinarith


/-- Enough low pole coordinates, the rank count and the excluded interval
supply one positive partner below R for each negative eigenvalue. -/
theorem spectralMatrix_signed_card_le (C : Matrix m m ℂ) (hC : C.IsHermitian)
    (V : Matrix p m ℂ) (t : p → ℝ) (R : ℝ) (hR : 1≤R) (ht : ∀i,0≤t i)
    (hlow : 3*Fintype.card m≤#{i : p | t i≤R})
    (hgap : ∀i,(spectralMatrix_hermitian C hC V t).eigenvalues i < -R ∨
      1≤(spectralMatrix_hermitian C hC V t).eigenvalues i) :
    #{i : p | (spectralMatrix_hermitian C hC V t).eigenvalues i<0}≤
      #{i : p | 1≤(spectralMatrix_hermitian C hC V t).eigenvalues i ∧
        (spectralMatrix_hermitian C hC V t).eigenvalues i≤R} := by
  let hH:=spectralMatrix_hermitian C hC V t
  have hn:=spectralMatrix_negative_card_le C hC V t ht
  have hl:=spectralMatrix_low_card_le C hC V t R
  have hsubset : univ.filter (fun i : p=>hH.eigenvalues i≤R)⊆
      univ.filter (fun i : p=>hH.eigenvalues i<0) ∪
        univ.filter (fun i : p=>1≤hH.eigenvalues i ∧ hH.eigenvalues i≤R) := by
    intro i hi
    have hir:=(mem_filter.mp hi).2
    rcases hgap i with hneg | hpos
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by linarith⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hpos,hir⟩)
  have hc:=(card_le_card hsubset).trans (card_union_le _ _)
  change #{i : p | hH.eigenvalues i<0}≤Fintype.card m at hn
  change #{i : p | t i≤R}≤Fintype.card m+#{i : p | hH.eigenvalues i≤R} at hl
  change #{i : p | hH.eigenvalues i<0}≤#{i : p | 1≤hH.eigenvalues i ∧ hH.eigenvalues i≤R}
  omega


/-- The full temporal cycle at a single real spectral root. -/
def cyclicRootProduct (N : ℕ) [NeZero N] (t : ℝ) (z : ℂ) : ℂ:=
  ∏χ : AddChar (ZMod N) ℂ,((t:ℂ)-cycleCos (z*χ 1))

lemma cyclicRootProduct_radius (N : ℕ) [NeZero N] (r : ℝ) (hr : r≠0) (z : ℂ) (hz : z≠0) :
    cyclicRootProduct N ((r+r⁻¹)/2) z=
      (1-2*(r:ℂ)^N*cycleCos (z^N)+(r:ℂ)^(2*N))/(2*(r:ℂ))^N := by
  have hrc : (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr
  have he (χ : AddChar (ZMod N) ℂ) :
      (((r+r⁻¹)/2:ℝ):ℂ)-cycleCos (z*χ 1)=
        (1-((r:ℂ)*z)*χ 1)*(1-((r:ℂ)/z)*(χ 1)⁻¹)/(2*(r:ℂ)) := by
    unfold cycleCos
    push_cast
    field_simp [hrc,hz,(χ.val_isUnit 1).ne_zero]
    ring
  unfold cyclicRootProduct
  simp_rw [he]
  rw [prod_div_distrib,prod_mul_distrib,character_factor_product,inverse_character_factor_product]
  simp only [prod_const,card_univ,AddChar.card_eq,ZMod.card,mul_pow,div_pow]
  have hp : (r:ℂ)^(2*N)=((r:ℂ)^N)^2:=by rw [Nat.mul_comm 2 N,pow_mul]
  rw [hp]
  unfold cycleCos
  field_simp [hrc,hz]
  ring

lemma cyclicRootProduct_radius_norm (N : ℕ) [NeZero N] (r : ℝ) (hr : r≠0) (z : ℂ) (hz : ‖z‖=1) :
    ‖cyclicRootProduct N ((r+r⁻¹)/2) z‖=
      (1-2*r^N*(z^N).re+(r^N)^2)/(2*|r|)^N := by
  have hznorm : ‖z^N‖=1:=by rw [norm_pow,hz,one_pow]
  have hc : |(z^N).re|≤1:=by simpa only [hznorm] using Complex.abs_re_le_norm (z^N)
  have hc2 : (z^N).re^2≤1:=by nlinarith [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have hnum : 0≤1-2*r^N*(z^N).re+(r^N)^2:=by nlinarith [sq_nonneg (r^N-(z^N).re)]
  rw [cyclicRootProduct_radius N r hr z (unit_phase_ne_zero hz),unit_cycleCos_eq_re _ hznorm]
  have hp : (r:ℂ)^(2*N)=((r:ℂ)^N)^2:=by rw [Nat.mul_comm 2 N,pow_mul]
  have hnumc : 1-2*(r:ℂ)^N*((z^N).re:ℂ)+(r:ℂ)^(2*N)=
      ((1-2*r^N*(z^N).re+(r^N)^2:ℝ):ℂ) := by push_cast;rw [hp]
  rw [hnumc,norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hnum,Complex.norm_real,Real.norm_eq_abs]
  norm_num

/-- A nonnegative inside-radius power contributes a nonnegative temporal
log-determinant difference, before any pairing. -/
lemma cyclicRootProduct_norm_mono_of_power_nonneg (N : ℕ) [NeZero N] (r : ℝ) (hr : r≠0)
    (hp : 0≤r^N) (z : ℂ) (hz : ‖z‖=1) :
    ‖cyclicRootProduct N ((r+r⁻¹)/2) 1‖≤‖cyclicRootProduct N ((r+r⁻¹)/2) z‖ := by
  rw [cyclicRootProduct_radius_norm N r hr 1 (by norm_num),cyclicRootProduct_radius_norm N r hr z hz]
  have hd : 0<(2*|r|)^N:=pow_pos (mul_pos (by norm_num) (abs_pos.mpr hr)) N
  apply (div_le_div_iff_of_pos_right hd).mpr
  have hc : (z^N).re≤1 := by
    have h:=Complex.re_le_norm (z^N)
    simpa only [norm_pow,hz,one_pow] using h
  simp only [one_pow,Complex.one_re]
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hc)]

lemma cyclicRootProduct_norm_pair (N : ℕ) [NeZero N] (r s : ℝ) (hr : 0<r)
    (hs : 0<s) (hsr : s≤r) (hr1 : r<1) (z : ℂ) (hz : ‖z‖=1) :
    ‖cyclicRootProduct N ((r+r⁻¹)/2) 1‖*‖cyclicRootProduct N (((-s)+(-s)⁻¹)/2) 1‖≤
      ‖cyclicRootProduct N ((r+r⁻¹)/2) z‖*‖cyclicRootProduct N (((-s)+(-s)⁻¹)/2) z‖ := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hp : 0≤(-s)^N:=by rw [hEven.neg_pow];positivity
    exact mul_le_mul
      (cyclicRootProduct_norm_mono_of_power_nonneg N r (ne_of_gt hr) (pow_pos hr N).le z hz)
      (cyclicRootProduct_norm_mono_of_power_nonneg N (-s) (neg_ne_zero.mpr (ne_of_gt hs)) hp z hz)
      (norm_nonneg _) (norm_nonneg _)
  · rw [cyclicRootProduct_radius_norm N r (ne_of_gt hr) 1 (by norm_num),
      cyclicRootProduct_radius_norm N (-s) (neg_ne_zero.mpr (ne_of_gt hs)) 1 (by norm_num),
      cyclicRootProduct_radius_norm N r (ne_of_gt hr) z hz,
      cyclicRootProduct_radius_norm N (-s) (neg_ne_zero.mpr (ne_of_gt hs)) z hz]
    rw [div_mul_div_comm,div_mul_div_comm]
    have hdr : 0<(2*|r|)^N:=pow_pos (mul_pos (by norm_num) (abs_pos.mpr (ne_of_gt hr))) N
    have hds : 0<(2*|-s|)^N:=pow_pos (mul_pos (by norm_num) (abs_pos.mpr (neg_ne_zero.mpr (ne_of_gt hs)))) N
    apply (div_le_div_iff_of_pos_right (mul_pos hdr hds)).mpr
    simp only [one_pow,Complex.one_re,hOdd.neg_pow,neg_sq]
    have hc : -1≤(z^N).re ∧ (z^N).re≤1 := by
      apply abs_le.mp
      simpa only [norm_pow,hz,one_pow] using Complex.abs_re_le_norm (z^N)
    have hpair:=paired_twist_factor (r^N) (s^N) ((z^N).re) (pow_pos hr N).le
      (by gcongr) (pow_lt_one₀ hr.le hr1 (NeZero.ne N)) (pow_pos hs N).le hc.1 hc.2
    nlinarith only [hpair]


lemma massRadius_antitone (a b : ℝ) (ha : 0<a) (hab : a≤b) : massRadius b≤massRadius a := by
  have hb : 0<b:=ha.trans_le hab
  have hra:=massRadius_pos a ha
  have hrb:=massRadius_pos b hb
  have hra1:=massRadius_lt_one a ha
  have hrb1:=massRadius_lt_one b hb
  have hi : (a-b)*massRadius a*massRadius b=
      (massRadius a-massRadius b)*(massRadius a*massRadius b-1) := by
    have hc : a-b=massRadius a+(massRadius a)⁻¹-massRadius b-(massRadius b)⁻¹:=by
      linarith [massRadius_parameter a ha,massRadius_parameter b hb]
    rw [hc]
    field_simp [ne_of_gt hra,ne_of_gt hrb]
    ring
  by_contra hn
  have hlt : massRadius a<massRadius b:=lt_of_not_ge hn
  have hprod : massRadius a*massRadius b<1 := by
    calc
      _≤massRadius a*1:=mul_le_mul_of_nonneg_left hrb1.le hra.le
      _<1:=by simpa only [mul_one] using hra1
  have hnonpos : (a-b)*massRadius a*massRadius b≤0:=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hra.le) hrb.le
  rw [hi] at hnonpos
  exact not_lt_of_ge hnonpos (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hprod))

lemma cyclicRootProduct_positive_mono (N : ℕ) [NeZero N] (t : ℝ) (ht : 1<t)
    (z : ℂ) (hz : ‖z‖=1) : ‖cyclicRootProduct N t 1‖≤‖cyclicRootProduct N t z‖ := by
  have ha : 0<2*t-2:=by linarith
  let r:=massRadius (2*t-2)
  have hr : 0<r:=massRadius_pos _ ha
  have he : (r+r⁻¹)/2=t := by have h:=massRadius_parameter (2*t-2) ha;dsimp [r];linarith
  simpa only [he] using
    cyclicRootProduct_norm_mono_of_power_nonneg N r (ne_of_gt hr) (pow_pos hr N).le z hz

lemma cyclicRootProduct_eigenvalue_pair (N : ℕ) [NeZero N] (R a b : ℝ) (hR : 1≤R)
    (ha : a < -R) (hb : 1<b) (hbR : b≤R) (z : ℂ) (hz : ‖z‖=1) :
    ‖cyclicRootProduct N a 1‖*‖cyclicRootProduct N b 1‖≤
      ‖cyclicRootProduct N a z‖*‖cyclicRootProduct N b z‖ := by
  have hap : 0< -2*a-2:=by linarith
  have hbp : 0<2*b-2:=by linarith
  let r:=massRadius (2*b-2)
  let s:=massRadius (-2*a-2)
  have hr : 0<r:=massRadius_pos _ hbp
  have hs : 0<s:=massRadius_pos _ hap
  have hr1 : r<1:=massRadius_lt_one _ hbp
  have hsr : s≤r:=massRadius_antitone _ _ hbp (by linarith)
  have hrepb : (r+r⁻¹)/2=b:=by have h:=massRadius_parameter (2*b-2) hbp;dsimp [r];linarith
  have hrepa : ((-s)+(-s)⁻¹)/2=a := by
    rw [inv_neg]
    have h:=massRadius_parameter (-2*a-2) hap
    dsimp [s]
    linarith
  have h:=cyclicRootProduct_norm_pair N r s hr hs hsr hr1 z hz
  rw [hrepb,hrepa] at h
  simpa only [mul_comm] using h

lemma cyclicRootProduct_one (N : ℕ) [NeZero N] : cyclicRootProduct N 1 1=0 := by
  apply prod_eq_zero (mem_univ (1 : AddChar (ZMod N) ℂ))
  simp [cycleCos]

/-- Pair all negative real roots with closer positive ones. The complete
cyclic determinant product is minimized by the periodic phase, including
zero reference determinants and repeated roots. -/
theorem cyclicRootProduct_signed_product_mono (N : ℕ) [NeZero N] (R : ℝ) (hR : 1≤R)
    (roots : p → ℝ) (hgap : ∀i,roots i < -R ∨ 1≤roots i)
    (hcount : #{i : p | roots i<0}≤#{i : p | 1≤roots i ∧ roots i≤R}) (z : ℂ) (hz : ‖z‖=1) :
    ‖∏i : p,cyclicRootProduct N (roots i) 1‖≤‖∏i : p,cyclicRootProduct N (roots i) z‖ := by
  by_cases hzero : (∏i : p,cyclicRootProduct N (roots i) 1)=0
  · rw [hzero,norm_zero]
    exact norm_nonneg _
  have hne (i : p) : roots i≠1 := by
    intro hi
    have hn:=prod_ne_zero_iff.mp hzero i (mem_univ i)
    apply hn
    rw [hi,cyclicRootProduct_one]
  let neg : Finset p:=univ.filter (fun i=>roots i<0)
  let good : Finset p:=univ.filter (fun i=>1≤roots i ∧ roots i≤R)
  have hc : Fintype.card {i // i∈neg}≤good.card:=by simpa only [Fintype.card_coe] using hcount
  obtain ⟨f,hf⟩:=Function.Embedding.exists_of_card_le_finset hc
  let image : Finset p:=univ.image f
  let rest : Finset p:=univ \ (neg ∪ image)
  have hgood (i : {i // i∈neg}) : 1<roots (f i) ∧ roots (f i)≤R := by
    have hg : f i∈good:=hf ⟨i,rfl⟩
    have hh:=(mem_filter.mp hg).2
    exact ⟨lt_of_le_of_ne hh.1 (Ne.symm (hne _)),hh.2⟩
  have hd : Disjoint neg image := by
    apply disjoint_left.mpr
    intro i hin hii
    obtain ⟨j,_,hji⟩:=mem_image.mp hii
    have hneg : roots i<0:=(mem_filter.mp hin).2
    have hg:=hgood j
    rw [hji] at hg
    linarith
  have hfactor (w : p → ℝ) : (∏i : p,w i)=
      (∏i∈rest,w i)*(∏i : {i // i∈neg},w i.val*w (f i)) := by
    have himage : (∏i∈image,w i)=∏i : {i // i∈neg},w (f i):=
      prod_image (fun _ _ _ _ h=>f.injective h)
    calc
      _=(∏i∈rest,w i)*((∏i∈neg,w i)*(∏i∈image,w i)) := by
        rw [←prod_union hd,prod_sdiff (subset_univ _)]
      _=_:=by rw [himage,←Finset.prod_coe_sort (s:=neg) (f:=w),←prod_mul_distrib]
  have hpair (i : {i // i∈neg}) :
      ‖cyclicRootProduct N (roots i.val) 1‖*‖cyclicRootProduct N (roots (f i)) 1‖≤
        ‖cyclicRootProduct N (roots i.val) z‖*‖cyclicRootProduct N (roots (f i)) z‖ := by
    have hneg : roots i.val<0:=(mem_filter.mp i.property).2
    have hg:=hgood i
    have hlo : roots i.val < -R:=(hgap i.val).resolve_right (by linarith)
    exact cyclicRootProduct_eigenvalue_pair N R _ _ hR hlo hg.1 hg.2 z hz
  have hrest (i : p) (hi : i∈rest) :
      ‖cyclicRootProduct N (roots i) 1‖≤‖cyclicRootProduct N (roots i) z‖ := by
    have hn : i∉neg:=fun h=> (mem_sdiff.mp hi).2 (mem_union_left _ h)
    have hg : 1≤roots i:=(hgap i).resolve_left (fun h=>hn (mem_filter.mpr ⟨mem_univ _,by linarith⟩))
    exact cyclicRootProduct_positive_mono N _ (lt_of_le_of_ne hg (Ne.symm (hne _))) z hz
  rw [norm_prod,norm_prod,hfactor,hfactor]
  apply mul_le_mul
  · exact prod_le_prod₀ (fun _ _=>norm_nonneg _) hrest
  · exact prod_le_prod₀ (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i _=>hpair i)
  · exact prod_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact prod_nonneg (fun _ _=>norm_nonneg _)


lemma hermitian_add_scalar_det (C : Matrix p p ℂ) (hC : C.IsHermitian) (ε : ℝ) :
    (C+(ε:ℂ) • 1).det=∏i : p,((hC.eigenvalues i:ℂ)+(ε:ℂ)) := by
  have h:=hermitian_shift_det C hC (-(ε:ℂ))
  simpa only [neg_smul,sub_neg_eq_add] using h

/-- Arbitrarily small positive scalar regularizations are nonsingular.
This uses the actual finite Hermitian spectral polynomial, not an assumed
nonvanishing determinant or an unrecorded exceptional set. -/
theorem eventually_isUnit_positive_regularization (C : Matrix p p ℂ) (hC : C.IsHermitian) :
    ∀ᶠε : ℝ in 𝓝[>] 0,IsUnit (C+(ε:ℂ) • 1).det := by
  have heach (i : p) : ∀ᶠε : ℝ in 𝓝[>] 0,hC.eigenvalues i+ε≠0 := by
    by_cases hi : hC.eigenvalues i=0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa only [hi,zero_add] using ne_of_gt hε
    · have hcont : ContinuousAt (fun ε : ℝ=>hC.eigenvalues i+ε) 0:=by fun_prop
      have he:=hcont.eventually_ne (by simpa only [add_zero] using hi)
      exact he.filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_all.mpr heach] with ε hε
  rw [isUnit_iff_ne_zero,hermitian_add_scalar_det C hC ε]
  apply prod_ne_zero_iff.mpr
  intro i _
  exact_mod_cast hε i


/-- Complete temporal product of cleared finite block determinants. -/
def cyclicBlockProduct (N : ℕ) [NeZero N] (C : Matrix m m ℂ)
    (V : Matrix p m ℂ) (t : p → ℝ) (z : ℂ) : ℂ:=
  ∏χ : AddChar (ZMod N) ℂ,(blockMatrix C V t (cycleCos (z*χ 1))).det

lemma cyclicBlockProduct_eigenvalues (N : ℕ) [NeZero N] (C : Matrix m m ℂ)
    (hunit : IsUnit C.det) (hC : C.IsHermitian) (V : Matrix p m ℂ) (t : p → ℝ) (z : ℂ) :
    cyclicBlockProduct N C V t z=C.det^N*
      ∏i : p,cyclicRootProduct N ((spectralMatrix_hermitian C hC V t).eigenvalues i) z := by
  unfold cyclicBlockProduct
  simp_rw [blockMatrix_det_eigenvalues C hunit hC V t]
  rw [prod_mul_distrib,prod_const]
  simp only [card_univ,AddChar.card_eq,ZMod.card]
  rw [Finset.prod_comm]
  rfl

/-- Signed-root pairing gives the exact finite cyclic determinant
comparison. An indefinite constant matrix and repeated roots are allowed. -/
theorem cyclicBlockProduct_norm_mono (N : ℕ) [NeZero N] (C : Matrix m m ℂ)
    (hunit : IsUnit C.det) (hC : C.IsHermitian) (V : Matrix p m ℂ) (t : p → ℝ)
    (R : ℝ) (hR : 1≤R)
    (hgap : ∀i,(spectralMatrix_hermitian C hC V t).eigenvalues i < -R ∨
      1≤(spectralMatrix_hermitian C hC V t).eigenvalues i)
    (hcount : #{i : p | (spectralMatrix_hermitian C hC V t).eigenvalues i<0}≤
      #{i : p | 1≤(spectralMatrix_hermitian C hC V t).eigenvalues i ∧
        (spectralMatrix_hermitian C hC V t).eigenvalues i≤R}) (z : ℂ) (hz : ‖z‖=1) :
    ‖cyclicBlockProduct N C V t 1‖≤‖cyclicBlockProduct N C V t z‖ := by
  rw [cyclicBlockProduct_eigenvalues N C hunit hC V t 1,
    cyclicBlockProduct_eigenvalues N C hunit hC V t z,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (cyclicRootProduct_signed_product_mono N R hR _ hgap hcount z hz)
    (norm_nonneg _)

lemma continuous_cyclicBlockProduct_regularization (N : ℕ) [NeZero N] (C : Matrix m m ℂ)
    (V : Matrix p m ℂ) (t : p → ℝ) (z : ℂ) :
    Continuous (fun ε : ℝ=>cyclicBlockProduct N (C+(ε:ℂ) • 1) V t z) := by
  apply continuous_finsetProd
  intro χ _
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      change Continuous (fun ε : ℝ=>C i j+(ε:ℂ)*(1:Matrix m m ℂ) i j)
      fun_prop
    | inr j=>exact continuous_const
  | inr i=>
    cases j with
    | inl j=>exact continuous_const
    | inr j=>exact continuous_const

end Mettapedia.ProbabilityTheory.GaussianStieltjesDeterminant
