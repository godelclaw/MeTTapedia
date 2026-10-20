import Mettapedia.ProbabilityTheory.GaussianMatrixIntegral
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Exact Schur elimination of complex Gaussian integrals

The Schur complement of a positive-definite Hermitian block matrix is
positive definite. The determinant and the actual product-Lebesgue Gaussian
integral factor exactly into the eliminated conditional factor and the
remaining Schur factor. Empty coordinate spaces are included. No Jacobian
or conditional-density identity is supplied as a hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexOrder Matrix
namespace Mettapedia.ProbabilityTheory.GaussianSchurComplement
open GaussianMatrixIntegral

def stack {ι κ ρ : Type*} (A : Matrix κ ι ℂ) (B : Matrix ρ ι ℂ) : Matrix (κ ⊕ ρ) ι ℂ:=
  Sum.elim A B

def join {ι κ ρ : Type*} (A : Matrix ρ ι ℂ) (B : Matrix ρ κ ℂ) : Matrix ρ (ι ⊕ κ) ℂ:=
  fun r=>Sum.elim (A r) (B r)

lemma stack_mulVec {ι κ ρ : Type*} [Fintype ι] (A : Matrix κ ι ℂ) (B : Matrix ρ ι ℂ)
    (z : ι → ℂ) : stack A B *ᵥ z=Sum.elim (A *ᵥ z) (B *ᵥ z) := by
  funext r
  cases r <;> rfl

lemma join_mulVec {ι κ ρ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ρ ι ℂ) (B : Matrix ρ κ ℂ) (z : ι ⊕ κ → ℂ) :
    join A B *ᵥ z=A *ᵥ (z ∘ Sum.inl)+B *ᵥ (z ∘ Sum.inr) := by
  funext r
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,join,
    Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Function.comp_def]

lemma join_conjTranspose {ι κ ρ : Type*} (A : Matrix ρ ι ℂ) (B : Matrix ρ κ ℂ) :
    (join A B).conjTranspose=stack A.conjTranspose B.conjTranspose := by
  ext i j
  cases i <;> rfl

lemma stack_mul {ι κ ν ρ : Type*} [Fintype ν]
    (A : Matrix ι ν ℂ) (B : Matrix κ ν ℂ) (C : Matrix ν ρ ℂ) :
    stack A B*C=stack (A*C) (B*C) := by
  ext i j
  cases i <;> rfl

lemma stack_mul_join {ι κ ν ρ σ : Type*} [Fintype ν]
    (A : Matrix ι ν ℂ) (B : Matrix κ ν ℂ) (C : Matrix ν ρ ℂ) (D : Matrix ν σ ℂ) :
    stack A B*join C D=Matrix.fromBlocks (A*C) (A*D) (B*C) (B*D) := by
  ext i j
  cases i <;> cases j <;> rfl

lemma stack_gram {ι ν κ ρ : Type*} [Fintype κ] [Fintype ρ]
    (A : Matrix κ ι ℂ) (B : Matrix ρ ι ℂ) (C : Matrix κ ν ℂ) (D : Matrix ρ ν ℂ) :
    (stack A B).conjTranspose*stack C D=A.conjTranspose*C+B.conjTranspose*D := by
  ext i j
  change (∑r : κ ⊕ ρ,star (stack A B r i)*stack C D r j)=
    (∑r : κ,star (A r i)*C r j)+(∑r : ρ,star (B r i)*D r j)
  rw [Fintype.sum_sum_type]
  rfl

lemma smul_gram {ι ν κ : Type*} [Fintype κ] (s : ℂ)
    (A : Matrix κ ι ℂ) (B : Matrix κ ν ℂ) :
    (s • A).conjTranspose*(s • B)=(star s*s) • (A.conjTranspose*B) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

lemma fromBlocks_mul_stack {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (E : Matrix ι ν ℂ) (F : Matrix κ ν ℂ) :
    Matrix.fromBlocks A B C D*stack E F=stack (A*E+B*F) (C*E+D*F) := by
  ext i j
  cases i <;> simp only [Matrix.mul_apply,stack,Matrix.fromBlocks,Matrix.of_apply,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Matrix.add_apply]

lemma schur_posDef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ)
    (hM : (Matrix.fromBlocks A B B.conjTranspose H).PosDef) (hH : H.PosDef) :
    (A-B*H⁻¹*B.conjTranspose).PosDef := by
  let T : Matrix (ι ⊕ κ) ι ℂ:=stack 1 (-H⁻¹*B.conjTranspose)
  have hTi : Function.Injective T.mulVec := by
    intro a b hab
    have h:=congrArg (fun z : (ι ⊕ κ) → ℂ=>fun i=>z (.inl i)) hab
    simpa only [T,stack_mulVec,Sum.elim_inl,Matrix.one_mulVec] using h
  have hMT : Matrix.fromBlocks A B B.conjTranspose H*T=stack (A-B*H⁻¹*B.conjTranspose) 0 := by
    rw [fromBlocks_mul_stack]
    simp only [Matrix.mul_one,Matrix.mul_neg,Matrix.neg_mul,←Matrix.mul_assoc,
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),Matrix.one_mul,add_neg_cancel,←sub_eq_add_neg]
  have he : T.conjTranspose*Matrix.fromBlocks A B B.conjTranspose H*T=
      A-B*H⁻¹*B.conjTranspose := by
    rw [Matrix.mul_assoc,hMT,stack_gram]
    simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_zero,add_zero]
  rw [←he]
  exact hM.conjTranspose_mul_mul_same hTi

lemma det_fromBlocks_inv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ) (hH : H.PosDef) :
    (Matrix.fromBlocks A B B.conjTranspose H).det=H.det*(A-B*H⁻¹*B.conjTranspose).det := by
  let _ := hH.isUnit.invertible
  simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₂₂ A B B.conjTranspose H

lemma det_re_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ) (hH : H.PosDef) :
    (Matrix.fromBlocks A B B.conjTranspose H).det.re=H.det.re*(A-B*H⁻¹*B.conjTranspose).det.re := by
  rw [det_fromBlocks_inv A B H hH,Complex.mul_re,(Complex.pos_iff.mp hH.det_pos).2.symm,zero_mul,sub_zero]

lemma standard_integral_sum {ι κ : Type*} [Fintype ι] [Fintype κ] :
    (∫z : (ι ⊕ κ → ℂ),standardDensity z)=
      (∫a : (ι → ℂ),standardDensity a)*(∫b : (κ → ℂ),standardDensity b) := by
  simp_rw [standardDensity_prod]
  rw [integral_fintype_prod_volume_eq_prod
    (fun _ : ι ⊕ κ=>fun z : ℂ=>Real.exp (-(1/2:ℝ)*‖z‖^2)),
    integral_fintype_prod_volume_eq_prod (fun _ : ι=>fun z : ℂ=>Real.exp (-(1/2:ℝ)*‖z‖^2)),
    integral_fintype_prod_volume_eq_prod (fun _ : κ=>fun z : ℂ=>Real.exp (-(1/2:ℝ)*‖z‖^2)),
    Fintype.prod_sum_type]

/-- The genuine Gaussian integral factors with its complete conditional normalization. -/
theorem partition_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (H : Matrix κ κ ℂ)
    (hM : (Matrix.fromBlocks A B B.conjTranspose H).PosDef) (hH : H.PosDef) :
    partition (Matrix.fromBlocks A B B.conjTranspose H)=
      partition H*partition (A-B*H⁻¹*B.conjTranspose) := by
  have hs:=schur_posDef A B H hM hH
  rw [partition_eq_standard_div_det _ hM,det_re_fromBlocks A B H hH,standard_integral_sum,
    partition_eq_standard_div_det _ hH,partition_eq_standard_div_det _ hs]
  ring

end Mettapedia.ProbabilityTheory.GaussianSchurComplement
