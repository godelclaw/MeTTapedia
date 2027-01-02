/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianGaugeElimination
import Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
import Mettapedia.ProbabilityTheory.MaskedPrecision
import Mettapedia.Analysis.AffineQuadraticElimination
import Mettapedia.QuantumTheory.YangMills.WilsonMatchedCollar

/-!
# Masked covariance and held forces for a joint reference

The older variables stay free and the current free projection is padded by
identity on its complement. Solving the joint system gives the padded
Schur covariance on current directions. The same inverse acting on the
held force gives the shifted current mean after eliminating the older
force as well.
-/

set_option autoImplicit false
noncomputable section
open Matrix

namespace Mettapedia.QuantumTheory.YangMills.WilsonMaskedReferenceCovariance

open Mettapedia.ProbabilityTheory.GaussianGaugeElimination (inverse_fromBlocks11)
open Mettapedia.ProbabilityTheory.MaskedPrecision (pad)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Pad the inactive current variables by identity and keep all older variables. -/
def paddedJoint (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  fromBlocks A (B * P) (P * C) (P * K * P + (1 - P))

/-- The current Schur form with the same identity padding. -/
def paddedSchur (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  P * (K - C * A⁻¹ * B) * P + (1 - P)

/-- The diagonal projection for a set of free current coordinates. -/
def freeProjection (D : Finset κ) : Matrix κ κ ℂ :=
  diagonal fun i => if i ∈ D then 1 else 0

theorem paddedJoint_eq_pad (D : Finset κ) (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (K : Matrix κ κ ℂ) :
    paddedJoint A B C K (freeProjection D) =
      pad (Finset.univ.disjSum D) (fromBlocks A B C K) := by
  ext (i | i) (j | j)
  · simp [pad, paddedJoint]
  · by_cases hj : j ∈ D <;> simp [pad, paddedJoint, freeProjection, mul_diagonal, hj]
  · by_cases hi : i ∈ D <;> simp [pad, paddedJoint, freeProjection, diagonal_mul, hi]
  · by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> by_cases hij : i = j <;>
      simp_all [pad, paddedJoint, freeProjection, diagonal_mul, mul_diagonal, Matrix.one_apply]

/-- The two principal masks act independently. Inactive coordinates on
either side contribute identity, and a cross entry reads both mask bits. -/
theorem paddedJoint_eq_pad_disjSum (O : Finset ι) (D : Finset κ) (A : Matrix ι ι ℂ)
    (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (K : Matrix κ κ ℂ) :
    paddedJoint (pad O A) (freeProjection O * B) (C * freeProjection O) K (freeProjection D) =
      pad (O.disjSum D) (fromBlocks A B C K) := by
  ext (i | i) (j | j)
  · simp [pad, paddedJoint, Matrix.one_apply]
  · by_cases hi : i ∈ O <;> by_cases hj : j ∈ D <;>
      simp [pad, paddedJoint, freeProjection, diagonal_mul, mul_diagonal, hi, hj]
  · by_cases hi : i ∈ D <;> by_cases hj : j ∈ O <;>
      simp [pad, paddedJoint, freeProjection, diagonal_mul, mul_diagonal, hi, hj]
  · by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> by_cases hij : i = j <;>
      simp_all [pad, paddedJoint, freeProjection, diagonal_mul, mul_diagonal, Matrix.one_apply]

private theorem paddedSchur_eq (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) :
    P * K * P + (1 - P) - (P * C) * A⁻¹ * (B * P) = paddedSchur A B C K P := by
  unfold paddedSchur
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- The Gaussian determinant separates the older block and padded current block. -/
theorem det_paddedJoint (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) (hA : IsUnit A) :
    (paddedJoint A B C K P).det = A.det * (paddedSchur A B C K P).det := by
  let _ := hA.invertible
  rw [paddedJoint, det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, paddedSchur_eq]

/-- A separately masked older block contributes its exact determinant. -/
theorem det_pad_disjSum (O : Finset ι) (D : Finset κ) (A : Matrix ι ι ℂ)
    (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (K : Matrix κ κ ℂ) (hA : IsUnit (pad O A)) :
    (pad (O.disjSum D) (fromBlocks A B C K)).det = (pad O A).det *
      (paddedSchur (pad O A) (freeProjection O * B) (C * freeProjection O) K
        (freeProjection D)).det := by
  rw [← paddedJoint_eq_pad_disjSum, det_paddedJoint _ _ _ _ _ hA]

/-- Solving with the joint covariance includes the older part of the source. -/
theorem current_joint_solve (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) (hA : IsUnit A) (hS : IsUnit (paddedSchur A B C K P))
    (f : ι → ℂ) (g : κ → ℂ) :
    ((paddedJoint A B C K P)⁻¹ *ᵥ Sum.elim f g) ∘ Sum.inr =
      (paddedSchur A B C K P)⁻¹ *ᵥ (g - (P * C * A⁻¹) *ᵥ f) := by
  have he := paddedSchur_eq A B C K P
  rw [paddedJoint, inverse_fromBlocks11 A (B * P) (P * C) _ hA (by rwa [he]), he]
  rw [Matrix.fromBlocks_mulVec]
  have hf : Sum.elim f g ∘ Sum.inl = f := rfl
  have hg : Sum.elim f g ∘ Sum.inr = g := rfl
  funext i
  simp only [hf, hg, Function.comp_apply, Sum.elim_inr, Matrix.neg_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  abel

/-- A current-only source produces exactly the padded Schur covariance. -/
theorem current_covariance (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) (hA : IsUnit A) (hS : IsUnit (paddedSchur A B C K P))
    (g : κ → ℂ) :
    ((paddedJoint A B C K P)⁻¹ *ᵥ Sum.elim 0 g) ∘ Sum.inr =
      (paddedSchur A B C K P)⁻¹ *ᵥ g := by
  simpa using current_joint_solve A B C K P hA hS 0 g

/-- The current block of the inverse with both masks imposed is the
inverse of the actual padded Schur precision. -/
theorem current_covariance_pad_disjSum (O : Finset ι) (D : Finset κ) (A : Matrix ι ι ℂ)
    (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (K : Matrix κ κ ℂ) (hA : IsUnit (pad O A))
    (hS : IsUnit (paddedSchur (pad O A) (freeProjection O * B) (C * freeProjection O) K
      (freeProjection D))) (g : κ → ℂ) :
    ((pad (O.disjSum D) (fromBlocks A B C K))⁻¹ *ᵥ Sum.elim 0 g) ∘ Sum.inr =
      (paddedSchur (pad O A) (freeProjection O * B) (C * freeProjection O) K
        (freeProjection D))⁻¹ *ᵥ g := by
  rw [← paddedJoint_eq_pad_disjSum, current_covariance _ _ _ _ _ hA hS]

open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination (quadratic adjoint_dot)
open scoped Matrix

/-- Subtracting the older Gaussian force pairing leaves the current
pairing with the force shifted by the older response. -/
theorem paddedJoint_inverse_force_quadratic (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (K P : Matrix κ κ ℂ)
    (hA : IsUnit A) (hS : IsUnit (paddedSchur A B C K P))
    (hAherm : A.IsHermitian) (hcross : P * C = (B * P)ᴴ)
    (f : ι → ℂ) (g : κ → ℂ) :
    quadratic (paddedJoint A B C K P)⁻¹ (Sum.elim f g) =
      quadratic A⁻¹ f +
        quadratic (paddedSchur A B C K P)⁻¹ (g - (P * C * A⁻¹) *ᵥ f) := by
  let J := paddedJoint A B C K P
  let r := g - (P * C * A⁻¹) *ᵥ f
  let v := Sum.elim f g
  let z := J⁻¹ *ᵥ v
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hdet : IsUnit J.det := by
    change IsUnit (paddedJoint A B C K P).det
    rw [det_paddedJoint _ _ _ _ _ hA]
    exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  have hz : J *ᵥ z = v := by
    change J *ᵥ (J⁻¹ *ᵥ v) = v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hy : y = (paddedSchur A B C K P)⁻¹ *ᵥ r :=
    current_joint_solve A B C K P hA hS f g
  have hrow : A *ᵥ x + (B * P) *ᵥ y = f := by
    change paddedJoint A B C K P *ᵥ z = v at hz
    rw [paddedJoint, Matrix.fromBlocks_mulVec] at hz
    exact congrArg (fun u : ι ⊕ κ → ℂ => u ∘ Sum.inl) hz
  have hx : x = A⁻¹ *ᵥ f - A⁻¹ *ᵥ ((B * P) *ᵥ y) := by
    have h := congrArg (fun u => A⁻¹ *ᵥ u) hrow
    rw [Matrix.mulVec_add, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec] at h
    exact eq_sub_of_add_eq h
  have htransfer : star ((P * C * A⁻¹) *ᵥ f) ⬝ᵥ y =
      star f ⬝ᵥ (A⁻¹ *ᵥ ((B * P) *ᵥ y)) := by
    rw [← mulVec_mulVec, adjoint_dot, hcross, Matrix.conjTranspose_conjTranspose,
      adjoint_dot, hAherm.inv.eq]
  change (star v ⬝ᵥ z).re = (star f ⬝ᵥ (A⁻¹ *ᵥ f)).re +
    (star r ⬝ᵥ ((paddedSchur A B C K P)⁻¹ *ᵥ r)).re
  have hsplit : star v ⬝ᵥ z = star f ⬝ᵥ x + star g ⬝ᵥ y := by
    simp [dotProduct, Fintype.sum_sum_type, v, x, y]
  rw [hsplit, hx, ← hy]
  simp only [r, star_sub, sub_dotProduct, dotProduct_sub, htransfer,
    Complex.add_re, Complex.sub_re]
  ring

open Mettapedia.ProbabilityTheory.GaussianMatrixIntegral
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments

open scoped ComplexOrder in
/-- The real joint Gaussian divided by its older trial and the matching
current reference retains the Schur log determinant and both affine
minimum shifts. All precisions have the original padded dimensions. -/
theorem log_matched_affine_gaussian_ratio (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (K P R : Matrix κ κ ℂ)
    (hA : A.PosDef) (hJ : (paddedJoint A B C K P).PosDef)
    (hS : (paddedSchur A B C K P).PosDef) (hR : R.PosDef)
    (hAre : ∀ i j, (A i j).im = 0)
    (hJre : ∀ i j, (paddedJoint A B C K P i j).im = 0)
    (hRre : ∀ i j, (R i j).im = 0) (hcross : P * C = (B * P)ᴴ)
    (f : ι → ℂ) (g v : κ → ℂ) (s : ℝ) :
    let J := paddedJoint A B C K P
    let S := paddedSchur A B C K P
    Real.log (realPartition J / (realPartition A * realPartition R)) +
        s * (quadratic J⁻¹ (Sum.elim f g) - quadratic A⁻¹ f - quadratic R⁻¹ v) =
      -Real.log (S.det.re / R.det.re) / 2 +
        s * (quadratic S⁻¹ (g - (P * C * A⁻¹) *ᵥ f) - quadratic R⁻¹ v) := by
  dsimp only
  let J := paddedJoint A B C K P
  let S := paddedSchur A B C K P
  have hdetA := (Complex.pos_iff.mp hA.det_pos).1
  have hdetS := (Complex.pos_iff.mp hS.det_pos).1
  have hdetR := (Complex.pos_iff.mp hR.det_pos).1
  have hdet : J.det.re = A.det.re * S.det.re := by
    change (paddedJoint A B C K P).det.re = _
    rw [det_paddedJoint _ _ _ _ _ hA.isUnit, Complex.mul_re,
      (Complex.pos_iff.mp hA.det_pos).2.symm, zero_mul, sub_zero]
  have hpart : partition J / (partition A * partition R) = R.det.re / S.det.re := by
    rw [partition_eq_standard_div_det J hJ, partition_eq_standard_div_det A hA,
      partition_eq_standard_div_det R hR,
      Mettapedia.ProbabilityTheory.GaussianSchurComplement.standard_integral_sum, hdet]
    field_simp [(standard_integral_pos (ι := ι)).ne', (standard_integral_pos (ι := κ)).ne',
      hdetA.ne', hdetS.ne', hdetR.ne']
  have hsq : (realPartition J / (realPartition A * realPartition R)) ^ 2 =
      R.det.re / S.det.re := by
    rw [← hpart, partition_real_split J hJre, partition_real_split A hAre,
      partition_real_split R hRre]
    ring
  have hlog := congrArg Real.log hsq
  rw [Real.log_pow, Real.log_div hdetR.ne' hdetS.ne'] at hlog
  have hprec : Real.log (realPartition J / (realPartition A * realPartition R)) =
      -Real.log (S.det.re / R.det.re) / 2 := by
    rw [Real.log_div hdetS.ne' hdetR.ne']
    linarith only [hlog]
  change Real.log (realPartition J / (realPartition A * realPartition R)) +
      s * (quadratic J⁻¹ (Sum.elim f g) - quadratic A⁻¹ f - quadratic R⁻¹ v) = _
  rw [hprec, show quadratic J⁻¹ (Sum.elim f g) =
    quadratic A⁻¹ f + quadratic S⁻¹ (g - (P * C * A⁻¹) *ᵥ f) from
      paddedJoint_inverse_force_quadratic _ _ _ _ _ hA.isUnit hS.isUnit hA.isHermitian hcross f g]
  ring

/-- The Schur precision inherits the joint lower bound by evaluating
the form on the stationary older lift of a current direction. -/
theorem paddedSchur_quadratic_lower (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) (hA : IsUnit A) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ v : ι ⊕ κ → ℂ, g * (∑ i, ‖v i‖ ^ 2) ≤ quadratic (paddedJoint A B C K P) v)
    (y : κ → ℂ) :
    g * (∑ i, ‖y i‖ ^ 2) ≤ quadratic (paddedSchur A B C K P) y := by
  let w := A⁻¹ *ᵥ ((B * P) *ᵥ y)
  let v := Sum.elim (-w) y
  have hw : A *ᵥ w = (B * P) *ᵥ y := by
    change A *ᵥ (A⁻¹ *ᵥ ((B * P) *ᵥ y)) = _
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.one_mulVec]
  have hv : paddedJoint A B C K P *ᵥ v =
      Sum.elim (0 : ι → ℂ) (paddedSchur A B C K P *ᵥ y) := by
    rw [paddedJoint, fromBlocks_mulVec, ← paddedSchur_eq]
    change Sum.elim (A *ᵥ (-w) + (B * P) *ᵥ y)
      ((P * C) *ᵥ (-w) + (P * K * P + (1 - P)) *ᵥ y) = _
    rw [Matrix.mulVec_neg, hw, neg_add_cancel]
    congr 1
    simp only [w, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mul_assoc]
    abel
  have hq : quadratic (paddedJoint A B C K P) v = quadratic (paddedSchur A B C K P) y := by
    unfold quadratic
    rw [hv]
    simp [dotProduct, Fintype.sum_sum_type, v]
  have hmass : (∑ i, ‖y i‖ ^ 2) ≤ ∑ i, ‖v i‖ ^ 2 := by
    simp only [Fintype.sum_sum_type, v, Sum.elim_inr, Sum.elim_inl, Pi.neg_apply, norm_neg]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hmass hg).trans ((h v).trans_eq hq)

/-- Applying the joint inverse to the force of held current values gives
the same shifted current vector as applying the Schur inverse. The factor
from the common Gaussian scaling can be included in the held vector. -/
theorem current_solve_held (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) (hA : IsUnit A) (hS : IsUnit (paddedSchur A B C K P))
    (z : κ → ℂ) :
    ((paddedJoint A B C K P)⁻¹ *ᵥ
      Sum.elim ((B * (1 - P)) *ᵥ z) ((P * K * (1 - P)) *ᵥ z)) ∘ Sum.inr =
      (paddedSchur A B C K P)⁻¹ *ᵥ ((P * (K - C * A⁻¹ * B) * (1 - P)) *ᵥ z) := by
  rw [current_joint_solve A B C K P hA hS]
  have hforce :
      P * K * (1 - P) - (P * C * A⁻¹) * (B * (1 - P)) =
        P * (K - C * A⁻¹ * B) * (1 - P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, hforce]

open Finset

omit [Fintype ι] [Fintype κ] in
/-- Removing disjoint releases with disjoint enlarged reads changes the
older mask by the union of the changes for the individual releases. -/
theorem biUnion_sdiff_eq_of_disjoint_neighborhoods {ν : Type*}
    (D : Finset κ) (I : Finset ν) (cut : ν → Finset κ) (near : κ → Finset ι)
    (hdis : (I : Set ν).PairwiseDisjoint (fun i => (cut i).biUnion near)) :
    (D \ I.biUnion cut).biUnion near =
      D.biUnion near \ I.biUnion (fun i => D.biUnion near \ (D \ cut i).biUnion near) := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨j, hj, hjr⟩ := mem_biUnion.mp hr
    obtain ⟨hjD, hjI⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j, hjD, hjr⟩, ?_⟩
    intro h
    obtain ⟨i, hi, hdiff⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp hdiff).2 (mem_biUnion.mpr
      ⟨j, mem_sdiff.mpr ⟨hjD, fun hjc => hjI (mem_biUnion.mpr ⟨i, hi, hjc⟩)⟩, hjr⟩)
  · intro hr
    obtain ⟨hO, hdiff⟩ := mem_sdiff.mp hr
    obtain ⟨j, hjD, hjr⟩ := mem_biUnion.mp hO
    by_cases hj : j ∈ I.biUnion cut
    · obtain ⟨i, hi, hjc⟩ := mem_biUnion.mp hj
      have hkeep : r ∈ (D \ cut i).biUnion near := by
        by_contra h
        exact hdiff (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hO, h⟩⟩)
      obtain ⟨k, hk, hkr⟩ := mem_biUnion.mp hkeep
      obtain ⟨hkD, hki⟩ := mem_sdiff.mp hk
      refine mem_biUnion.mpr ⟨k, mem_sdiff.mpr ⟨hkD, ?_⟩, hkr⟩
      intro h
      obtain ⟨i', hi', hkc⟩ := mem_biUnion.mp h
      have hne : i ≠ i' := fun he => hki (he ▸ hkc)
      exact Finset.disjoint_left.mp (hdis hi hi' hne)
        (mem_biUnion.mpr ⟨j, hjc, hjr⟩) (mem_biUnion.mpr ⟨k, hkc, hkr⟩)
    · exact mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨hjD, hj⟩, hjr⟩

section HeldOlderRoots

open StrongCouplingCrossing (Link Plaquette)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRooted (Tangent)
open SU2WilsonAveragedRootedHistory (NoiseIndex)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonCoordinates (Vector vectorL)
open WilsonDyadicGeometry (doubleIndex)
open WilsonBlockGauge (referenceLift)
open WilsonFlatKineticComparison (countingMass)
open WilsonFlatKineticElimination
open Mettapedia.Analysis.HilbertQuadraticElimination
open scoped Classical

/-- Extend a variation of the free older roots by zero on the held roots. -/
def freeHistoryL {n j : ℕ} (D : Finset (NoiseIndex n j)) :
    (D → Vector) →ₗ[ℝ] HistoryTangent n j where
  toFun a i := if hi : i ∈ D then a ⟨i, hi⟩ else 0
  map_add' a b := by
    funext i
    by_cases hi : i ∈ D <;> simp [hi]
  map_smul' t a := by
    funext i
    by_cases hi : i ∈ D <;> simp [hi]

/-- The exact half-Hessian cost after eliminating the older roots in an
affine fiber. The held profile is the offset of that fiber. -/
def pinnedIncomingQuadratic {n : ℕ} (j : ℕ) (B : Field n)
    (D : Finset (NoiseIndex n j)) (z : HistoryTangent n j) (A : Link 4 n → Vector) : ℝ :=
  let L := noiseRows n j 4 B
  eliminated (L.comp (freeHistoryL D)) (retainedRows n j 4 B A + L z) / 2

/-- The completed prior is supplemented by the exact quadratic cost of
holding the older roots away from their full minimizing profile. -/
theorem pinnedIncomingQuadratic_eq {n : ℕ} (j : ℕ) (B : Field n)
    (D : Finset (NoiseIndex n j)) (z m : HistoryTangent n j) (A : Link 4 n → Vector)
    (hm : noiseRows n j 4 B m =
      -(noiseRows n j 4 B).range.starProjection (retainedRows n j 4 B A)) :
    pinnedIncomingQuadratic j B D z A = generatedQuadratic n j 4 B A +
      eliminated ((noiseRows n j 4 B).comp (freeHistoryL D))
        (noiseRows n j 4 B (z - m)) / 2 := by
  rw [pinnedIncomingQuadratic, eliminated_affine_eq _ _ _ z m hm, generatedQuadratic]
  ring

/-- The same trial shift works for every free mask if the held affine
profile is shifted with it. The entire winding jet is carried by
the matched incoming quadratic. -/
theorem exists_pinnedIncoming_trial_shift {n : ℕ} (j : ℕ) (B : Field n)
    (A A₀ : Link 4 n → Vector) :
    ∃ Δ : HistoryTangent n j, ∀ (D : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
      (w : D → Vector),
      WilsonMatchedCollar.matchedQuadratic j B A A₀ (z + Δ + freeHistoryL D w) =
        ‖rowL n j 4 B (A, z + freeHistoryL D w)‖ ^ 2 / 2 := by
  obtain ⟨Δ, hΔ⟩ := WilsonMatchedCollar.exists_matchedGaussianTranslation j B A A₀
  refine ⟨Δ, fun D z w => ?_⟩
  rw [show z + Δ + freeHistoryL D w = z + freeHistoryL D w + Δ by abel]
  exact hΔ _

/-- The held-profile correction contributes its exact squared residual
to the second response. -/
theorem pinnedIncoming_symmetric_second_eq {n : ℕ} (j : ℕ) (B : Field n)
    (D : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
    (A : Link 4 n → Vector) (t : ℝ) (m : HistoryTangent n j)
    (hm : noiseRows n j 4 B m =
      -(noiseRows n j 4 B).range.starProjection (retainedRows n j 4 B A)) :
    pinnedIncomingQuadratic j B D z (t • A) +
      pinnedIncomingQuadratic j B D z ((-t) • A) - 2 * pinnedIncomingQuadratic j B D z 0 =
      2 * t ^ 2 * generatedQuadratic n j 4 B A +
        t ^ 2 * eliminated ((noiseRows n j 4 B).comp (freeHistoryL D)) (noiseRows n j 4 B m) := by
  let L := noiseRows n j 4 B
  let L' := L.comp (freeHistoryL D)
  let R := retainedRows n j 4 B
  change L m = -L.range.starProjection (R A) at hm
  have h (s : ℝ) : pinnedIncomingQuadratic j B D z (s • A) =
      s ^ 2 * generatedQuadratic n j 4 B A + eliminated L' (L z - s • L m) / 2 := by
    have hs : L (s • m) = -L.range.starProjection (R (s • A)) := by
      simp only [map_smul, hm, smul_neg]
    rw [pinnedIncomingQuadratic_eq j B D z (s • m) (s • A) hs]
    unfold generatedQuadratic
    change eliminated L (R (s • A)) / 2 + eliminated L' (L (z - s • m)) / 2 = _
    rw [map_smul R, eliminated_smul, map_sub L, map_smul L]
    ring
  have hzero := h 0
  simp at hzero
  rw [h t, h (-t), hzero]
  simp only [neg_smul, sub_neg_eq_add, neg_sq]
  have hsecond := eliminated_symmetric_second L' (L z) (L m) t
  change _ = 2 * t ^ 2 * generatedQuadratic n j 4 B A + t ^ 2 * eliminated L' (L m)
  linarith only [hsecond]

/-- Holding older roots preserves the full incoming quadratic lower
bound for the current response. -/
theorem pinnedIncoming_symmetric_second {n : ℕ} (j : ℕ) (B : Field n)
    (D : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
    (A : Link 4 n → Vector) (t : ℝ) :
    2 * t ^ 2 * generatedQuadratic n j 4 B A ≤
      pinnedIncomingQuadratic j B D z (t • A) +
        pinnedIncomingQuadratic j B D z ((-t) • A) -
        2 * pinnedIncomingQuadratic j B D z 0 := by
  obtain ⟨m, hm⟩ := exists_shift (noiseRows n j 4 B) (retainedRows n j 4 B A)
  rw [pinnedIncoming_symmetric_second_eq j B D z A t m hm]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (eliminated_nonneg _ _))

/-- In the actual rooted Wilson tangent, holding any older roots
preserves the flat current reserve with the selected curvature source
and the next soft-block quadratic present. -/
theorem pinnedIncoming_source_reserve (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (D : Finset (NoiseIndex (doubleIndex n) j)) (z : HistoryTangent (doubleIndex n) j)
    (P : Finset (Plaquette 4 (doubleIndex n))) (a : Tangent n) (r : ℝ)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1 / 64) :
    let B := referenceLift V
    let A : Link 4 (doubleIndex n) → Vector := fun e => vectorL (rootJet n a e)
    2 * SU2WilsonAveragedStiffness.uniformConditionalRate 4 * (r ^ 2 * SU2HaarLaplace.coordinateMass a) ≤
      pinnedIncomingQuadratic j B D z (r • A) +
        pinnedIncomingQuadratic j B D z ((-r) • A) - 2 * pinnedIncomingQuadratic j B D z 0 +
        r ^ 2 * (4 * countingMass (rootBlockL n V a) - s * selectedEnergy B P (rootJet n a)) := by
  dsimp only
  have h := generated_conditional_coercivity_tilted (α := 4) (δ := 4)
    (by norm_num) (by norm_num) hs₀ hs n j V hV P a
  have hscale := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have hmask := pinnedIncoming_symmetric_second j (referenceLift V) D z
    (fun e => vectorL (rootJet n a e)) r
  nlinarith only [hscale, hmask]

end HeldOlderRoots

end Mettapedia.QuantumTheory.YangMills.WilsonMaskedReferenceCovariance
