import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinant of a Gaussian with both gauge and held variables

A section can mix the physical and gauge parameters. Keep the two
gauge volume factors and compute the held covariance before taking
a determinant. In particular the free block of the precision need
not be inverted. The identity uses the bilinear transpose so also
applies to analytic continuations from real coordinates.
-/

set_option autoImplicit false
noncomputable section
open Matrix

namespace Mettapedia.Analysis.GaugeVolume

variable {𝕜 : Type*} [Field 𝕜] {F T P G H I : Type*}
  [Fintype F] [Fintype T] [Fintype P] [Fintype G] [Fintype H] [Fintype I]
  [DecidableEq F] [DecidableEq T] [DecidableEq P] [DecidableEq G] [DecidableEq H]
  [DecidableEq I]

/-- A complementary minor identity with a specified right inverse. -/
theorem complement (K V : Matrix (F ⊕ T) (F ⊕ T) 𝕜) (h : K * V = 1) :
    K.toBlocks₁₁.det = K.det * V.toBlocks₂₂.det := by
  let R := fromBlocks (1 : Matrix F F 𝕜) V.toBlocks₁₂ 0 V.toBlocks₂₂
  have he : K * R = fromBlocks K.toBlocks₁₁ 0 K.toBlocks₂₁ 1 := by
    have hh := h
    rw [← fromBlocks_toBlocks K, ← fromBlocks_toBlocks V, fromBlocks_multiply,
      ← fromBlocks_one] at hh
    have h₁ := congrArg toBlocks₁₂ hh
    have h₂ := congrArg toBlocks₂₂ hh
    simp only [toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₂] at h₁ h₂
    unfold R
    conv => lhs; lhs; rw [← fromBlocks_toBlocks K]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one,Matrix.mul_zero,add_zero,h₁,h₂]
  have hv := congrArg det he
  rw [det_mul,det_fromBlocks_zero₁₂,det_one,mul_one] at hv
  rw [← hv,show R.det = V.toBlocks₂₂.det by unfold R; rw [det_fromBlocks_zero₂₁,
    det_one,one_mul]]

/-- Squared volume of the columns, also for rectangular gauge maps. -/
def volume (M : Matrix F P 𝕜) : 𝕜 := (Mᵀ * M).det

theorem square (M : Matrix F F 𝕜) : volume M = M.det ^ 2 := by
  rw [volume,det_mul,det_transpose,sq]

omit [DecidableEq F] in
lemma relabel (e : P ≃ F) (M : Matrix F P 𝕜) :
    volume M = (M.submatrix e id).det ^ 2 := by
  rw [← square, volume, volume, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]

lemma horizontal (e : P ≃ F) (K : Matrix F F 𝕜) (R : Matrix F P 𝕜) :
    (Rᵀ * K * R).det = K.det * volume R := by
  have hs : Rᵀ * K * R = (R.submatrix e id)ᵀ * K.submatrix e e * R.submatrix e id := by
    rw [transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]
  rw [hs,det_mul,det_mul,det_transpose,det_submatrix_equiv_self,relabel e R]
  ring

omit [DecidableEq F] in
lemma triangular (e : P ≃ F) (A : Matrix F P 𝕜) (B : Matrix G P 𝕜) (C : Matrix G G 𝕜) :
    volume (fromBlocks A 0 B C) = volume A * volume C := by
  have hs : (fromBlocks A 0 B C).submatrix (Equiv.sumCongr e (Equiv.refl G)) id =
      fromBlocks (A.submatrix e id) 0 B C := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [relabel (Equiv.sumCongr e (Equiv.refl G)),hs,det_fromBlocks_zero₁₂,
    relabel e A,square,mul_pow]

/-- The covariance on the section includes all the input variables.
Only the precision in independent coordinates needs an inverse. -/
theorem push (e : P ≃ F) (R : Matrix F P 𝕜) (K : Matrix F F 𝕜) (L : Matrix P P 𝕜)
    (h : Rᵀ * K * R = L) (hl : L.det ≠ 0) :
    K * (R * L⁻¹ * Rᵀ) = 1 := by
  rw [← Matrix.mul_assoc, (mul_eq_one_comm_of_equiv e.symm)]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hl)]

omit [DecidableEq F] in
lemma composite (e : P ≃ I) (U : Matrix F I 𝕜) (J : Matrix I P 𝕜) :
    volume (U * J) = volume U * volume J := by
  rw [volume, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ, horizontal e]
  rfl

omit [DecidableEq F] in
/-- The last columns of the original parametrization are infinitesimal
gauges with Gram matrix given by the incoming gauge derivative.
A volume-preserving change to the chosen section makes their action
triangular, first at retained sites and then on the discarded trees. -/
theorem gauges (e : P ≃ F) (e' : (P ⊕ G ⊕ H) ≃ I)
    (J : Matrix I (P ⊕ G ⊕ H) 𝕜) (U : Matrix (F ⊕ G ⊕ H) I 𝕜)
    (d : Matrix I (G ⊕ H) 𝕜) (D : Matrix G G 𝕜)
    (R : Matrix F P 𝕜) (Q : Matrix (G ⊕ H) P 𝕜) (C : Matrix H G 𝕜) (B : Matrix H H 𝕜)
    (hj : Jᵀ * J = fromBlocks 1 0 0 (dᵀ * d))
    (hu : volume U = 1)
    (hr : U * J = fromBlocks R 0 Q (fromBlocks D 0 C B))
    (hb : volume B = 1) :
    volume d = volume R * volume D := by
  have he : volume (U * J) = volume d := by
    rw [composite e', hu, one_mul, volume, hj, det_fromBlocks_zero₁₂, det_one, one_mul, volume]
  rw [hr,triangular e,triangular (Equiv.refl G),hb,mul_one] at he
  exact he.symm

omit [DecidableEq I] in
theorem section_det (e : P ≃ (F ⊕ T)) (R : Matrix (F ⊕ T) P 𝕜)
    (K : Matrix (F ⊕ T) (F ⊕ T) 𝕜) (L : Matrix P P 𝕜)
    (d : Matrix I (G ⊕ H) 𝕜) (D : Matrix G G 𝕜)
    (hv : volume d = volume R * volume D)
    (h : Rᵀ * K * R = L) (hl : L.det ≠ 0) :
    K.toBlocks₁₁.det * volume d =
      L.det * volume D * (R * L⁻¹ * Rᵀ).toBlocks₂₂.det := by
  have he : L.det = K.det * volume R := by rw [← h,horizontal e]
  rw [complement K _ (push e R K L h hl), hv, he]
  ring

variable {A N : Type*} [Fintype A] [Fintype N] [DecidableEq A] [DecidableEq N]

/-- Incoming precision and independent noise precisions in two distinct sets of columns. -/
def joint (S : Matrix A A 𝕜) (W : Matrix N N 𝕜) := fromBlocks S 0 0 W

def output (R : Matrix (F ⊕ T) (A ⊕ N) 𝕜) (S : Matrix A A 𝕜) (W : Matrix N N 𝕜) :=
  R.toBlocks₂₁ * S⁻¹ * R.toBlocks₂₁ᵀ + R.toBlocks₂₂ * W⁻¹ * R.toBlocks₂₂ᵀ

omit [Fintype F] [Fintype T] [DecidableEq F] [DecidableEq T] in
lemma innovations (R : Matrix (F ⊕ T) (A ⊕ N) 𝕜) (S : Matrix A A 𝕜) (W : Matrix N N 𝕜)
    (hs : S.det ≠ 0) (hw : W.det ≠ 0) :
    (R * (joint S W)⁻¹ * Rᵀ).toBlocks₂₂ = output R S W := by
  have he : (joint S W)⁻¹ = joint S⁻¹ W⁻¹ := by
    apply inv_eq_right_inv
    simp only [joint,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
      mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hs),
      mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hw),fromBlocks_one]
  rw [he]
  conv => lhs; rw [← fromBlocks_toBlocks R]
  simp only [joint,fromBlocks_multiply,fromBlocks_transpose,Matrix.mul_zero,
    add_zero,zero_add,toBlocks_fromBlocks₂₂,output]

omit [DecidableEq I] in
/-- Dividing out the noise precision determinant leaves a ratio of two gauge
volumes and the determinant of the propagated transverse covariance. -/
theorem normalized (e : (A ⊕ N) ≃ (F ⊕ T)) (R : Matrix (F ⊕ T) (A ⊕ N) 𝕜)
    (K : Matrix (F ⊕ T) (F ⊕ T) 𝕜) (S : Matrix A A 𝕜) (W : Matrix N N 𝕜)
    (d : Matrix I (G ⊕ H) 𝕜) (D : Matrix G G 𝕜)
    (hv : volume d = volume R * volume D)
    (h : Rᵀ * K * R = joint S W) (hs : S.det ≠ 0) (hw : W.det ≠ 0)
    (hd : volume d ≠ 0) :
    K.toBlocks₁₁.det / W.det =
      S.det / volume d * volume D * (output R S W).det := by
  have hj : (joint S W).det = S.det * W.det := det_fromBlocks_zero₁₂ _ _ _
  have hf := section_det e R K _ d D hv h (hj.symm ▸ mul_ne_zero hs hw)
  rw [hj,innovations R S W hs hw] at hf
  field_simp
  rwa [mul_comm W.det]

end Mettapedia.Analysis.GaugeVolume
