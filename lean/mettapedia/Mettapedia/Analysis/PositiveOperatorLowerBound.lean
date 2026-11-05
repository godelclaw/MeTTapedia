/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# From an operator norm lower bound to quadratic coercivity

For a positive operator on a finite-dimensional real Hilbert space,
`norm x <= C * norm (T x)` implies `norm x^2 <= C * inner x (T x)`.
The finite-dimensional spectral theorem supplies the same constant.
Symmetry of a function's pairing also constructs its real linear map.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical InnerProductSpace

namespace Mettapedia.Analysis.PositiveOperatorLowerBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def linearOfPairing (T : E → E) (hT : ∀ x y, ⟪x,T y⟫_ℝ=⟪y,T x⟫_ℝ) : E →ₗ[ℝ] E where
  toFun := T
  map_add' x y := by
    apply ext_inner_left ℝ
    intro z
    rw [hT,inner_add_left,hT x z,hT y z,inner_add_right]
  map_smul' r x := by
    apply ext_inner_left ℝ
    intro z
    simp only [hT z (r • x),real_inner_smul_left,hT x z,real_inner_smul_right,RingHom.id_apply]

lemma quadratic_lower_of_norm [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E)
    (hT : T.IsPositive) (C : ℝ) (hn : ∀ x, ‖x‖≤C*‖T x‖) (x : E) :
    ‖x‖^2≤C*⟪x,T x⟫_ℝ := by
  let b := hT.isSymmetric.eigenvectorBasis rfl
  have he (i : Fin (Module.finrank ℝ E)) : 1≤C*hT.isSymmetric.eigenvalues rfl i := by
    have h := hn (b i)
    simpa only [b,hT.isSymmetric.apply_eigenvectorBasis,norm_smul,Real.norm_eq_abs,
      RCLike.ofReal_real_eq_id,id_eq,abs_of_nonneg (hT.nonneg_eigenvalues rfl i),OrthonormalBasis.norm_eq_one,mul_one] using h
  have hnorm : ‖x‖^2=∑i,(b.repr x i)^2 := by
    rw [←b.repr.norm_map x,PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  rw [hnorm,←b.repr.inner_map_map x (T x)]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_sum]
  apply sum_le_sum
  intro i _
  have hmul := mul_le_mul_of_nonneg_right (he i) (sq_nonneg (b.repr x i))
  have hdiag : b.repr (T x) i=hT.isSymmetric.eigenvalues rfl i*b.repr x i :=
    hT.isSymmetric.eigenvectorBasis_apply_self_apply rfl x i
  rw [hdiag]
  nlinarith only [hmul]
end Mettapedia.Analysis.PositiveOperatorLowerBound
