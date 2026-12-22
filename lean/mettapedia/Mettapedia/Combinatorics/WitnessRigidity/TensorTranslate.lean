import Mettapedia.Combinatorics.WitnessRigidity.TensorColumns

/-!
# Translate and extract in either order
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

def twist (t : Point k) : Table n k →+* Table n k :=
  eval₂Hom C fun i => X i + C (C (t i))

theorem twist_C (t : Point k) (p : Test n) : twist t (C p) = C p := eval₂Hom_C _ _ _
theorem twist_X (t : Point k) (i : Fin k) :
    twist t (X i : Table n k) = X i + C (C (t i)) := by simp [twist]

theorem translate (p : Test (n+k)) (x : Point n) (t : Point k) :
    columns n k (shift (join x t) p) =
      twist t (MvPolynomial.map (shift x) (columns n k p)) := by
  have c (a : F) : columns n k (C a) = C (C a) := by
    change sumRingEquiv F (Fin k) (Fin n) (rename (axes n k).symm (C a)) = _
    rw [rename_C,sumRingEquiv_C]
  induction p using MvPolynomial.induction_on with
  | C a => rw [shift_C,c,map_C,shift_C,twist_C]
  | add p q a b => rw [map_add,map_add,map_add,map_add,map_add,a,b]
  | mul_X p i a =>
    rw [map_mul,map_mul,map_mul,map_mul,map_mul,a,shift_X,map_add,c]
    obtain ⟨i,rfl⟩ := (axes n k).surjective i
    have e : columns n k (X (axes n k i)) = sumRingEquiv F (Fin k) (Fin n) (X i) := by
      change sumRingEquiv F (Fin k) (Fin n) (rename (axes n k).symm (X _)) = _
      rw [rename_X,Equiv.symm_apply_apply]
    rw [e]
    cases i with
    | inl i => rw [left,sumRingEquiv_X_inl,map_X,twist_X]
    | inr i => rw [right,sumRingEquiv_X_inr,map_C,twist_C,shift_X,map_add]

def row (d : Power n) (p : Table n k) : Test k :=
  ∑ e ∈ p.support, monomial e ((p.coeff e).coeff d)

theorem row_coeff (d : Power n) (p : Table n k) (e : Power k) :
    (row d p).coeff e = (p.coeff e).coeff d := by
  rw [row,coeff_sum,sum_eq_single e]
  · simp
  · intro l _ h
    simp [coeff_monomial,h]
  intro a
  simp [notMem_support_iff.mp a]

theorem row_C (d : Power n) (p : Test n) : row d (C p : Table n k) = C (p.coeff d) := by
  ext e
  rw [row_coeff,coeff_C,coeff_C]
  split <;> simp

theorem row_add (d : Power n) (p q : Table n k) : row d (p+q) = row d p + row d q := by
  ext e
  simp [row_coeff]

theorem row_X (d : Power n) (p : Table n k) (i : Fin k) :
    row d (p * X i) = row d p * X i := by
  ext e
  rw [row_coeff,coeff_mul_X',coeff_mul_X']
  split <;> simp [row_coeff]

theorem row_scalar (d : Power n) (p : Table n k) (a : F) :
    row d (p * C (C a)) = row d p * C a := by
  ext e
  rw [row_coeff,mul_comm p,mul_comm (row _ _),coeff_C_mul,coeff_C_mul,coeff_C_mul,row_coeff]

theorem row_twist (d : Power n) (p : Table n k) (t : Point k) :
    row d (twist t p) = shift t (row d p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [twist_C,row_C,shift_C]
  | add p q a b => rw [map_add,row_add,row_add,map_add,a,b]
  | mul_X p i a =>
    rw [map_mul,twist_X,mul_add,row_add,row_X,row_scalar,a,row_X,map_mul,shift_X,mul_add]

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
