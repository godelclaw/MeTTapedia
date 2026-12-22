import Mettapedia.Combinatorics.WitnessRigidity.MinorTransfer

/-!
# Old coefficients as a polynomial over the new variables
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

def exchange (n k : ℕ) : Table n k →+* Table k n :=
  eval₂Hom (MvPolynomial.map C) (fun i => C (X i))

theorem exchange_C (p : Test n) : exchange n k (C p) = MvPolynomial.map C p :=
  eval₂Hom_C _ _ _
theorem exchange_X (i : Fin k) : exchange n k (X i) = C (X i) := by
  simp [exchange]

theorem exchange_coeff (q : Table n k) (d : Power n) (e : Power k) :
    ((exchange n k q).coeff d).coeff e = (q.coeff e).coeff d := by
  induction q using MvPolynomial.induction_on generalizing e with
  | C a =>
    rw [exchange_C,coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add p q a b => simp [a,b]
  | mul_X p i a =>
    rw [map_mul,exchange_X,mul_comm (exchange _ _ _),coeff_C_mul,
      mul_comm (X i),coeff_mul_X',coeff_mul_X']
    split <;> simp [a]

def expandAt (k : ℕ) (x : Point n) : Test (n+k) →+* Table k n :=
  (exchange n k).comp ((MvPolynomial.map (shift x)).comp (columns n k).toRingHom)

theorem extracted (p : Test (n+k)) (x : Point n) (d : Power n) :
    sectionAt p x d = (expandAt k x p).coeff d := by
  ext e
  rw [section_coeff,expandAt,RingHom.comp_apply,RingHom.comp_apply,exchange_coeff,
    coeff_map,RingEquiv.toRingHom_eq_coe]
  rfl

theorem expand_C (x : Point n) (a : F) : expandAt k x (C a) = C (C a) := by
  have l : columns n k (C a) = C (C a) := by
    change sumRingEquiv F (Fin k) (Fin n) (rename (axes n k).symm (C a)) = _
    rw [rename_C,sumRingEquiv_C]
  change exchange n k (MvPolynomial.map (shift x) (columns n k (C a))) = _
  rw [l,map_C,shift_C,exchange_C,map_C]

theorem expand_X (x : Point n) (i : Fin k ⊕ Fin n) :
    expandAt k x (X (axes n k i)) =
      Sum.elim (fun j => C (X j)) (fun j => X j + C (C (x j))) i := by
  have l : columns n k (X (axes n k i)) = sumRingEquiv F (Fin k) (Fin n) (X i) := by
    change sumRingEquiv F (Fin k) (Fin n) (rename (axes n k).symm (X _)) = _
    rw [rename_X,Equiv.symm_apply_apply]
  change exchange n k (MvPolynomial.map (shift x) (columns n k (X (axes n k i)))) = _
  rw [l]
  cases i with
  | inl i => rw [sumRingEquiv_X_inl,map_X,exchange_X];rfl
  | inr i => rw [sumRingEquiv_X_inr,map_C,shift_X,exchange_C,map_add,map_X,map_C];rfl

end Mettapedia.Combinatorics.WitnessRigidity.Minor
