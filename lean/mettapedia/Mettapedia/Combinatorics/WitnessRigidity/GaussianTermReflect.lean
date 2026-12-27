import Mettapedia.Combinatorics.WitnessRigidity.GaussianTermShape

/-!
# Reflection of Laurent sums and the inverse of a phase
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
open AddMonoidAlgebra Complex PhaseChoice
open scoped Classical

variable {p q : P} {d e : ℤ} {s t : Term}

noncomputable def reflect (f : ℂ →+* ℂ) (p : P) : P :=
  ofCoeff (Finsupp.mapRange f (map_zero f) (p.coeff.equivMapDomain (Equiv.neg ℤ)))

theorem reflect_coeff (f : ℂ →+* ℂ) (p : P) (i : ℤ) :
    (reflect f p).coeff i = f (p.coeff (-i)) := by
  simp [reflect,Finsupp.equivMapDomain_apply]

theorem reflect_add (f : ℂ →+* ℂ) (p q : P) :
    reflect f (p+q) = reflect f p + reflect f q := by
  apply AddMonoidAlgebra.ext
  ext i
  simp [reflect_coeff]

noncomputable def adj := reflect (starRingEnd ℂ)

theorem adj_ne (h : p ≠ 0) : adj p ≠ 0 := by
  intro e
  apply h
  apply AddMonoidAlgebra.ext
  ext i
  have t := congrArg (fun p : P => p.coeff (-i)) e
  simpa [adj,reflect_coeff] using t

theorem Term.conjugate (s : Term) : starRingEnd ℂ s.phase = s.phase⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rcases fourth_cases s.quartic with e | e | e | e <;> simp [e,I_mul_I]

theorem adj_mul (p : P) (s : Term) : adj (p*s.pol) = adj p * (s⁻¹).pol := by
  apply AddMonoidAlgebra.ext
  ext i
  simp only [adj,reflect_coeff,Term.translate,Term.deg_inv,Term.phase_inv,map_mul,
    Term.conjugate,neg_neg,neg_add,sub_eq_add_neg]

noncomputable def Term.flip (s : Term) : Term := ⟨-s.deg,s.phase,s.quartic⟩

noncomputable def rev := reflect (RingHom.id ℂ)

theorem rev_coeff (p : P) (i : ℤ) : (rev p).coeff i = p.coeff (-i) :=
  reflect_coeff _ _ _

theorem rev_mul (p : P) (s : Term) : rev (p*s.pol) = rev p * s.flip.pol := by
  apply AddMonoidAlgebra.ext
  ext i
  simp only [rev_coeff,Term.translate,Term.flip,neg_neg,neg_add,sub_eq_add_neg]

theorem rev_add (p q : P) : rev (p+q) = rev p + rev q := reflect_add _ _ _

@[simp] theorem rev_rev (p : P) : rev (rev p) = p := by
  apply AddMonoidAlgebra.ext
  ext i
  simp [rev_coeff]

end Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
