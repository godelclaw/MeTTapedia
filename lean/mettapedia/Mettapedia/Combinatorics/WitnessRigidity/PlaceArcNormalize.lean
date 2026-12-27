import Mettapedia.Combinatorics.WitnessRigidity.PlaceArcPoint

/-!
# Normalizing projective coordinates over an arbitrary valuation subring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
open Finset Equiv EdgeRank MvPolynomial IsLocalRing
open scoped Classical

variable {K F R I J V T : Type*} [Field K] [Field F] [CommRing R]

/-- Simultaneously clear every pole of a finite vector using a common
scalar. At least one of the resulting projective coordinates equals one. -/
theorem normalize [Fintype I] (B : ValuationSubring F) (a : I → F) :
    ∃ (z : B) (v : I → B), B.subtype z ≠ 0 ∧
      (∀ i, B.subtype (v i) = B.subtype z * a i) ∧ (z = 1 ∨ ∃ i, v i = 1) := by
  let x : Option I → F := fun o => o.elim 1 a
  obtain ⟨j,_,big⟩ := Finset.exists_max_image (univ : Finset (Option I))
    (fun o => B.valuation (x o)) ⟨none,mem_univ _⟩
  have high : 1 ≤ B.valuation (x j) := by
    simpa [x] using big none (mem_univ _)
  have nz : x j ≠ 0 := by
    intro e
    simp [e] at high
  have good (i : Option I) : x i / x j ∈ B := by
    rw [← B.valuation_le_one_iff,Valuation.map_div,div_le_one₀ (lt_of_lt_of_le zero_lt_one high)]
    exact big i (mem_univ _)
  let c := fun i => (⟨x i / x j,good i⟩ : B)
  have one : c j = 1 := Subtype.ext (div_self nz)
  refine ⟨c none,fun i => c (some i),?_,?_,?_⟩
  · exact div_ne_zero (show x none ≠ 0 from one_ne_zero) nz
  · intro i
    change a i / x j = (1 / x j) * a i
    rw [one_div,div_eq_inv_mul]
  cases j with
  | none => exact Or.inl one
  | some i => exact Or.inr ⟨i,one⟩

end Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
