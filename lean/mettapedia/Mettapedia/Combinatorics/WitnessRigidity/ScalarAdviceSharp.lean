import Mettapedia.Combinatorics.WitnessRigidity.ScalarAdviceDegrees

/-!
# A fixed supply attaining every linear and symmetric quadratic reading

Use separate variables for the first and second coefficients of
each generator. Single generators reveal the second variables
and products reveal the quadratic monomials in the first ones.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
open Finset Module Submodule PrefixRank CutGap
open scoped Classical

variable {K A R I U : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {π : R →ₗ[K] K} {τ : R →ₗ[K] A}

noncomputable section

abbrev D (K I : Type*) [Field K] := MvPolynomial (I ⊕ I) K

def generatorAt (K : Type*) [Field K] (i : I) : base K (D K I) :=
  mark K (MvPolynomial.X (.inl i)) + output K (MvPolynomial.X (.inr i))

def entries (g : I → R) : I ⊕ Sym2 I → R :=
  Sum.elim g (Sym2.lift ⟨fun i j => g i * g j,fun _ _ => mul_comm _ _⟩)

theorem supplied (g : I → R) : Supplies K g (entries g) := by
  rintro (i|u)
  · exact Algebra.subset_adjoin ⟨i,rfl⟩
  · induction u using Sym2.inductionOn with
    | _ i j =>
      exact (Algebra.adjoin K (Set.range g)).mul_mem
        (Algebra.subset_adjoin ⟨i,rfl⟩) (Algebra.subset_adjoin ⟨j,rfl⟩)

open Polynomial

theorem single_at (i : I) : second (generatorAt K i) = MvPolynomial.X (.inr i) := by
  rw [generatorAt,map_add,observe]
  suffices second (mark K (MvPolynomial.X (Sum.inl i : I ⊕ I) : D K I)) = 0 by rw [this,zero_add]
  change (X * C (MvPolynomial.X (Sum.inl i : I ⊕ I) : D K I)).coeff 2 = 0
  rw [coeff_X_mul,coeff_C]
  simp

theorem double_at (i j : I) :
    second (generatorAt K i * generatorAt K j) =
      MvPolynomial.X (.inl i) * MvPolynomial.X (.inl j) := by
  let L (a : I) := C (MvPolynomial.X (.inl a) : D K I)
  let H (a : I) := C (MvPolynomial.X (.inr a) : D K I)
  change ((X * L i + X^2 * H i) * (X * L j + X^2 * H j)).coeff 2 = _
  rw [show (X * L i + X^2 * H i) * (X * L j + X^2 * H j) =
      X^2 * ((L i + X * H i) * (L j + X * H j)) by ring, coeff_X_pow_mul _ 2 0]
  simp [mul_coeff_zero,L]

theorem basis (K I : Type*) [Field K] :
    LinearIndependent K (second ∘ entries (generatorAt (I := I) K)) := by
  have eq : second ∘ entries (generatorAt (I := I) K) =
      (MvPolynomial.basisMonomials (I ⊕ I) K) ∘ powers := by
    funext p
    rcases p with i|u
    · exact single_at i
    · induction u using Sym2.inductionOn with
      | _ i j =>
        change second (generatorAt K i * generatorAt K j) =
          MvPolynomial.monomial (Finsupp.single (Sum.inl i : I ⊕ I) 1 +
            Finsupp.single (.inl j) 1) 1
        rw [double_at,MvPolynomial.X,MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial,one_mul]
  rw [eq]
  exact (MvPolynomial.basisMonomials (I ⊕ I) K).linearIndependent.comp powers powers_inj

theorem strict : StrictMono capacity := by
  intro i j h
  exact Nat.add_lt_add_of_lt_of_le h (Nat.choose_le_choose 2 (Nat.succ_le_succ h.le))

theorem tight (K I : Type*) [Field K] [Fintype I] :
    let g := generatorAt (I := I) K
    let f := entries g
    Supplies K g f ∧
    finrank K (span K (Set.range (second ∘ f))) = capacity (Fintype.card I) ∧
    ∀ (m : ℕ) (g' : Fin m → base K (D K I)), Supplies K g' f → Fintype.card I ≤ m := by
  refine ⟨supplied _,?_,?_⟩
  · rw [finrank_span_eq_card (basis K I),Fintype.card_sum,Sym2.card]
    rfl
  · intro m g' h
    apply strict.le_iff_le.mp
    have e := lower unit cubic vanish h (basis K I)
    rw [Fintype.card_sum,Sym2.card,Fintype.card_fin] at e
    exact e

end

end Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
