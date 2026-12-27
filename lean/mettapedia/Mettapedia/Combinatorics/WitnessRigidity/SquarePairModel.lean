import Mettapedia.Combinatorics.WitnessRigidity.TestTensorFive
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Commuting letters with square zero and a nonzero top monomial
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

structure Laws (K : Type*) [Field K] {V A : Type*} [Fintype V] [DecidableEq V]
    [CommRing A] [Algebra K A] (x : V → A) : Prop where
  vanish : ∀ i, x i ^ 2 = 0
  top : (∏ i, x i) ≠ 0
  erase : ∀ i, ∃ f : A →ₐ[K] A, ∀ j, f (x j) = if j = i then 0 else x j

namespace Concrete
open MvPolynomial

noncomputable def squares (K V : Type*) [Field K] : Ideal (MvPolynomial V K) :=
  Ideal.span (Set.range fun i : V => X i ^ 2)

abbrev Ring (K V : Type*) [Field K] := MvPolynomial V K ⧸ squares K V

noncomputable def letter (K : Type*) [Field K] (i : V) : Ring K V :=
  Ideal.Quotient.mk (squares K V) (X i)

omit [Fintype V] [DecidableEq V] in
theorem nil (i : V) : letter K i ^ 2 = 0 := by
  rw [letter,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_range_self i)

theorem top : (∏ i : V, letter K i) ≠ 0 := by
  let z : V →₀ ℕ := ∑ i : V, Finsupp.single i 1
  have all (i : V) : z i = 1 := by simp [z,Finsupp.finsetSum_apply,Finsupp.single_apply]
  have supp : z.support = univ := by ext i; simp [Finsupp.mem_support_iff,all]
  have prod : (∏ i : V, X i) = monomial z (1 : K) := by
    simpa [supp,all] using (prod_X_pow_eq_monomial (R := K) (s := z))
  have eq : squares K V = Ideal.span ((fun v => monomial v (1 : K)) ''
      Set.range fun i : V => Finsupp.single i 2) := by
    rw [squares,← Set.range_comp]
    simp [Function.comp_def,X_pow_eq_monomial]
  unfold letter
  rw [ne_eq,← map_prod,Ideal.Quotient.eq_zero_iff_mem,eq,prod,mem_ideal_span_monomial_image]
  intro bad
  obtain ⟨_,⟨i,rfl⟩,le⟩ := bad z (by simp [support_monomial])
  have no := le i
  simp [all] at no

theorem laws : Laws K (letter K (V := V)) := by
  refine ⟨nil,top,fun i => ?_⟩
  let g : V → Ring K V := fun j => if j = i then 0 else letter K j
  have van : squares K V ≤ RingHom.ker (aeval g) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,map_pow,aeval_X]
    by_cases h : j = i <;> simp [g,h,nil]
  refine ⟨Ideal.Quotient.liftₐ _ (aeval g) (fun _ hx => van hx),fun j => ?_⟩
  exact aeval_X g j

end Concrete

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
