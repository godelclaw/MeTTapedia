import Mettapedia.Combinatorics.WitnessRigidity.ScalarAdviceWords
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Separating the linear and symmetric quadratic terms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
open Finset Module Submodule PrefixRank CutGap
open scoped Classical

variable {K A R I U : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {π : R →ₗ[K] K} {τ : R →ₗ[K] A}

open Finsupp

noncomputable def powers : I ⊕ Sym2 I → (I ⊕ I →₀ ℕ) :=
  Sum.elim (fun i => single (.inr i) 1) (Sym2.lift ⟨fun i j =>
    single (.inl i) 1 + single (.inl j) 1,fun _ _ => add_comm _ _⟩)

theorem disjoint (i j k : I) : powers (.inl i) ≠ powers (.inr s(j,k)) := by
  intro h
  have t := DFunLike.congr_fun h (.inr i)
  simp [powers,Sym2.lift_mk] at t

theorem pair_inj (i j k l : I)
    (h : powers (.inr s(i,j)) = powers (.inr s(k,l))) : s(i,j) = s(k,l) := by
  have eq : single (Sum.inl i : I ⊕ I) (1 : ℕ) + single (.inl j) 1 =
      single (.inl k) 1 + single (.inl l) 1 := h
  by_cases hk : k = i
  · subst k
    have e := single_left_injective (by decide : (1 : ℕ) ≠ 0) (add_left_cancel eq)
    rw [Sum.inl.inj e]
  by_cases hl : l = i
  · subst l
    conv_rhs at eq => rw [add_comm]
    have e := single_left_injective (by decide : (1 : ℕ) ≠ 0) (add_left_cancel eq)
    rw [Sum.inl.inj e,Sym2.eq_swap]
  have e := DFunLike.congr_fun eq (.inl i)
  simp [single_apply,hk,hl] at e

theorem powers_inj : Function.Injective (powers (I := I)) := by
  rintro (i|u) (j|v) h
  · exact congrArg Sum.inl (Sum.inr.inj (single_left_injective (by decide : (1 : ℕ) ≠ 0) h))
  · induction v using Sym2.inductionOn with
    | _ j k => exact (disjoint i j k h).elim
  · induction u using Sym2.inductionOn with
    | _ i k => exact (disjoint j i k h.symm).elim
  · apply congrArg Sum.inr
    revert h
    exact Sym2.inductionOn₂ u v pair_inj

end Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
