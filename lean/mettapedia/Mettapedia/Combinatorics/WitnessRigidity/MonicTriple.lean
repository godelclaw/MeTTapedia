import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A balanced identity of two monomial triples

In positive characteristic equality of coefficients alone records
multiplicities modulo the characteristic. For a three by three
determinant, a single common exponent suffices. Without one, neither triple can
have an exponent of multiplicity one, so each would be constant.
Balance of the total exponents then forces a common term anyway.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Monic
open AddMonoidAlgebra

variable (K : Type*) [Field K] {Γ : Type*}

noncomputable def X (a : Γ) : AddMonoidAlgebra K Γ := single a 1

variable {a b c d e f : Γ}

def Apart (a b c d e f : Γ) :=
  a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f

theorem Apart.flip (h : Apart a b c d e f) : Apart d e f a b c := by
  unfold Apart at *
  grind

theorem constant_of_apart (h : Apart a b c d e f)
    (eq : X K a + X K b + X K c = X K d + X K e + X K f) :
    a = b ∧ a = c := by
  classical
  obtain ⟨ad,ae,af,bd,be,bf,cd,ce,cf⟩ := h
  have coeff (x : Γ) := congrArg (fun p : AddMonoidAlgebra K Γ => p.coeff x) eq
  by_cases ab : a = b
  · refine ⟨ab, ?_⟩
    by_contra ac
    have bc := ab ▸ ac
    simpa [X, ac, show b ≠ c from bc, cd.symm, ce.symm, cf.symm] using coeff c
  by_cases ac : a = c
  · have cb : c ≠ b := ac ▸ ab
    simpa [X, ab, cb, bd.symm, be.symm, bf.symm] using coeff b
  simpa [X, Ne.symm ab, Ne.symm ac, ad.symm, ae.symm, af.symm] using coeff a

variable [AddCommGroup Γ] [IsAddTorsionFree Γ]

theorem balanced (h : Apart a b c d e f) (total : a+b+c = d+e+f) :
    X K a + X K b + X K c ≠ X K d + X K e + X K f := by
  intro eq
  obtain ⟨rfl,rfl⟩ := constant_of_apart K h eq
  obtain ⟨rfl,rfl⟩ := constant_of_apart K h.flip eq.symm
  apply h.1
  apply ((show AddCommute a d from add_comm a d).nsmul_right_inj (by decide : (3 : ℕ) ≠ 0)).mp
  simpa only [succ_nsmul, zero_smul, zero_add] using total

abbrev Frac (K Γ : Type*) [Field K] [AddCommGroup Γ] :=
  FractionRing (AddMonoidAlgebra K Γ)

noncomputable def entry (u : Γ) : Frac K Γ :=
  algebraMap (AddMonoidAlgebra K Γ) (Frac K Γ) (X K u)

noncomputable def matrix {R J : Type*} (u : R → J → Γ) := Matrix.of fun r j => entry K (u r j)

omit [IsAddTorsionFree Γ] in
theorem entry_add (u v : Γ) : entry K (u+v) = entry K u * entry K v := by
  simp [entry, X, ← map_mul, single_mul_single]

omit [IsAddTorsionFree Γ] in
theorem entry_ne (u : Γ) : entry K u ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (single_ne_zero.mpr one_ne_zero)

theorem entries (h : Apart a b c d e f) (total : a+b+c = d+e+f) :
    entry K a + entry K b + entry K c ≠ entry K d + entry K e + entry K f := by
  intro eq
  apply balanced K h total
  apply IsFractionRing.injective (AddMonoidAlgebra K Γ) (Frac K Γ)
  simpa only [map_add, entry] using eq

end Mettapedia.Combinatorics.WitnessRigidity.Monic
