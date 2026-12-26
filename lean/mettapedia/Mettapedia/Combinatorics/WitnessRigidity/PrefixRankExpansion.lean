import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankBorder
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# From coefficient layers to polynomial layers

Distribute a product of sums in the order of the matrix factors.
The entries may be taken over any commutative ring, and each letter
can supply an arbitrary scalar multiplier at each site.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical

variable {E K : Type*} {n m q w : ℕ}
variable {R : Type*} [CommRing K] [CommRing R] [Fintype E]

def weighted (φ : K →+* R) (M : Layers E K n w) (a : Fin n → E → R) :
    Matrix (Fin w) (Fin w) R :=
  (List.ofFn fun i => ∑ e, a i e • (M i e).map φ).prod

theorem expand (φ : K →+* R) (M : Layers E K n w) (a : Fin n → E → R) :
    weighted φ M a = ∑ x : Word E n, (∏ i, a i (x i)) • (run M x).map φ := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    simp [weighted,run,Matrix.map_one]
  | succ n ih =>
    let N := fun i : Fin n => M i.succ
    let b := fun i : Fin n => a i.succ
    have e : weighted φ M a =
        (∑ e, a 0 e • (M 0 e).map φ) * weighted φ N b := by
      rw [weighted,List.ofFn_succ,List.prod_cons]
      rfl
    rw [e,ih,Finset.sum_mul]
    conv_rhs =>
      rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => E)), Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [Matrix.smul_mul,Matrix.mul_smul, smul_smul]
    conv_rhs => rw [Fin.prod_univ_succ]
    have eq : Fin.consEquiv (n := n) (fun _ => E) (v,g) = cons v g := rfl
    simp only [eq,cons,run,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ,
      N,b,Matrix.map_mul]

abbrev Powers (D : ℕ) := Fin (D+1)

noncomputable def exponent {D : ℕ} (x : Word (Powers D) n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (x i).val

theorem exponent_apply {D : ℕ} (x : Word (Powers D) n) (i : Fin n) :
    exponent x i = (x i).val := rfl

theorem exponent_injective {D : ℕ} :
    Function.Injective (exponent (n := n) (D := D)) := by
  intro x y e
  funext i
  apply Fin.ext
  exact congrArg (fun t : Fin n →₀ ℕ => t i) e

open MvPolynomial

variable {D : ℕ}

noncomputable def polyProduct (M : Layers (Powers D) K n w) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) :=
  weighted C M fun i e => X i ^ e.val

noncomputable def encode (f : Word (Powers D) n → K) : MvPolynomial (Fin n) K :=
  ∑ x, monomial (exponent x) (f x)

theorem product_entry (M : Layers (Powers D) K n w) (i j : Fin w) :
    polyProduct M i j = encode (fun x => run M x i j) := by
  rw [polyProduct, expand, Matrix.sum_apply, encode]
  apply sum_congr rfl
  intro x _
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, monomial_eq, mul_comm,
    Finsupp.prod_fintype _ _ (by simp)]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
