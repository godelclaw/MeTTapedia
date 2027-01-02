import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutMasks

/-!
# Evaluation via the coefficient matrix

The two sides may use arbitrary local functions of their respective
inputs. The only constraint is the additive separation at each symbol.
Products couple all the symbols, with a weight for every joint word.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

variable {I A B E K : Type*} [Fintype I] [Field K]

def monomial (x : I → E → K) (u : Part I E) :=
  ∏ i, ((u i).map (x i)).getD 1

def values (x : A → I → E → K) : Matrix A (Part I E) K :=
  of fun a u => monomial (x a) u

variable [DecidableEq I] [Fintype E]

def evaluate (c : (I → E) → K) (x : A → I → E → K) (y : B → I → E → K) :
    Matrix A B K :=
  of fun a b => ∑ p, c p * ∏ i, (x a i (p i) + y b i (p i))

omit [Fintype E] in
theorem monomial_mask (x : I → E → K) (p : I → E) (s : Finset I) :
    monomial x (mask s p) = ∏ i ∈ s, x i (p i) := by
  calc
    _ = ∏ i, if i ∈ s then x i (p i) else 1 := by
      exact prod_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [mask,h]
    _ = _ := by rw [prod_ite_mem, univ_inter]

theorem column_sum (c : (I → E) → K) (v : Part I E) (x : Part I E → K) :
    ∑ u, x u * coeff c u v =
      ∑ s : Finset I, ∑ p : I → E, if mask sᶜ p = v then x (mask s p) * c p else 0 := by
  simp only [coeff,of_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases e : mask sᶜ p = v <;> simp [e,mul_ite]

theorem factor (c : (I → E) → K) (x : A → I → E → K) (y : B → I → E → K) :
    evaluate c x y = values x * coeff c * (values y)ᵀ := by
  ext a b
  simp only [evaluate, values, of_apply, Matrix.mul_apply, transpose_apply, column_sum, sum_mul]
  simp only [Fintype.prod_add, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, monomial_mask]
  ring

theorem upper [Fintype B] (c : (I → E) → K) (x : A → I → E → K) (y : B → I → E → K) :
    (evaluate c x y).rank ≤ ∑ s, (cut c s).rank := by
  rw [factor, ← coeff_rank]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
