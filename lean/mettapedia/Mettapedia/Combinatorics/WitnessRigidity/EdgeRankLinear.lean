import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankPermanent

/-!
# Linear matrix tests also certify the lower bound on the closure
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
open Matrix Finset EdgePacking
open scoped Classical

variable {K V T : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype T]
variable {W X : Type*} [Fintype W] [Fintype X]

open Equiv MvPolynomial

/-- Each cell may take any linear combination of the permutation entries. -/
def linear (w : W → X → Perm V → K) (y : Perm V → K) : Matrix W X K :=
  of (fun i j => ∑ p, w i j p * y p)

theorem Expansion.linear_bound (w : W → X → Perm V → K) {y : Perm V → K}
    {u : T → V → V → K} {c : T → K} (h : Expansion y u c) {r : ℕ}
    (b : ∀ a : V → V → K, (linear w (product a)).rank ≤ r) :
    (linear w y).rank ≤ Fintype.card T * r := by
  have eq : linear w y = ∑ i, c i • linear w (product (u i)) := by
    ext i j
    simp only [linear,of_apply,h _,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_left_comm ..))
  rw [eq]
  exact finite_sum _ _ univ (fun _ => b _)

theorem Border.linear_bound (w : W → X → Perm V → K) {y : Perm V → K}
    (h : Border T y) {r : ℕ} (b : ∀ a : V → V → K, (linear w (product a)).rank ≤ r) :
    (linear w y).rank ≤ Fintype.card T * r := by
  let P := of (fun i j => ∑ p, C (w i j p) * MvPolynomial.X p)
  have eq (z : Perm V → K) : P.map (eval z) = linear w z := by
    ext i j
    simp [P,linear]
  rw [← eq]
  apply h.transfer P
  intro t u c rep
  rw [eq]
  exact rep.linear_bound _ b

end Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
