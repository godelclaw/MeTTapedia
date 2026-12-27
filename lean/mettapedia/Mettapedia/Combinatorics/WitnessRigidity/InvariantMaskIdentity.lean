import Mettapedia.Combinatorics.WitnessRigidity.InvariantMaskAll

/-!
# The full row-product identity of Houston, Goucher and Johnston over commutative rings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

open Matrix

variable {R : Type*} [CommRing R]

theorem row_product (X : Matrix I I R) (p : Parts I) :
    (∏ i, ∑ j, (mask p i j : R) * X i j) =
      ∑ f : I → I, (∏ i, (mask p i (f i) : R)) * ∏ i, X i (f i) := by
  rw [Fintype.prod_sum (fun i j => (mask p i j : R) * X i j)]
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib]

theorem determinant (X : Matrix I I R) :
    X.det = ∑ p ∈ families I, (weight p : R) * ∏ i, ∑ j, (mask p i j : R) * X i j := by
  have v := project_all (fun f : I → I => ∏ i, X i (f i))
  have g : X.det = ∑ f : I → I, (value f : R) * ∏ i, X i (f i) := by
    rw [v,← det_transpose,det_apply']
    rfl
  rw [g]
  simp_rw [row_product,mul_sum]
  rw [sum_comm (s := families I)]
  apply sum_congr rfl
  intro f _
  rw [value,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [Int.cast_mul,Int.cast_prod,mul_assoc]

end

end Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
