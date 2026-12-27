import Mettapedia.Combinatorics.WitnessRigidity.CycleMaskCoefficient

/-!
# Converting the permanent to masked determinants over any commutative ring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleMask
open Finset OrderedBlocks BlockMobius Equiv
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

open Matrix

variable {R : Type*} [CommRing R]

def masked (p : Parts I) (X : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => (mask p i j : R) * X i j

theorem scalar (R : Type*) [CommRing R] (σ : Perm I) :
    (∑ p ∈ families I, (weight p : R) * ∏ i, (mask p (σ i) i : R)) = (σ.sign : ℤ) := by
  simpa only [Int.cast_sum,Int.cast_prod,Int.cast_mul] using
    congrArg (Int.cast : ℤ → R) (CycleMask.transpose σ)

theorem cancel_sign (R : Type*) [CommRing R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self]
  simp

/-- All matrix entries may vary freely, including over rings of positive characteristic. -/
theorem conversion (X : Matrix I I R) :
    X.permanent = ∑ p ∈ families I, (weight p : R) * (masked p X).det := by
  simp only [permanent,det_apply',masked,of_apply,prod_mul_distrib,mul_sum]
  rw [sum_comm (s := families I)]
  apply sum_congr rfl
  intro σ _
  conv_rhs =>
    arg 2
    ext p
    rw [mul_left_comm (weight p : R),← mul_assoc (weight p : R)]
  rw [← mul_sum,← sum_mul,scalar R,← mul_assoc,cancel_sign,one_mul]

theorem integer (X : Matrix I I ℤ) :
    X.permanent = ∑ p ∈ families I, weight p * (masked p X).det := by
  simpa only [Int.cast_id] using conversion X

end

end Mettapedia.Combinatorics.WitnessRigidity.CycleMask
