import Mettapedia.Combinatorics.WitnessRigidity.ClashDensity

/-!
# Signed correlations over the ternary field

The trace kernel is positive semidefinite. Its quadratic form on a
histogram is the sum of the three squared pairwise differences.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy

variable {X Y : Type*} [Fintype X]

def corr (u v : X → F) := ∑ x, ∑ y, tr (u x - v y)

theorem traces (x y : F) : (∑ a, tr (a+x)*tr (a+y)) = 3*tr (x-y) := by
  revert x y
  decide

theorem gram (u v : X → F) :
    3 * corr u v =
      ∑ a, (∑ x, tr (a+u x)) * ∑ y, tr (a+v y) := by
  unfold corr
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm (f := fun a x => ∑ y, tr (a+u x)*tr (a+v y))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => (traces _ _).symm

theorem correlate (u v : X → F) : 2 * corr u v ≤ corr u u + corr v v := by
  refine le_of_mul_le_mul_left ?_ (show (0:ℤ) < 3 by decide)
  rw [mul_left_comm,mul_add,gram,gram,gram,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro a _
  nlinarith [sq_nonneg ((∑ x, tr (a+u x)) - ∑ x, tr (a+v x))]

variable [AddCommGroup X]

theorem vanish (p : X → F) (e : ∀ x y, p (x+y) = p x + p y) (z : ∃ x, p x ≠ 0) (c : F) :
    ∑ x, tr (c+p x) = 0 := by
  obtain ⟨x,n⟩ := z
  have shift (y) : ∑ a, tr ((c+p a)+p y) = ∑ a, tr (c+p a) :=
    Fintype.sum_equiv (Equiv.addRight y) _ _ (by intro a; simp [e,add_assoc])
  have neg : p (-x) = -p x := by
    have v : p 0 = 0 := by simpa using e 0 0
    exact eq_neg_of_add_eq_zero_left (by rw [← e,neg_add_cancel,v])
  have t := congrArg₂ (· + ·) (shift x) (shift (-x))
  rw [← sum_add_distrib] at t
  simp only [neg,← sub_eq_add_neg,tr_add,← sum_mul] at t
  rw [show tr (p x) = -1 by simp [tr,n]] at t
  omega

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
