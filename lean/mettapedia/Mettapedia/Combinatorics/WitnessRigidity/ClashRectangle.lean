import Mettapedia.Combinatorics.WitnessRigidity.ClashBounds

/-!
# A rectangular form of the character kernel
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy
variable {X Z B : Type*} [Fintype X] [Fintype Z] [Fintype B]

def cross (u : X → F) (v : Z → F) := ∑ x, ∑ z, tr (u x - v z)

theorem rectangle (u : X → F) (v : Z → F) :
    3 * cross u v = ∑ a, (∑ x, tr (a+u x)) * ∑ z, tr (a+v z) := by
  unfold cross
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm (f := fun a x => ∑ y, tr (a+u x)*tr (a+v y))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => (traces _ _).symm

theorem norm_nonneg (u : X → F) : 0 ≤ corr u u := by
  have b := gram u u
  have p := sum_nonneg (s := univ) (fun a _ => mul_self_nonneg (∑ x, tr (a+u x)))
  omega

theorem schwarz (u : X → F) (v : Z → F) : cross u v ^ 2 ≤ corr u u * corr v v := by
  have t := sum_mul_sq_le_sq_mul_sq univ (fun a => ∑ x, tr (a+u x)) (fun a => ∑ z, tr (a+v z))
  simp only [sq,← rectangle] at t
  change 3 * cross u v * (3 * cross u v) ≤ 3 * corr u u * (3 * corr v v) at t
  nlinarith

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
