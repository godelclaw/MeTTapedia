import Mettapedia.Combinatorics.WitnessRigidity.JointTestCapacity

/-!
# Sharp common error threshold for single-bit tests
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

namespace Half
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {π : Option X × Option Y → ℝ}

open scoped Classical

variable (X Y)

omit [Nonempty X] [Nonempty Y] in
theorem balance : optimum X Y = base X Y - 2*mass X Y := by
  unfold optimum mass
  field_simp
  ring

theorem attained :
    ∃ π, Joint (half X) (half Y) π ∧ ∀ i, mean π (test i) = optimum X Y := by
  let a := fun _ : X × Y => mass X Y
  have h : Joint (half X) (half Y) (fill a) :=
    fit (fun _ => (mass_pos X Y).le) (fun _ => (mass_lt X Y).le)
  refine ⟨_,h,?_⟩
  rintro (_|z)
  · rw [extra_test h]
    simp only [fill,a,sum_const,card_univ,nsmul_eq_mul,mass,optimum]
    field_simp
  · rw [inner_test h,balance]
    rfl

def threshold (X Y : Type*) [Fintype X] [Fintype Y] :=
  base X Y - 2*raised X Y

theorem strict_gap : threshold X Y < optimum X Y := by
  rw [balance]
  unfold threshold
  linarith [mass_lt X Y]

theorem threshold_eq :
    threshold X Y = 2*((Fintype.card (X × Y) : ℝ) * raised X Y - raised X Y) := by
  have hh := width_pos X Y
  unfold threshold raised
  field_simp

variable {X Y}

def deleted (i : Option (X × Y)) (z : X × Y) :=
  raised X Y - if (some z) = i then raised X Y else 0

theorem erase_feasible (i : Option (X × Y)) :
    ∃ π, Joint (half X) (half Y) π ∧ ∀ j, j ≠ i → mean π (test j) = threshold X Y := by
  have hp := ((mass_pos X Y).trans (mass_lt X Y)).le
  have h : Joint (half X) (half Y) (fill (deleted i)) := by
    apply fit
    · intro z
      unfold deleted
      split <;> simp [hp]
    intro z
    unfold deleted
    split <;> simp [hp]
  refine ⟨_,h,?_⟩
  rintro (_|z) hj
  · obtain _|u := i
    · exact (hj rfl).elim
    rw [extra_test h,threshold_eq]
    simp [fill,deleted,sum_sub_distrib]
  rw [inner_test h]
  simp [fill,deleted,hj,threshold]

end Half

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
