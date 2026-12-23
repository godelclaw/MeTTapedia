import Mettapedia.Combinatorics.WitnessRigidity.JointTestEvent
import Mettapedia.Combinatorics.WitnessRigidity.JointTestHalf

/-!
# A conservation law for binary tests

Each interior test compares two singleton indicators. The extra test
compares the special atom on the left with its complement on the right.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

namespace Half
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {π : Option X × Option Y → ℝ}

def left : Option (X × Y) → Option X → Prop
  | none => (· = none)
  | some z => (· = some z.1)

def right : Option (X × Y) → Option Y → Prop
  | none => (· ≠ none)
  | some z => (· = some z.2)

def test (i : Option (X × Y)) := mismatch (left i) (right i)

def base (X Y : Type*) [Fintype X] [Fintype Y] := atom X + atom Y

omit [Nonempty X] [Nonempty Y] in
theorem inner_test (h : Joint (half X) (half Y) π) (z : X × Y) :
    mean π (test (some z)) = base X Y - 2*π (some z.1,some z.2) :=
  h.singleton_cost _ _

omit [Nonempty Y] in
theorem extra_test (h : Joint (half X) (half Y) π) :
    mean π (test none) = 2*π (none,none) := by
  change mean π (mismatch (· = none) (fun y => ¬ y = none)) = _
  rw [mismatch_not,mean_sub,mean_const (h.law (half_law X)),h.singleton_cost]
  simp only [half]
  ring

theorem conservation (h : Joint (half X) (half Y) π) :
    ∑ i : Option (X × Y), mean π (test i) = (Fintype.card (X × Y) : ℝ) * base X Y := by
  rw [Fintype.sum_option, extra_test h,corner h]
  simp only [inner_test h,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  ring

def optimum (X Y : Type*) [Fintype X] [Fintype Y] :=
  (Fintype.card (X × Y) : ℝ) * base X Y / (Fintype.card (X × Y) + 1 : ℝ)

theorem required (h : Joint (half X) (half Y) π) {b : ℝ}
    (ht : ∀ i, mean π (test i) ≤ b) : optimum X Y ≤ b := by
  have hh := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [conservation h,sum_const,card_univ,Fintype.card_option,nsmul_eq_mul] at hh
  push_cast at hh
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card (X × Y) : ℝ) + 1)).mpr
  rw [mul_comm b]
  exact hh

end Half

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
