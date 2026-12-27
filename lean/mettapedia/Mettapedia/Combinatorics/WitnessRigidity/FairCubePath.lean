import Mettapedia.Combinatorics.WitnessRigidity.FairCubeMass

/-!
# A sharp path estimate for translation of a real function on the cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}

def drift (f : Vec I → ℝ) (a : Vec I) := ∑ x, |f x - f (diff a x)|
def step (f : Vec I → ℝ) (i : I) := ∑ x, |f x - f (flip i x)|

theorem path (f : Vec I → ℝ) (s : Finset I) : drift f (mask s) ≤ ∑ i ∈ s, step f i := by
  induction s using Finset.induction_on with
  | empty => simp [drift,show mask (∅ : Finset I) = blank by ext; simp [mask,blank],blank_left]
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm]
    have he := sum_translate (mask s) (fun u => |f u - f (flip i u)|)
    refine le_trans ?_ (add_le_add_left ih (step f i))
    unfold drift step
    rw [← he,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [successor hi]
    apply abs_sub_le

theorem half (i : I) (r : ℝ) :
    2 * (∑ a : Vec I, if a i then r else 0) = size I * r := by
  let g (a : Vec I) := if a i then r else 0
  have he (a : Vec I) : g (toggle i a) + g a = r := by
    change g (flip i a) + g a = _
    simp only [g,flip_at]
    cases a i <;> simp
  change 2 * ∑ a, g a = _
  rw [two_mul,← Equiv.sum_comp (toggle i) g]
  have ha := congrArg (fun u : Vec I → ℝ => ∑ a, u a)
    (funext he)
  simpa [sum_add_distrib,size,Equiv.sum_comp] using ha

theorem total_drift (f : Vec I → ℝ) :
    2 * (∑ a, drift f a) ≤ size I * ∑ i, step f i := by
  have he (a : Vec I) : drift f a ≤ ∑ i, if a i then step f i else 0 := by
    have h := path f (active a)
    rwa [restore,active,sum_filter] at h
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => he a)) zero_le_two).trans_eq ?_
  rw [sum_comm,mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => half i _

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
