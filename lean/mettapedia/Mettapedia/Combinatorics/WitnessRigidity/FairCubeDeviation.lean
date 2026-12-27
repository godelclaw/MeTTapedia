import Mettapedia.Combinatorics.WitnessRigidity.FairCubePath

/-!
# The scalar L¹ bound and its application along each orbit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}

def avg (f : Vec I → ℝ) := (∑ x, f x) / size I

theorem point (f : Vec I → ℝ) (x : Vec I) :
    size I * |f x - avg f| ≤ ∑ a, |f x - f (diff a x)| := by
  have he : size I * (f x - avg f) = ∑ a, (f x - f (diff a x)) := by
    rw [mul_sub,avg,mul_div_cancel₀ _ (size_pos I).ne',sum_sub_distrib]
    simp_rw [fun a => exchange a x]
    rw [sum_translate x f,sum_const,card_univ,nsmul_eq_mul]
    rfl
  rw [← abs_of_pos (size_pos I),← abs_mul,he]
  exact abs_sum_le_sum_abs _ _

theorem deviation (f : Vec I → ℝ) :
    2 * (∑ x, |f x - avg f|) ≤ ∑ i, step f i := by
  apply le_of_mul_le_mul_left _ (size_pos I)
  rw [mul_left_comm,mul_sum]
  refine le_trans ?_ (total_drift f)
  unfold drift
  rw [sum_comm (f := fun a x => |f x - f (diff a x)|)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => point f x)) zero_le_two

def slice (w : Table I) (d x : Vec I) := w x (diff x d)
def balance (w : Table I) : Table I := noise (fun d => weight w d / size I)

theorem is_fair (w : Table I) : Fair (balance w) := fair_noise _

theorem preserves (w : Table I) : weight (balance w) = weight w := by
  funext d
  change (∑ x, noise _ x (diff x d)) = _
  simp only [noise,cancel,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (size_pos I).ne'

theorem fixed : balance w = w ↔ Fair w :=
  ⟨fun h => h ▸ is_fair w,fun h => (funext fun x => funext (formula.mp h x)).symm⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
