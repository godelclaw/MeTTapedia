import Mettapedia.Combinatorics.WitnessRigidity.PathRepairError
import Mettapedia.Combinatorics.WitnessRigidity.PathRepairAscent

/-!
# One signed tick requires six occurrence edits
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


def distance₁ (n : ℕ) (x y : Clock) :=
  ∑ l : Level n, (y l.val-x l.val).natAbs

def edits (m : ℕ) (u v : DiagonalRepair.State n) (w : World n) :=
  (m:ℝ) * (|u.1 w - v.1 w| + |u.2 w - v.2 w|)

theorem edits_sum (m : ℕ) (u v : DiagonalRepair.State n) :
    cost m u v = ∑ w, edits m u v w := by
  rw [cost,movement,mul_sum]
  rfl

theorem six (n : ℕ) (x y : Clock) :
    (6:ℝ) * distance₁ n x y =
      ∑ w : World n, ((y w.1.val - x w.1.val).natAbs : ℝ) := by
  rw [distance₁,Nat.cast_sum,mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  simp

theorem slot (hu : Encodes m u x) (hv : Encodes m v y)
    (l : Level n) (a : Bool) (t : Fin 3) :
    ((y l.val-x l.val).natAbs:ℝ) ≤ edits m u v (l,a,t) := by
  have he : |(m:ℝ) * (change u.1 u.2 l a t - change v.1 v.2 l a t)| =
      ((y l.val-x l.val).natAbs:ℝ) := by
    rw [mul_sub,hu,hv,abscast,Int.cast_sub]
    cases a
    · exact abs_sub_comm _ _
    simp [sub_eq_add_neg,add_comm]
  rw [← he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),edits]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [change,change,sub_sub_sub_comm]
  exact abs_sub _ _

theorem cost_bound (hu : Encodes m u x) (hv : Encodes m v y) :
    (6:ℝ) * distance₁ n x y ≤ cost m u v := by
  rw [six,edits_sum]
  exact sum_le_sum fun w _ => slot hu hv _ _ _

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
