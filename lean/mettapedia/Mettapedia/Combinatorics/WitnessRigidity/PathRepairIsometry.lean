import Mettapedia.Combinatorics.WitnessRigidity.PathRepairStock

/-!
# The explicit realization attains the edit lower bound on every pair
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


theorem difference (hk : 0 < k) (x y : Clock) (a : Bool) (w : World n) :
    (↑(entries n*k):ℝ)*|inventory k x a w - inventory k y a w| =
      |(stock k x a w:ℝ) - stock k y a w| := by
  rw [← exact_inventory hk x,← exact_inventory hk y,← mul_sub,abs_mul,
    abs_of_pos (size n hk)]

theorem count_edit (hk : 0 < k) (x y : Clock) (w : World n) :
    edits (entries n*k) (realize n k x) (realize n k y) w =
      ((y w.1.val - x w.1.val).natAbs:ℝ) := by
  simp only [edits,realize,mul_add,difference hk,abscast,Int.cast_sub]
  rcases w with ⟨l,a,t⟩
  by_cases hl : l = 0
  · subst l
    cases a <;> simp [stock,sub_sub_sub_cancel_left]
  cases a <;> simp [stock,hl,abs_sub_comm]

theorem isometry (n : ℕ) (hk : 0 < k) (x y : Clock) :
    cost (entries n*k) (realize n k x) (realize n k y) = (6:ℝ) * distance₁ n x y := by
  rw [edits_sum,six]
  exact sum_congr rfl fun w _ => count_edit hk x y w

theorem Tick.edits (h : Tick n x y) (hk : 0 < k) :
    cost (entries n*k) (realize n k x) (realize n k y) = 6 := by
  rw [isometry n hk,h.unit]
  simp

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
