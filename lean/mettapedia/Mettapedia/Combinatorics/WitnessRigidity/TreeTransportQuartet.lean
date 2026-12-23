import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportValue

/-!
# Two equally likely alternatives on each side

The optimal price is half the cheaper pairing, even when some labels
coincide. For two tree prices the saving is an exact four-point defect.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem pair_mean (x u : X) (f : X → ℝ) :
    mean (pair x u) f = (f x + f u) / 2 := by
  simp [pair,atom,mean,add_mul,sum_add_distrib,ite_mul]
  ring

theorem pair_lower {x u : X} {y v : Y} {d : X → Y → ℝ}
    (h : d x y + d u v ≤ d x v + d u y) {π : X × Y → ℝ}
    (hj : Joint (pair x u) (pair y v) π) :
    (d x y + d u v)/2 ≤ cost π d := by
  let f := fun z => d z y
  let g := fun w => if w = y then 0 else d u w - d u y
  have hh : mean π ((fun z => f z.1) + (fun z => g z.2)) ≤ cost π d := by
    apply sum_le_sum
    rintro ⟨z,w⟩ _
    rcases (hj.nn (z,w)).eq_or_lt with he|hp
    · simp [← he]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hz := pair_pos.mp (hp.trans_le (hj.le_row z w))
    have hw := pair_pos.mp (hp.trans_le (hj.le_col z w))
    rcases hw with rfl|rfl
    · simp [g,f]
    by_cases hw : w = y
    · simp [hw,f,g]
    simp only [Pi.add_apply,Function.uncurry,f,g,ite_eq_right hw]
    rcases hz with rfl|rfl <;> linarith
  rw [mean_add,hj.left,hj.right,pair_mean,pair_mean] at hh
  have he : g v = d u v - d u y := by unfold g; split <;> simp_all
  rw [he,show g y = 0 by simp [g]] at hh
  unfold f at hh
  linarith

theorem value_pair (x u : X) (y v : Y) (d : X → Y → ℝ) :
    value (pair x u) (pair y v) d = min (d x y + d u v) (d x v + d u y) / 2 := by
  have hp := pair_law x u
  have hq := pair_law y v
  obtain ⟨π,hj,he⟩ := attained hp hq d
  have comm : pair y v = pair v y := add_comm _ _
  rcases le_total (d x y + d u v) (d x v + d u y) with h|h
  · rw [min_eq_left h]
    refine le_antisymm ?_ (he ▸ pair_lower h hj)
    exact (value_le hp hq (pair_joint x u y v) d).trans (pair_mean _ _ (Function.uncurry d)).le
  rw [min_eq_right h,comm]
  rw [comm] at hj he
  refine le_antisymm ?_ (he ▸ pair_lower h hj)
  exact (value_le hp (pair_law v y) (pair_joint x u v y) d).trans
    (pair_mean _ _ (Function.uncurry d)).le

theorem pair_saving {x u : X} {y v : Y} {d e : X → Y → ℝ}
    (hd : Prefers d x y u v) (he : Prefers e x v u y) :
    value (pair x u) (pair y v) (d + e) -
      value (pair x u) (pair y v) d - value (pair x u) (pair y v) e =
    min (d x v + d u y - (d x y + d u v)) (e x y + e u v - (e x v + e u y)) / 2 := by
  rw [value_pair,value_pair,value_pair,min_eq_left (le_of_lt hd),min_eq_right (le_of_lt he)]
  simp only [Pi.add_apply]
  by_cases h : d x v + d u y - (d x y + d u v) ≤ e x y + e u v - (e x v + e u y)
  · rw [min_eq_left h, min_eq_right (by linarith)]
    ring
  rw [min_eq_right (le_of_not_ge h), min_eq_left (by linarith)]
  ring


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
