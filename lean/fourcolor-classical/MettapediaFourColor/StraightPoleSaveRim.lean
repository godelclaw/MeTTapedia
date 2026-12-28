import MettapediaFourColor.StraightPoleNineWindow
import MettapediaFourColor.StraightPoleTouchMargin
import MettapediaFourColor.StraightPoleSolo

/-!
# Every large rim leaves at least thirty-one units unless it repairs
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

include geo in
theorem save_rim (cov : Covered G) (guard : Protected G) (high : 7 ≤ G.degree v)
    (bad : ¬FitsRim R v) : 31 ≤ saved G v := by
  by_contra! h
  have cheap : saved G v ≤ 30 := by omega
  have lone : ¬Touch G v := by
    rintro ⟨x,e,big⟩
    let d : G.Dart := ⟨(v,x),e⟩
    let n := G.degree v - 5
    have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
    have w := rim_windows geo cov guard d deg high
    have s := touch_margin geo d deg high w (0-1-1) (by
      rw [sub_add_cancel,sub_add_cancel]
      exact big)
    change 10 * (n + 5) + 30 ≤ 3 * saved G v at s
    unfold n at s
    omega
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let low {n : ℕ} (i : Index n) : G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6 := by
    have t : G.degree (petal R d i) ≤ 6 :=
      le_of_not_gt (fun k => lone ⟨_,petal_adjacent R d _,k⟩)
    have m := geo.minimum_degree (petal R d i)
    omega
  let n := G.degree v - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
  have w := rim_windows geo cov guard d deg high
  have read : saved G v = ∑ i : Index n, save G (petal R d i) :=
    sum_petals (R := R) d deg geo.cyclic _
  obtain ⟨a,b⟩ := w.totals
  rw [← read] at a b
  have few : G.degree v = 7 ∨ G.degree v = 8 ∨ G.degree v = 9 := by unfold n at a; omega
  rcases few with seven | eight | nine
  · have empty : (∑ i : Index n, pent G (petal R d i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have no : G.degree (petal R d i) ≠ 5 :=
        fun five => bad (single_seven seven lone (petal_adjacent R d i) five)
      simp [pent,no]
    rw [empty] at b
    omega
  · have many : 4 < ∑ i : Index n, pent G (petal R d i) := by
      have en : n = 3 := by unfold n; omega
      omega
    have width : n = 3 := by unfold n; omega
    rw [width] at many
    exact bad (eight_fit geo d eight low many)
  exact bad (nine_fit geo d nine low (rim_windows (n := 4) geo cov guard d nine high) cheap)

end
end FourColor.Augment.Local.Straight.Surround
