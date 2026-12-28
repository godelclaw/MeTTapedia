import MettapediaFourColor.StraightBranchPairs

/-!
# Each heptagon carries at most ten
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

def weight (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  ∑ p ∈ G.neighborFinset h, net G h p

variable (ok : Clear R) {r : Fin 7 → W} (dh : G.degree h = 7)
include geo ok dh

theorem dense_row (row : RimAt R h r) (s : crowded (fun i => decide (G.degree (r i) = 5))) :
    weight G h ≤ 10 := by
  rw [weight, indexed7 row]
  simp only [crowded, decide_eq_true_eq, decide_eq_false_iff_not] at s
  rcases s with ⟨a, b, c, d⟩ | ⟨a, b, c, d, e, f, g⟩ | ⟨a, b, c, d, e, f, g⟩ |
    ⟨a, b, c, d, e, f, g⟩ | ⟨a, b, c, d, e, f, g⟩
  · exact (Hinge.four geo dh row ok.still a b c d).elim
  · exact vs_triple geo dh row ok a b c d e f g
  · exact vs_isolated geo dh row ok a b c d e f g
  · exact three_isolated geo dh row ok a b c d e f g
  exact two_isolated geo dh row a b c d e f g

theorem seven_weight : weight G h ≤ 10 := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh hp
  let b := fun i => decide (G.degree (r i) = 5)
  by_cases e : 10 < bound7 b
  · obtain ⟨j, hits⟩ := either_row b e
    exact dense_row geo ok dh (row.add j) hits
  rw [weight, indexed7 row]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    estimate geo dh (row.add i) ok.shape.clean ok.still.quiet).trans (not_lt.mp e)

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
