import MettapediaFourColor.StraightPoleHingePairs

/-!
# Ten units per heptagon

The local ceiling works except on the four crowded arrangements.
For those the same embedded exchange supplies the missing inequality,
including its mirror when the two directed tips point backwards.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

def load (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  ∑ p ∈ G.neighborFinset h, slot G h p

variable (still : Still R) {r : Fin 7 → W} (dh : G.degree h = 7)
include geo still dh

theorem packed (row : RimAt R h r) (s : crowded (fun i => decide (G.degree (r i) = 5))) :
    load G h ≤ 10 := by
  rw [load, indexed row]
  simp only [crowded, decide_eq_true_eq, decide_eq_false_iff_not] at s
  rcases s with ⟨a, b, c, d⟩ | ⟨a, b, c, d, e, f, g⟩ | ⟨a, b, c, d, e, f, g⟩ |
    ⟨a, b, c, d, e, f, g⟩ | ⟨a, b, c, d, e, f, g⟩
  · exact (Hinge.four geo dh row still a b c d).elim
  · exact facing_three geo dh row still a b c d e f g
  · exact facing_two geo dh row still a b c d e f g
  · exact Hinge.three_only geo dh row still a b c d e f g
  exact two_only geo dh row a b c d e f g

theorem seven_load : load G h ≤ 10 := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh hp
  let b := fun i => decide (G.degree (r i) = 5)
  by_cases e : 10 < ceiling b
  · obtain ⟨j, hits⟩ := profiles b e
    exact packed geo still dh (row.add j) hits
  rw [load, indexed row]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    upper geo dh (row.add i) still.quiet).trans (not_lt.mp e)

end
end FourColor.Augment.Local.Straight.Surround.Hinge
