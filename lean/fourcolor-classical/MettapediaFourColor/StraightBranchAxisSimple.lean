import MettapediaFourColor.StraightBranchAxisLayouts

/-!
# One or two runs with no neighbouring singletons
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

namespace Axis
open Port.Height.Flood

variable (still : Still R)
include geo still

-- 55.55.. in cyclic order. A dot denotes any non-pentagon.
theorem twoTwo7 {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) ≠ 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) ≠ 5)
    (v6 : G.degree (r 6) ≠ 5) :
    weight G h ≤ 4 + debit G h := by
  have reserve : 0 ≤ debit G h := debit_pos
  have stop2 : G.degree (r 2) = 7 →
      ¬ Bump G (r 1) (r 2) ∧ ¬ Bump G (r 3) (r 2) := by
    intro b
    have d := depart geo dh (row.add 2) still.quiet v2 v1 v3 (.inl v0)
    exact ⟨fun m => d.1 ⟨b, m⟩, fun m => d.2.1 ⟨b, m⟩⟩
  have gap2 := sevenRuns (G.degree (r 2)) (decide (Triangle G (r 1)))
    (decide (Triangle G (r 3))) (decide (Bump G (r 1) (r 2))) (decide (Bump G (r 3) (r 2)))
  dsimp only at gap2
  simp only [decide_eq_true_eq] at gap2
  specialize gap2 stop2
  rw [view7 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6,
    and_self, and_false, false_and, ↓reduceIte, stage, decide_true]
  grind only

-- 55.5... in cyclic order. A dot denotes any non-pentagon.
theorem twoOne7 {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) ≠ 5) (v3 : G.degree (r 3) = 5)
    (v4 : G.degree (r 4) ≠ 5) (v5 : G.degree (r 5) ≠ 5)
    (v6 : G.degree (r 6) ≠ 5) :
    weight G h ≤ 4 + debit G h := by
  have reserve : 0 ≤ debit G h := debit_pos
  have pay3 := feeAt_spec (G := G) (p := r 3)
  have free3 : Triangle G (r 3) ↔ Bump G (r 3) (r 2) ∧ Bump G (r 3) (r 4) :=
    two_arms geo v3 (by omega : 6 ≤ G.degree h) (row.order 2) (row.order 3) v2 v4
  have stop2 : G.degree (r 2) = 7 →
      ¬ Bump G (r 1) (r 2) ∧ ¬ Bump G (r 3) (r 2) := by
    intro b
    have d := depart geo dh (row.add 2) still.quiet v2 v1 v3 (.inl v0)
    exact ⟨fun m => d.1 ⟨b, m⟩, fun m => d.2.1 ⟨b, m⟩⟩
  have gap2 := sevenEnd (G.degree (r 2)) (decide (Triangle G (r 1)))
    (decide (Triangle G (r 3))) (decide (Bump G (r 1) (r 2))) (decide (Bump G (r 3) (r 2)))
  dsimp only at gap2
  simp only [decide_eq_true_eq] at gap2
  specialize gap2 stop2 (fun z => (free3.mp z).1)
  rw [view7 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6,
    and_self, and_false, false_and, ↓reduceIte, stage, decide_true, decide_false]
  grind only

-- 55...5. in cyclic order. A dot denotes any non-pentagon.
theorem oneTwo7 {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) ≠ 5) (v3 : G.degree (r 3) ≠ 5)
    (v4 : G.degree (r 4) ≠ 5) (v5 : G.degree (r 5) = 5)
    (v6 : G.degree (r 6) ≠ 5) :
    weight G h ≤ 4 + debit G h := by
  have reserve : 0 ≤ debit G h := debit_pos
  have pay5 := feeAt_spec (G := G) (p := r 5)
  have free5 : Triangle G (r 5) ↔ Bump G (r 5) (r 4) ∧ Bump G (r 5) (r 6) :=
    two_arms geo v5 (by omega : 6 ≤ G.degree h) (row.order 4) (row.order 5) v4 v6
  have stop6 : G.degree (r 6) = 7 →
      ¬ Bump G (r 0) (r 6) ∧ ¬ Bump G (r 5) (r 6) := by
    intro b
    have d := depart geo dh (row.add 6) still.quiet v6 v5 v0 (.inr v1)
    exact ⟨fun m => d.2.1 ⟨b, m⟩, fun m => d.1 ⟨b, m⟩⟩
  have gap6 := sevenEnd (G.degree (r 6)) (decide (Triangle G (r 0)))
    (decide (Triangle G (r 5))) (decide (Bump G (r 0) (r 6))) (decide (Bump G (r 5) (r 6)))
  dsimp only at gap6
  simp only [decide_eq_true_eq] at gap6
  specialize gap6 stop6 (fun z => (free5.mp z).2)
  rw [exchange] at gap6
  rw [view7 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6,
    and_self, and_false, false_and, ↓reduceIte, stage, decide_true, decide_false]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
