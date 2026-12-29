import MettapediaFourColor.StraightBranchAxisLayouts
import MettapediaFourColor.StraightBranchAxisReadSeven

/-!
# The two singletons beside a pair on a seven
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

variable (still : Still R) (no : ¬Supplies R)
include geo still no

set_option maxHeartbeats 1400000 in
-- 5.5.55. in cyclic order. A dot denotes any non-pentagon.
theorem twoSingles7 {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) ≠ 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) ≠ 5)
    (v4 : G.degree (r 4) = 5) (v5 : G.degree (r 5) = 5)
    (v6 : G.degree (r 6) ≠ 5) :
    weight G h ≤ 4 + debit G h := by
  have reserve : 0 ≤ debit G h := debit_pos
  have pay0 := feeAt_spec (G := G) (p := r 0)
  have free0 : Triangle G (r 0) ↔ Bump G (r 0) (r 6) ∧ Bump G (r 0) (r 1) :=
    two_arms geo v0 (by omega : 6 ≤ G.degree h) (row.order 6) (row.order 0) v6 v1
  have pay2 := feeAt_spec (G := G) (p := r 2)
  have free2 : Triangle G (r 2) ↔ Bump G (r 2) (r 1) ∧ Bump G (r 2) (r 3) :=
    two_arms geo v2 (by omega : 6 ≤ G.degree h) (row.order 1) (row.order 2) v1 v3
  have gap1 := sevenFree (G.degree (r 1)) (decide (Triangle G (r 0)))
    (decide (Triangle G (r 2))) (decide (Bump G (r 0) (r 1))) (decide (Bump G (r 2) (r 1)))
  dsimp only at gap1
  simp only [decide_eq_true_eq] at gap1
  have stop3 : G.degree (r 3) = 7 →
      ¬ Bump G (r 4) (r 3) ∧ ¬ Bump G (r 2) (r 3) := by
    intro b
    have d := depart geo dh (row.add 3) still.quiet v3 v2 v4 (.inr v5)
    exact ⟨fun m => d.2.1 ⟨b, m⟩, fun m => d.1 ⟨b, m⟩⟩
  have gap3 := sevenEnd (G.degree (r 3)) (decide (Triangle G (r 4)))
    (decide (Triangle G (r 2))) (decide (Bump G (r 4) (r 3))) (decide (Bump G (r 2) (r 3)))
  dsimp only at gap3
  simp only [decide_eq_true_eq] at gap3
  specialize gap3 stop3 (fun z => (free2.mp z).2)
  rw [exchange] at gap3
  have stop6 : G.degree (r 6) = 7 →
      ¬ Bump G (r 5) (r 6) ∧ ¬ Bump G (r 0) (r 6) := by
    intro b
    have d := depart geo dh (row.add 6) still.quiet v6 v5 v0 (.inl v4)
    exact ⟨fun m => d.1 ⟨b, m⟩, fun m => d.2.1 ⟨b, m⟩⟩
  have gap6 := sevenEnd (G.degree (r 6)) (decide (Triangle G (r 5)))
    (decide (Triangle G (r 0))) (decide (Bump G (r 5) (r 6))) (decide (Bump G (r 0) (r 6)))
  dsimp only at gap6
  simp only [decide_eq_true_eq] at gap6
  specialize gap6 stop6 (fun z => (free0.mp z).1)
  have mark4 : Triangle G (r 4) ↔ Bump G (r 4) (r 5) :=
    (beside (reflect_geo geo) (band_small geo still.guards v4) v4
      (by omega : 6 ≤ G.degree h) ((backRow row 4).order 6) ((backRow row 4).order 0) v5 v3).1
  have mark5 : Triangle G (r 5) ↔ Bump G (r 5) (r 4) :=
    (beside geo (band_small geo still.guards v5) v5
      (by omega : 6 ≤ G.degree h) (row.order 4) (row.order 5) v4 v6).1
  have same : Triangle G (r 4) ↔ Triangle G (r 5) :=
    ⟨fun t => mark5.mpr (swap_bump (mark4.mp t)), fun t => mark4.mpr (swap_bump (mark5.mp t))⟩
  have clear (hit : Triangle G (r 4)) (d : G.degree (r 1) = 7) :
      ¬ Bump G (r 0) (r 1) ∧ ¬ Bump G (r 2) (r 1) :=
    ⟨blockTine geo dh row (Wide.sides no).1 v0 v2 v4 v5 d (mark4.mp hit),
      blockTine (reflect_geo geo) dh (backRow row 2) (Wide.sides no).2 v2 v0 v5 v4 d
        (swap_bump (mark4.mp hit))⟩
  rw [view7 geo dh row]
  simp only [slot, v0, v1, v2, v3, v4, v5, v6,
    and_self, ↓reduceIte, stage, decide_true, decide_false]
  grind only

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
