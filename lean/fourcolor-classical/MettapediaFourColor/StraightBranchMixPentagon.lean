import MettapediaFourColor.StraightBranchMixAngle

/-!
# The two kinds of transfers use at most six units at a marked pentagon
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

namespace Mix
open Port.Height.Flood

open Port.Wheel Parallel Ternary EvenWheelBoundaryReading
variable (d : G.Dart) (num : G.degree d.fst = 0 + 5)
local notation "Z" => (fun i : Index 0 => places R d i)
local notation "K" => (fun i : Index 0 => key G (Z i))

include geo num
omit [Fintype W] in
theorem measure [Finite W] : dues G d.fst ≤ expense K := by
  let _ := Fintype.ofFinite W
  have adj (j : Index 0) : G.Adj d.fst (Z j) := petal_adjacent R d _
  rw [dues, around_sum d num geo.cyclic, expense]
  apply Finset.sum_le_sum
  intro i _
  have lt := (places_adj geo d num (i-1)).symm
  have le := (places_ne geo d num (i-1)).symm
  rw [sub_add_cancel] at lt le
  exact readAngle geo (adj (i+1)) (adj _) (places_adj geo d num i).symm
    (adj _) (places_adj geo d num (i+1)) (places_ne geo d num i)
    (adj _) lt le (adj _) (places_adj geo d num (i+1+1)) (places_ne geo d num (i+1))

omit [Fintype W] in
theorem compare_triangle [Finite W] (tri : Triangle G d.fst) (tall : Tall G d.fst) :
    intake K ≤ sent G d.fst := by
  let _ := Fintype.ofFinite W
  have adj (j : Index 0) : G.Adj d.fst (Z j) := petal_adjacent R d _
  rw [sent, around_sum d num geo.cyclic, intake]
  apply Finset.sum_le_sum
  intro i _
  exact readFee geo num tall tri (adj (i+1)) (adj _) (places_adj geo d num i).symm
    (adj _) (places_adj geo d num (i+1)) (places_ne geo d num i)

omit num in
theorem mixed (guard : Guards R) (dp : G.degree p = 5) :
    dues G p ≤ 4 ∧
    (Triangle G p → Tall G p → 12 + dues G p ≤ sent G p + 6) := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let d : G.Dart := ⟨(p,x),e⟩
  have z : G.degree d.fst = 0 + 5 := dp
  let word := fun i : Index 0 => key G (places R d i)
  have ok : admissible (fun i => decide (word i = 0)) := by
    simpa only [word, admissible, decide_eq_true_eq, zero] using Relief.crown geo d z guard.shut
  have a := measure geo d z
  have b := pentagon word ok
  refine ⟨a.trans b.1, fun tri tall => ?_⟩
  have c := compare_triangle geo d z tri tall
  exact (Nat.add_le_add_left a 12).trans (b.2.trans (Nat.add_le_add_right c 6))

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
