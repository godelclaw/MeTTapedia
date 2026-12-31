import MettapediaFourColor.AngleCircleCheck
import MettapediaFourColor.AngleCircleFive
import MettapediaFourColor.AngleCircleSix
import MettapediaFourColor.AngleCircleMid
import MettapediaFourColor.AngleCircleHigh

/-!
# The local palette exists
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

theorem all_solved : (allLabels first).all judge := by
  refine List.all_eq_true.mpr ?_
  intro a ha
  obtain ⟨n,hn,slot⟩ := List.mem_flatMap.mp ha
  have every : evaluate n (roots n) := by
    have := List.mem_range.mp hn
    interval_cases n
    · exact degreeFive.proof
    · exact degreeSix.proof
    · exact degreeSeven
    · exact degreeEight
    · exact degreeNine
    · exact degreeTen
  exact List.all_eq_true.mp every _ slot

/-- Ten initial filters, one expansion, nineteen more filters.
The final neighbourhood only reads the bit on each shared edge.
No further pruning of expanded neighbourhoods is needed. -/
theorem endgame : Endgame :=
  finish (B := second) (V := indexBook) (p := proposed) first_ok all_solved

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
