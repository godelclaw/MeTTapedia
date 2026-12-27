import MettapediaFourColor.LocalPortFixedSweep

/-!
# A heptagon with two consecutive pentagonal neighbours
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

def seven : Layout 2 12 := ⟨![1,1,2,2,2,2,2],![0,1,2,4,6,8,10]⟩

theorem seven_order : Row.Numbered seven := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

/-- Each request names a pairing and a gap in lexicographic order. -/
def schedule : List ℕ :=
  [23,35,8,4,32,16,20,28,1,6,30,18,13,26,33,0,22,35,
   3,15,5,10,29,23,7,19,0,35,31,17,21,9,14,26,1,23,
   35,4,28,0,33,18,6,23,35,8,16,30,3,21,0,26,23,35,
   10,14,29,5,33,18,8,35,23,2,26,10,16,31,7,35,23,0,
   14,35,10,23,16,1,24,25,1]

set_option maxRecDepth 16384 in
theorem seven_sweep : legal 11 &&& away 11 (sweep 11 (fitting seven) schedule) = 0 := by
  decide +kernel

theorem seven_repair : Row.Repair seven :=
  sweep_route (fitting_sound _) schedule seven_sweep

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
