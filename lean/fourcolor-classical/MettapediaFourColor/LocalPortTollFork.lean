import MettapediaFourColor.LocalPortTollDisk

/-!
# A third pentagon across the central edge
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll.Fork
open FourColor.Augment.Local.Port.Wheel.Parallel Plate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768
set_option Elab.async false

def frame : Plate where
  n := 6
  k := 10
  long := by decide
  row := ![[3,2,13,12,11,1,4],
           [4,0,11,10,9],
           [13,0,3,15,14],
           [0,4,5,6,15,2],
           [5,3,0,1,9,8],
           [6,3,4,8,7]]
  positive := by decide +kernel

def order : List (Fin 6) := [0, 3, 4, 1, 2, 5]

set_option maxHeartbeats 6000000 in
-- Check the two disk orientations and one comparison of boundary sets.
theorem repair : frame.Contract := by
  refine punctured frame (0 : Fin 6) (1 : Fin 6) order false
    (by decide +kernel) (by decide +kernel) (by unfold mirrors; decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  exact follow (k := 9) (frame.initial order (1 : Fin 6) false) (frame.steps [] order) 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourColor.Augment.Local.Straight.Surround.Toll.Fork
