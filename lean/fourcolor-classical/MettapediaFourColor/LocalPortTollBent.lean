import MettapediaFourColor.LocalPortTollDisk

/-!
# One pentagonal end carried around a bend
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll.Bent
open FourColor.Augment.Local.Port.Wheel.Parallel Plate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768
set_option Elab.async false

def frame : Plate where
  n := 7
  k := 11
  long := by decide
  row := ![[3,2,5,1,12,11,4],
           [12,0,5,14,13],
           [5,0,3,17,16],
           [0,4,6,7,17,2],
           [6,3,0,11,10,9],
           [14,1,0,2,16,15],
           [7,3,4,9,8]]
  positive := by decide +kernel

def order : List (Fin 7) := [0, 3, 2, 4, 5, 1, 6]

set_option maxHeartbeats 6000000 in
-- Check the two disk orientations and one comparison of boundary sets.
theorem repair : frame.Contract := by
  refine punctured frame (0 : Fin 7) (2 : Fin 7) order true
    (by decide +kernel) (by decide +kernel) (by unfold mirrors; decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  exact follow (k := 10) (frame.initial order (2 : Fin 7) true) (frame.steps [] order) 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourColor.Augment.Local.Straight.Surround.Toll.Bent
