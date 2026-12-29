import MettapediaFourColor.LocalPortTollDisk

/-!
# A five in the middle of a five-spoke fan
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll.InnerFive
open FourColor.Augment.Local.Port.Wheel.Parallel Plate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768
set_option Elab.async false

def frame : Plate where
  n := 6
  k := 10
  long := by decide
  row := ![[1,15,14,3,5,2,4],
           [15,0,4,7,6],
           [4,0,5,10,9],
           [5,0,14,13,12],
           [7,1,0,2,9,8],
           [10,2,0,3,12,11]]
  positive := by decide +kernel

def order : List (Fin 6) := [0, 2, 4, 5, 1, 3]

set_option maxHeartbeats 6000000 in
-- Check the two disk orientations and one comparison of boundary sets.
theorem repair : frame.Contract := by
  refine punctured frame (0 : Fin 6) (2 : Fin 6) order true
    (by decide +kernel) (by decide +kernel) (by unfold mirrors; decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  exact follow (k := 9) (frame.initial order (2 : Fin 6) true) (frame.steps [] order) 5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourColor.Augment.Local.Straight.Surround.Toll.InnerFive
