import MettapediaFourColor.LocalPortTollDisk

/-!
# A six in the middle of a five-spoke fan
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll.InnerSix
open FourColor.Augment.Local.Port.Wheel.Parallel Plate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768
set_option Elab.async false

def frame : Plate where
  n := 6
  k := 11
  long := by decide
  row := ![[1,16,15,2,5,4,3],
           [16,0,3,7,6],
           [5,0,15,14,13],
           [7,1,0,4,9,8],
           [9,3,0,5,11,10],
           [11,4,0,2,13,12]]
  positive := by decide +kernel

def order : List (Fin 6) := [0, 3, 4, 5, 1, 2]

set_option maxHeartbeats 6000000 in
-- Check the two disk orientations and one comparison of boundary sets.
theorem repair : frame.Contract := by
  refine punctured frame (0 : Fin 6) (4 : Fin 6) order true
    (by decide +kernel) (by decide +kernel) (by unfold mirrors; decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  exact follow (k := 10) (frame.initial order (4 : Fin 6) true) (frame.steps [] order) 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourColor.Augment.Local.Straight.Surround.Toll.InnerSix
