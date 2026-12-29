import MettapediaFourColor.LocalPortTollDisk

/-!
# A six-spoke fan with a second interior five
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll.FarFive
open FourColor.Augment.Local.Port.Wheel.Parallel Plate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768
set_option Elab.async false

def frame : Plate where
  n := 7
  k := 11
  long := by decide
  row := ![[1,17,3,6,5,2,4],
           [17,0,4,8,7],
           [4,0,5,11,10],
           [6,0,17,16,15],
           [8,1,0,2,10,9],
           [11,2,0,6,13,12],
           [13,5,0,3,15,14]]
  positive := by decide +kernel

def order : List (Fin 7) := [0, 2, 4, 5, 6, 1, 3]

set_option maxHeartbeats 6000000 in
-- Check the two disk orientations and one comparison of boundary sets.
theorem repair : frame.Contract := by
  refine punctured frame (0 : Fin 7) (1 : Fin 7) order false
    (by decide +kernel) (by decide +kernel) (by unfold mirrors; decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  exact follow (k := 10) (frame.initial order (1 : Fin 7) false) (frame.steps [] order) 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourColor.Augment.Local.Straight.Surround.Toll.FarFive
