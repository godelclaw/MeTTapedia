import MettapediaFourColor.LocalPortTollDisk

/-!
# Three more sixes around the final spoke
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll.Wrap
open FourColor.Augment.Local.Port.Wheel.Parallel Plate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768
set_option Elab.async false

def frame : Plate where
  n := 8
  k := 12
  long := by decide
  row := ![[3,2,19,18,17,1,4],
           [4,0,17,16,15],
           [19,0,3,7,8],
           [0,4,5,6,7,2],
           [5,3,0,1,15,14],
           [6,3,4,14,13,12],
           [7,3,5,12,11,10],
           [8,2,3,6,10,9]]
  positive := by decide +kernel

def order : List (Fin 8) := [3, 0, 4, 2, 5, 6, 7, 1]

set_option maxHeartbeats 6000000 in
-- Check the two disk orientations and one comparison of boundary sets.
theorem repair : frame.Contract := by
  refine punctured frame (0 : Fin 8) (1 : Fin 8) order false
    (by decide +kernel) (by decide +kernel) (by unfold mirrors; decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  exact follow (k := 11) (frame.initial order (1 : Fin 8) false) (frame.steps [] order) 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourColor.Augment.Local.Straight.Surround.Toll.Wrap
