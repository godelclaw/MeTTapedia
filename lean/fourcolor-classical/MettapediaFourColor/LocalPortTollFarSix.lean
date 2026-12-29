import MettapediaFourColor.LocalPortTollDisk

/-!
# A six-spoke fan with two pentagonal ends
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll.FarSix
open FourColor.Augment.Local.Port.Wheel.Parallel Plate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768
set_option Elab.async false

def frame : Plate where
  n := 7
  k := 12
  long := by decide
  row := ![[1,18,2,6,5,4,3],
           [18,0,3,8,7],
           [6,0,18,17,16],
           [8,1,0,4,10,9],
           [10,3,0,5,12,11],
           [12,4,0,6,14,13],
           [14,5,0,2,16,15]]
  positive := by decide +kernel

def order : List (Fin 7) := [0, 3, 4, 5, 6, 1, 2]

set_option maxHeartbeats 6000000 in
-- Check the two disk orientations and one comparison of boundary sets.
theorem repair : frame.Contract := by
  refine punctured frame (0 : Fin 7) (1 : Fin 7) order false
    (by decide +kernel) (by decide +kernel) (by unfold mirrors; decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  exact follow (k := 11) (frame.initial order (1 : Fin 7) false) (frame.steps [] order) 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FourColor.Augment.Local.Straight.Surround.Toll.FarSix
