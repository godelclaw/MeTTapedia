import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateFree
import MettapediaFourColor.LocalPortSingleSide

/-!
# Two opposite pairs with an extra pentagon on each
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace DoubleCrown

def frame : Plate where
  n := 7
  k := 8
  long := by decide
  row := ![[1, 7, 4, 3, 11, 2],
           [0, 2, 5, 8, 7],
           [0, 11, 10, 5, 1],
           [0, 4, 6, 12, 11],
           [0, 7, 14, 6, 3],
           [1, 2, 10, 9, 8],
           [3, 4, 14, 13, 12]]
  positive := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Disjointness by short paths and pentagon obstructions.
theorem room : frame.Boundary where
  order := by decide +kernel
  complete := by decide +kernel
  distinct := by decide +kernel
  outer := by decide +kernel
  directed := by decide +kernel

theorem connected (i j : frame.Cell) :
    Relation.ReflTransGen (fun c d => frame.AtCell c (frame.base d)) i j :=
  connectedVia frame (0 : Fin 7) (by decide +kernel) i j

theorem inside : Height.Flood.twoInside frame := by
  unfold Height.Flood.twoInside
  decide +kernel

def picks : List (Pick 8) :=
  [⟨1, [], [0, 1]⟩, ⟨0, [1], [0, 4]⟩, ⟨2, [0, 1], [3, 4]⟩,
   ⟨5, [1, 2], [1, 2, 3]⟩, ⟨3, [0], [4, 5]⟩, ⟨4, [0, 3], [0, 7]⟩,
   ⟨6, [3, 4], [5, 6, 7]⟩]

theorem cover : frame.Covers picks := by decide +kernel

/-- Alternate between opposite gaps while cycling through
three splits, starting with the second split at gap four. -/
def passes := (List.replicate 5 [12,16,4,8,20,0]).flatten

set_option maxHeartbeats 20000000 in
-- Five complete passes, six requests per pass.
theorem reach (w : Word 8) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Ternary.route (Ternary.SingleSide.sweep_sound passes
    (Pick.sound picks (by decide +kernel))) (by decide +kernel) w ok

end DoubleCrown
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
