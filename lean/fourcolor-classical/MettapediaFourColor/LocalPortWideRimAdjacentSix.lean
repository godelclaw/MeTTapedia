import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateFree

/-!
# Two private neighbouring fives on a seven
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace RimAdjacentSix

def frame : Plate where
  n := 8
  k := 11
  long := by decide
  row := ![[1, 3, 8, 18, 17, 4, 2],
           [0, 2, 6, 7, 3],
           [0, 4, 5, 6, 1],
           [0, 1, 7, 10, 9, 8],
           [0, 17, 16, 15, 5, 2],
           [2, 4, 15, 14, 13, 6],
           [1, 2, 5, 13, 12, 7],
           [1, 6, 12, 11, 10, 3]]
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
  connectedVia frame (0 : Fin 8) (by decide +kernel) i j

theorem mirrors : frame.mirrors := by
  unfold Plate.mirrors
  decide +kernel

set_option maxHeartbeats 6000000 in
-- Read the same geometric paths in the reverse rotation.
theorem backRoom : frame.back.Boundary where
  order := by decide +kernel
  complete := by decide +kernel
  distinct := by decide +kernel
  outer := by decide +kernel
  directed := by decide +kernel

theorem backConnected (i j : frame.back.Cell) :
    Relation.ReflTransGen (fun c d => frame.back.AtCell c (frame.back.base d)) i j :=
  connectedVia frame.back (0 : Fin 8) (by decide +kernel) i j

def picks : List (Pick 11) :=
  [⟨0, [], [0, 9, 10]⟩, ⟨1, [0], []⟩, ⟨2, [0, 1], []⟩,
   ⟨3, [0, 1], [0, 1, 2]⟩, ⟨4, [0, 2], [7, 8, 9]⟩, ⟨6, [1, 2], [4, 5]⟩,
   ⟨5, [2, 4, 6], [5, 6, 7]⟩, ⟨7, [1, 3, 6], [2, 3, 4]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The sweep on 11 sites uses 3 passes over the three splits.
theorem reach (w : Word 11) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 10 3) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 8), (1 : Fin 8), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

theorem free : frame.Free :=
  ⟨contract, by unfold Height.Flood.twoInside; decide +kernel,
    by unfold Height.Flood.twoInside; decide +kernel,
    ⟨(0 : Fin 8)⟩, picks, cover, reach⟩

end RimAdjacentSix
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
