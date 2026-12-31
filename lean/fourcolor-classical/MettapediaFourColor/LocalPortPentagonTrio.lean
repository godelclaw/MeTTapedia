import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateFree

/-!
# A triangle of fives with two sevens on the outer hexagon
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace PentagonTrio

def frame : Plate where
  n := 9
  k := 11
  long := by decide
  row := ![[1, 8, 7, 6, 2],
           [0, 2, 4, 3, 8],
           [0, 6, 5, 4, 1],
           [1, 4, 11, 10, 9, 8],
           [1, 2, 5, 12, 11, 3],
           [2, 6, 14, 13, 12, 4],
           [0, 7, 16, 15, 14, 5, 2],
           [0, 8, 18, 17, 16, 6],
           [0, 1, 3, 9, 19, 18, 7]]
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
  connectedVia frame (0 : Fin 9) (by decide +kernel) i j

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
  connectedVia frame.back (0 : Fin 9) (by decide +kernel) i j

def picks : List (Pick 11) :=
  [⟨6, [], [5, 6, 7]⟩, ⟨0, [6], []⟩, ⟨2, [0, 6], []⟩,
   ⟨1, [0, 2], []⟩, ⟨8, [0, 1], [0, 9, 10]⟩, ⟨7, [0, 6, 8], [7, 8, 9]⟩,
   ⟨5, [2, 6], [3, 4, 5]⟩, ⟨4, [1, 2, 5], [2, 3]⟩, ⟨3, [1, 4, 8], [0, 1, 2]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The sweep on 11 sites uses 2 passes over the three splits.
theorem reach (w : Word 11) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 10 2) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (6 : Fin 9), (0 : Fin 9), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

theorem free : frame.Free :=
  ⟨contract, by unfold Height.Flood.twoInside; decide +kernel,
    by unfold Height.Flood.twoInside; decide +kernel,
    ⟨(0 : Fin 9)⟩, picks, cover, reach⟩

end PentagonTrio
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
