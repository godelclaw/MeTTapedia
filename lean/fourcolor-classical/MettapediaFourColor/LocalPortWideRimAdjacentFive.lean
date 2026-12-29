import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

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

namespace RimAdjacentFive

def frame : Plate where
  n := 10
  k := 12
  long := by decide
  row := ![[1, 4, 3, 21, 6, 5, 2],
           [0, 2, 8, 9, 4],
           [0, 5, 7, 8, 1],
           [0, 4, 12, 11, 10, 21],
           [0, 1, 9, 13, 12, 3],
           [0, 6, 18, 17, 7, 2],
           [0, 21, 20, 19, 18, 5],
           [2, 5, 17, 16, 15, 8],
           [1, 2, 7, 15, 9],
           [1, 8, 15, 14, 13, 4]]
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
  connectedVia frame (0 : Fin 10) (by decide +kernel) i j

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
  connectedVia frame.back (0 : Fin 10) (by decide +kernel) i j

def picks : List (Pick 12) :=
  [⟨0, [], [11]⟩, ⟨1, [0], []⟩, ⟨2, [0, 1], []⟩,
   ⟨4, [0, 1], [2, 3]⟩, ⟨5, [0, 2], [7, 8]⟩, ⟨8, [1, 2], [5]⟩,
   ⟨7, [2, 5, 8], [5, 6, 7]⟩, ⟨9, [1, 4, 8], [3, 4, 5]⟩, ⟨3, [0, 4], [0, 1, 2, 11]⟩,
   ⟨6, [0, 5], [8, 9, 10, 11]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 12-site boundary is checked with 3 passes.
theorem reach (w : Word 12) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 11 3) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 10), (1 : Fin 10), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end RimAdjacentFive
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
