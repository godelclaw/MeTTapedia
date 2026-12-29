import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# Two tips on an eight facing a triple on a seven
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace Ladder

def frame : Plate where
  n := 8
  k := 11
  long := by decide
  row := ![[1, 18, 17, 4, 5, 3, 2],
           [0, 2, 9, 8, 18],
           [0, 3, 10, 9, 1],
           [0, 5, 6, 10, 2],
           [0, 17, 16, 7, 5],
           [0, 4, 7, 14, 13, 12, 6, 3],
           [3, 5, 12, 11, 10],
           [4, 16, 15, 14, 5]]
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
  [⟨0, [], [9, 10]⟩, ⟨5, [0], [4, 5, 6]⟩, ⟨3, [0, 5], [2]⟩,
   ⟨2, [0, 3], [1, 2]⟩, ⟨4, [0, 5], [8, 9]⟩, ⟨1, [0, 2], [0, 1, 10]⟩,
   ⟨6, [3, 5], [2, 3, 4]⟩, ⟨7, [4, 5], [6, 7, 8]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 11-site boundary is checked with 3 passes.
theorem reach (w : Word 11) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 10 3) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 8), (1 : Fin 8), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end Ladder
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
