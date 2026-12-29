import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# A six between four and two fives
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace SeamEight

def frame : Plate where
  n := 8
  k := 10
  long := by decide
  row := ![[1, 17, 6, 5, 7, 4, 3, 2],
           [0, 2, 9, 8, 17],
           [0, 3, 10, 9, 1],
           [0, 4, 11, 10, 2],
           [0, 7, 12, 11, 3],
           [0, 6, 15, 14, 7],
           [0, 17, 16, 15, 5],
           [0, 5, 14, 13, 12, 4]]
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

def picks : List (Pick 10) :=
  [⟨0, [], [9]⟩, ⟨2, [0], [1, 2]⟩, ⟨3, [0, 2], [2, 3]⟩,
   ⟨4, [0, 3], [3, 4]⟩, ⟨7, [0, 4], [4, 5, 6]⟩, ⟨5, [0, 7], [6, 7]⟩,
   ⟨1, [0, 2], [0, 1, 9]⟩, ⟨6, [0, 5], [7, 8, 9]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 10-site boundary is checked with 2 passes.
theorem reach (w : Word 10) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 9 2) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 8), (1 : Fin 8), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end SeamEight
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
