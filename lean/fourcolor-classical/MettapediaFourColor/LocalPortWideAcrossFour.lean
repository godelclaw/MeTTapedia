import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# Across two octagons toward the quartet
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace AcrossFour

def frame : Plate where
  n := 10
  k := 12
  long := by decide
  row := ![[1, 21, 6, 5, 7, 4, 3, 2],
           [0, 2, 11, 10, 21],
           [0, 3, 12, 11, 1],
           [0, 4, 13, 12, 2],
           [0, 7, 8, 13, 3],
           [0, 6, 19, 18, 7],
           [0, 21, 20, 19, 5],
           [0, 5, 18, 17, 16, 9, 8, 4],
           [4, 7, 9, 14, 13],
           [7, 16, 15, 14, 8]]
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
  [⟨0, [], [11]⟩, ⟨7, [0], [6, 7, 8]⟩, ⟨4, [0, 7], [3]⟩,
   ⟨3, [0, 4], [2, 3]⟩, ⟨2, [0, 3], [1, 2]⟩, ⟨5, [0, 7], [8, 9]⟩,
   ⟨8, [4, 7], [3, 4]⟩, ⟨1, [0, 2], [0, 1, 11]⟩, ⟨6, [0, 5], [9, 10, 11]⟩,
   ⟨9, [7, 8], [4, 5, 6]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 12-site boundary is checked with 2 passes.
theorem reach (w : Word 12) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 11 2) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 10), (1 : Fin 10), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end AcrossFour
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
