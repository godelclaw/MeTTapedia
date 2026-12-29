import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# A private five between sixes on a seven
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace RimApartSixFive

def frame : Plate where
  n := 9
  k := 12
  long := by decide
  row := ![[1, 20, 6, 5, 2, 4, 3],
           [0, 3, 10, 9, 20],
           [0, 5, 7, 8, 4],
           [0, 4, 12, 11, 10, 1],
           [0, 2, 8, 13, 12, 3],
           [0, 6, 17, 16, 7, 2],
           [0, 20, 19, 18, 17, 5],
           [2, 5, 16, 15, 8],
           [2, 7, 15, 14, 13, 4]]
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

def picks : List (Pick 12) :=
  [⟨0, [], [11]⟩, ⟨2, [0], []⟩, ⟨4, [0, 2], [3, 4]⟩,
   ⟨5, [0, 2], [7, 8]⟩, ⟨3, [0, 4], [1, 2, 3]⟩, ⟨7, [2, 5], [6, 7]⟩,
   ⟨8, [2, 4, 7], [4, 5, 6]⟩, ⟨1, [0, 3], [0, 1, 11]⟩, ⟨6, [0, 5], [8, 9, 10, 11]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 12-site boundary is checked with 4 passes.
theorem reach (w : Word 12) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 11 4) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 9), (1 : Fin 9), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end RimApartSixFive
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
