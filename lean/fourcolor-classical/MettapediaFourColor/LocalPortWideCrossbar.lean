import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# One arm on a seven and two on the next eight
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace Crossbar

def frame : Plate where
  n := 9
  k := 13
  long := by decide
  row := ![[1, 21, 20, 3, 5, 2, 4],
           [0, 4, 6, 9, 21],
           [0, 5, 7, 13, 4],
           [0, 20, 19, 8, 5],
           [0, 2, 13, 12, 11, 6, 1],
           [0, 3, 8, 17, 16, 15, 7, 2],
           [1, 4, 11, 10, 9],
           [2, 5, 15, 14, 13],
           [3, 19, 18, 17, 5]]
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

def picks : List (Pick 13) :=
  [⟨0, [], [11, 12]⟩, ⟨5, [0], [6, 7, 8]⟩, ⟨2, [0, 5], [4]⟩,
   ⟨4, [0, 2], [2, 3, 4]⟩, ⟨1, [0, 4], [0, 12]⟩, ⟨3, [0, 5], [10, 11]⟩,
   ⟨6, [1, 4], [0, 1, 2]⟩, ⟨7, [2, 5], [4, 5, 6]⟩, ⟨8, [3, 5], [8, 9, 10]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 13-site boundary is checked with 7 passes.
theorem reach (w : Word 13) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 12 7) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 9), (1 : Fin 9), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end Crossbar
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
