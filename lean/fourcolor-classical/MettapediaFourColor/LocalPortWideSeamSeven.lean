import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# Two pairs and a turn across a seven
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace SeamSeven

def frame : Plate where
  n := 7
  k := 10
  long := by decide
  row := ![[1, 16, 15, 4, 3, 5, 2],
           [0, 2, 8, 7, 16],
           [0, 5, 9, 8, 1],
           [0, 4, 13, 6, 5],
           [0, 15, 14, 13, 3],
           [0, 3, 6, 11, 10, 9, 2],
           [3, 13, 12, 11, 5]]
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
  connectedVia frame.back (0 : Fin 7) (by decide +kernel) i j

def picks : List (Pick 10) :=
  [⟨0, [], [8, 9]⟩, ⟨3, [0], [6]⟩, ⟨5, [0, 3], [2, 3, 4]⟩,
   ⟨2, [0, 5], [1, 2]⟩, ⟨1, [0, 2], [0, 1, 9]⟩, ⟨4, [0, 3], [6, 7, 8]⟩,
   ⟨6, [3, 5], [4, 5, 6]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 10-site boundary is checked with 3 passes.
theorem reach (w : Word 10) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 9 3) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 7), (1 : Fin 7), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end SeamSeven
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
