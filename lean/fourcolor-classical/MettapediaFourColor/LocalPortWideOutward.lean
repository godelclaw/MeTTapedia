import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# Two pairs pointing away from each other
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace Outward

def frame : Plate where
  n := 10
  k := 13
  long := by decide
  row := ![[1, 6, 5, 7, 4, 3, 13, 2],
           [0, 2, 11, 8, 6],
           [0, 13, 12, 11, 1],
           [0, 4, 15, 14, 13],
           [0, 7, 9, 15, 3],
           [0, 6, 20, 19, 7],
           [0, 1, 8, 22, 21, 20, 5],
           [0, 5, 19, 18, 17, 9, 4],
           [1, 11, 10, 22, 6],
           [4, 7, 17, 16, 15]]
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

def picks : List (Pick 13) :=
  [⟨0, [], [3]⟩, ⟨1, [0], [1]⟩, ⟨6, [0, 1], [10, 11, 12]⟩,
   ⟨5, [0, 6], [9, 10]⟩, ⟨7, [0, 5], [7, 8, 9]⟩, ⟨4, [0, 7], [5]⟩,
   ⟨2, [0, 1], [1, 2, 3]⟩, ⟨3, [0, 4], [3, 4, 5]⟩, ⟨8, [1, 6], [0, 1, 12]⟩,
   ⟨9, [4, 7], [5, 6, 7]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 13-site boundary is checked with 4 passes.
theorem reach (w : Word 13) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 12 4) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 10), (1 : Fin 10), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end Outward
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
