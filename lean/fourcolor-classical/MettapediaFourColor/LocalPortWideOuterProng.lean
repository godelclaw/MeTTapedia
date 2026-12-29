import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# The singleton opposite a triangle on an eight
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace OuterProng

def frame : Plate where
  n := 9
  k := 12
  long := by decide
  row := ![[1, 20, 5, 7, 4, 3, 12, 2],
           [0, 2, 6, 9, 20],
           [0, 12, 11, 6, 1],
           [0, 4, 14, 13, 12],
           [0, 7, 15, 14, 3],
           [0, 20, 19, 8, 7],
           [1, 2, 11, 10, 9],
           [0, 5, 8, 17, 16, 15, 4],
           [5, 19, 18, 17, 7]]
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
  [⟨0, [], [3, 11]⟩, ⟨7, [0], [6, 7, 8]⟩, ⟨4, [0, 7], [5, 6]⟩,
   ⟨5, [0, 7], [10, 11]⟩, ⟨3, [0, 4], [3, 4, 5]⟩, ⟨8, [5, 7], [8, 9, 10]⟩,
   ⟨1, [0], [0, 11]⟩, ⟨2, [0, 1], [2, 3]⟩, ⟨6, [1, 2], [0, 1, 2]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 12-site boundary is checked with 7 passes.
theorem reach (w : Word 12) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 11 7) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 9), (1 : Fin 9), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end OuterProng
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
