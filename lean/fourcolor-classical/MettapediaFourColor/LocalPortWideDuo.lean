import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# Four and two with an arm on the shorter run
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace Duo

def frame : Plate where
  n := 9
  k := 11
  long := by decide
  row := ![[1, 19, 6, 5, 7, 4, 3, 2],
           [0, 2, 10, 9, 19],
           [0, 3, 11, 10, 1],
           [0, 4, 12, 11, 2],
           [0, 7, 13, 12, 3],
           [0, 6, 17, 8, 7],
           [0, 19, 18, 17, 5],
           [0, 5, 8, 15, 14, 13, 4],
           [5, 17, 16, 15, 7]]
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
  [⟨0, [], [10]⟩, ⟨5, [0], [8]⟩, ⟨7, [0, 5], [4, 5, 6]⟩,
   ⟨4, [0, 7], [3, 4]⟩, ⟨3, [0, 4], [2, 3]⟩, ⟨2, [0, 3], [1, 2]⟩,
   ⟨1, [0, 2], [0, 1, 10]⟩, ⟨6, [0, 5], [8, 9, 10]⟩, ⟨8, [5, 7], [6, 7, 8]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 11-site boundary is checked with 2 passes.
theorem reach (w : Word 11) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 10 2) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 9), (1 : Fin 9), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end Duo
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
