import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# Two turns across an eight next to a nine
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace SeamAcross

def frame : Plate where
  n := 11
  k := 13
  long := by decide
  row := ![[1, 23, 7, 6, 8, 5, 4, 3, 2],
           [0, 2, 12, 11, 23],
           [0, 3, 13, 12, 1],
           [0, 4, 14, 13, 2],
           [0, 5, 15, 14, 3],
           [0, 8, 9, 15, 4],
           [0, 7, 21, 10, 8],
           [0, 23, 22, 21, 6],
           [0, 6, 10, 19, 18, 17, 9, 5],
           [5, 8, 17, 16, 15],
           [6, 21, 20, 19, 8]]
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
  connectedVia frame (0 : Fin 11) (by decide +kernel) i j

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
  connectedVia frame.back (0 : Fin 11) (by decide +kernel) i j

def picks : List (Pick 13) :=
  [⟨0, [], [12]⟩, ⟨8, [0], [6, 7, 8]⟩, ⟨5, [0, 8], [4]⟩,
   ⟨6, [0, 8], [10]⟩, ⟨4, [0, 5], [3, 4]⟩, ⟨3, [0, 4], [2, 3]⟩,
   ⟨2, [0, 3], [1, 2]⟩, ⟨1, [0, 2], [0, 1, 12]⟩, ⟨7, [0, 6], [10, 11, 12]⟩,
   ⟨9, [5, 8], [4, 5, 6]⟩, ⟨10, [6, 8], [8, 9, 10]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 13-site boundary is checked with 3 passes.
theorem reach (w : Word 13) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 12 3) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 11), (1 : Fin 11), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

end SeamAcross
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
