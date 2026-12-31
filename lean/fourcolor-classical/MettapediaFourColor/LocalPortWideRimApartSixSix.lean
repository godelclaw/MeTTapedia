import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateFree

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

namespace RimApartSixSix

def frame : Plate where
  n := 8
  k := 12
  long := by decide
  row := ![[1, 19, 18, 5, 2, 4, 3],
           [0, 3, 9, 8, 19],
           [0, 5, 6, 7, 4],
           [0, 4, 11, 10, 9, 1],
           [0, 2, 7, 12, 11, 3],
           [0, 18, 17, 16, 6, 2],
           [2, 5, 16, 15, 14, 7],
           [2, 6, 14, 13, 12, 4]]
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

def picks : List (Pick 12) :=
  [⟨0, [], [10, 11]⟩, ⟨2, [0], []⟩, ⟨4, [0, 2], [3, 4]⟩,
   ⟨5, [0, 2], [8, 9, 10]⟩, ⟨3, [0, 4], [1, 2, 3]⟩, ⟨6, [2, 5], [6, 7, 8]⟩,
   ⟨7, [2, 4, 6], [4, 5, 6]⟩, ⟨1, [0, 3], [0, 1, 11]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The sweep on 12 sites uses 5 passes over the three splits.
theorem reach (w : Word 12) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 11 5) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 8), (1 : Fin 8), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

theorem free : frame.Free :=
  ⟨contract, by unfold Height.Flood.twoInside; decide +kernel,
    by unfold Height.Flood.twoInside; decide +kernel,
    ⟨(0 : Fin 8)⟩, picks, cover, reach⟩

end RimApartSixSix
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
