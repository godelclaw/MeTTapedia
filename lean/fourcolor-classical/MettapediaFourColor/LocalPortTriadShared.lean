import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateFree

/-!
# A pentagon triangle with outer degrees 676767
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace TriadShared

def frame : Plate where
  n := 9
  k := 12
  long := by decide
  row := ![[1, 8, 7, 6, 2],
           [0, 2, 4, 3, 8],
           [0, 6, 5, 4, 1],
           [1, 4, 11, 10, 9, 8],
           [1, 2, 5, 13, 12, 11, 3],
           [2, 6, 15, 14, 13, 4],
           [0, 7, 17, 16, 15, 5, 2],
           [0, 8, 19, 18, 17, 6],
           [0, 1, 3, 9, 20, 19, 7]]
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
  [⟨6, [], [6, 7, 8]⟩, ⟨0, [6], []⟩, ⟨2, [0, 6], []⟩,
   ⟨1, [0, 2], []⟩, ⟨8, [0, 1], [0, 10, 11]⟩, ⟨7, [0, 6, 8], [8, 9, 10]⟩,
   ⟨5, [2, 6], [4, 5, 6]⟩, ⟨4, [1, 2, 5], [2, 3, 4]⟩, ⟨3, [1, 4, 8], [0, 1, 2]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 90000000 in
-- The sweep on 12 sites uses 3 passes over the three splits.
theorem reach (w : Word 12) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 11 3) (by decide +kernel) w ok

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (6 : Fin 9), (0 : Fin 9), [], picks, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    (by decide), cover, fun w ok _ => reach w ok⟩

theorem free : frame.Free :=
  ⟨contract, by unfold Height.Flood.twoInside; decide +kernel,
    by unfold Height.Flood.twoInside; decide +kernel,
    ⟨(0 : Fin 9)⟩, picks, cover, reach⟩

end TriadShared
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
