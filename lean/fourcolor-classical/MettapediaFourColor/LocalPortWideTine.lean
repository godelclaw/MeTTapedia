import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# A pair with a common five facing a tip on a seven

Enter with cell 1 erased. Read and restore the whole disk against one
shared exterior, allowing component exchanges before the filling.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace Tine

def frame : Plate where
  n := 8
  k := 11
  long := by decide
  row := ![[1, 18, 4, 3, 14, 2, 6],
           [0, 6, 7, 8, 18],
           [0, 14, 13, 12, 6],
           [0, 4, 5, 15, 14],
           [0, 18, 17, 5, 3],
           [3, 4, 17, 16, 15],
           [0, 2, 12, 11, 10, 7, 1],
           [1, 6, 10, 9, 8]]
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

def entry : List (Pick 11) :=
  [⟨0, [], [6, 10]⟩, ⟨3, [0], [6, 7]⟩, ⟨4, [0, 3], [9, 10]⟩,
   ⟨5, [3, 4], [7, 8, 9]⟩, ⟨6, [0], [2, 3, 4]⟩, ⟨2, [0, 6], [4, 5, 6]⟩,
   ⟨7, [6], [0, 1, 2]⟩]

def exit : List (Pick 11) :=
  [⟨0, [], [6, 10]⟩, ⟨6, [0], [2, 3, 4]⟩, ⟨1, [0, 6], [0, 10]⟩,
   ⟨2, [0, 6], [4, 5, 6]⟩, ⟨7, [1, 6], [0, 1, 2]⟩, ⟨3, [0], [6, 7]⟩,
   ⟨4, [0, 3], [9, 10]⟩, ⟨5, [3, 4], [7, 8, 9]⟩]

theorem reads : frame.Reads (1 : Fin 8) entry := by decide +kernel
theorem cover : frame.Covers exit := by decide +kernel

set_option maxHeartbeats 18000000 in
-- Test entry inclusion on the anchored boundary.
theorem reach (w : Word 11) (ok : Proper w) (start : Pick.Fills entry w) :
    Reaches (Pick.Fills exit) w :=
  Pick.solve_from entry exit (by decide +kernel) (by decide +kernel)
    (Ternary.rounds 10 5) (by decide +kernel) w ok start

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 8), (1 : Fin 8), entry, exit, by decide, by decide, ⟨⟨0, by decide⟩, rfl⟩,
    reads, cover, reach⟩

end Tine
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
