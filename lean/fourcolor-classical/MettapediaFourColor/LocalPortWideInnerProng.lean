import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# The pair opposite a triangle on an eight

Enter with cell 3 erased. Read and restore the whole disk against one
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

namespace InnerProng

def frame : Plate where
  n := 9
  k := 12
  long := by decide
  row := ![[1, 20, 5, 7, 4, 3, 12, 2],
           [0, 2, 6, 9, 20],
           [0, 12, 11, 6, 1],
           [0, 4, 14, 13, 12],
           [0, 7, 8, 14, 3],
           [0, 20, 19, 18, 7],
           [1, 2, 11, 10, 9],
           [0, 5, 18, 17, 16, 8, 4],
           [4, 7, 16, 15, 14]]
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

def entry : List (Pick 12) :=
  [⟨0, [], [3, 11]⟩, ⟨7, [0], [7, 8, 9]⟩, ⟨4, [0, 7], [5]⟩,
   ⟨5, [0, 7], [9, 10, 11]⟩, ⟨8, [4, 7], [5, 6, 7]⟩, ⟨1, [0], [0, 11]⟩,
   ⟨2, [0, 1], [2, 3]⟩, ⟨6, [1, 2], [0, 1, 2]⟩]

def exit : List (Pick 12) :=
  [⟨0, [], [3, 11]⟩, ⟨4, [0], [5]⟩, ⟨7, [0, 4], [7, 8, 9]⟩,
   ⟨3, [0, 4], [3, 4, 5]⟩, ⟨5, [0, 7], [9, 10, 11]⟩, ⟨8, [4, 7], [5, 6, 7]⟩,
   ⟨1, [0], [0, 11]⟩, ⟨2, [0, 1], [2, 3]⟩, ⟨6, [1, 2], [0, 1, 2]⟩]

theorem reads : frame.Reads (3 : Fin 9) entry := by decide +kernel
theorem cover : frame.Covers exit := by decide +kernel

set_option maxHeartbeats 18000000 in
-- Test entry inclusion on the anchored boundary.
theorem reach (w : Word 12) (ok : Proper w) (start : Pick.Fills entry w) :
    Reaches (Pick.Fills exit) w :=
  Pick.solve_from entry exit (by decide +kernel) (by decide +kernel)
    (Ternary.rounds 11 8) (by decide +kernel) w ok start

theorem contract : frame.Contract :=
  ⟨room, connected, mirrors, backRoom, backConnected,
    (0 : Fin 9), (3 : Fin 9), entry, exit, by decide, by decide, ⟨⟨5, by decide⟩, rfl⟩,
    reads, cover, reach⟩

end InnerProng
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
