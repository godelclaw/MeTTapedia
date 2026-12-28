import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateErased

/-!
# A branching triangle and a five one gap beyond the pair

Enter with cell 2 erased. Read and restore the whole disk against one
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

namespace Fringe

def frame : Plate where
  n := 8
  k := 11
  long := by decide
  row := ![[1, 2, 5, 7, 18, 17, 16],
           [0, 16, 15, 3, 2],
           [0, 1, 3, 6, 5],
           [1, 15, 4, 6, 2],
           [3, 15, 14, 13, 6],
           [0, 2, 6, 11, 10, 9, 7],
           [2, 3, 4, 13, 12, 11, 5],
           [0, 5, 9, 8, 18]]
  positive := by decide +kernel

set_option maxHeartbeats 3200000 in
-- Disjointness by short paths and pentagon obstructions.
theorem room : frame.Boundary where
  order := by decide +kernel
  complete := by decide +kernel
  distinct := by decide +kernel
  outer := by decide +kernel
  directed := by decide +kernel

theorem connected (i j : frame.Cell) :
    Relation.ReflTransGen (fun c d => frame.AtCell c (frame.base d)) i j :=
  connectedVia frame (2 : Fin 8) (by decide +kernel) i j

theorem mirrors : frame.mirrors := by
  unfold Plate.mirrors
  decide +kernel

set_option maxHeartbeats 3200000 in
-- Read the same geometric paths in the reverse rotation.
theorem backRoom : frame.back.Boundary where
  order := by decide +kernel
  complete := by decide +kernel
  distinct := by decide +kernel
  outer := by decide +kernel
  directed := by decide +kernel

theorem backConnected (i j : frame.back.Cell) :
    Relation.ReflTransGen (fun c d => frame.back.AtCell c (frame.back.base d)) i j :=
  connectedVia frame.back (2 : Fin 8) (by decide +kernel) i j

def entry : List (Pick 11) :=
  [⟨0, [], [8, 9, 10]⟩, ⟨5, [0], [1, 2, 3]⟩, ⟨7, [0, 5], [0, 1, 10]⟩,
   ⟨6, [5], [3, 4, 5]⟩, ⟨3, [6], [7]⟩, ⟨1, [0, 3], [7, 8]⟩,
   ⟨4, [3, 6], [5, 6, 7]⟩]

def exit : List (Pick 11) :=
  [⟨2, [], []⟩, ⟨0, [2], [8, 9, 10]⟩, ⟨5, [0, 2], [1, 2, 3]⟩,
   ⟨6, [2, 5], [3, 4, 5]⟩, ⟨3, [2, 6], [7]⟩, ⟨1, [0, 2, 3], [7, 8]⟩,
   ⟨4, [3, 6], [5, 6, 7]⟩, ⟨7, [0, 5], [0, 1, 10]⟩]

theorem reads : frame.Reads (2 : Fin 8) entry := by decide +kernel
theorem cover : frame.Covers exit := by decide +kernel

set_option maxHeartbeats 8500000 in
-- Test entry inclusion on the anchored boundary.
theorem reach (w : Word 11) (ok : Proper w) (start : Pick.Fills entry w) :
    Reaches (Pick.Fills exit) w :=
  Pick.solve_from entry exit (by decide +kernel) (by decide +kernel)
    (Ternary.rounds 10 6) (by decide +kernel) w ok start

theorem repair {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) {z : frame.Label → W} (h : Chart frame R z)
    (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim)) (erase : Height.Flood.EraseLow G) :
    ∃ q f, Vertex.Proper (frame.chartGraph G z) q ∧ Vertex.Route (frame.chartGraph G z) q f ∧
      Vertex.Proper G f :=
  h.route_erased geo room disk erase (0 : Fin 8) (by decide) (by decide)
    (by decide) reads cover reach

end Fringe
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
