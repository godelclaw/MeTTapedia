import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateErased

/-!
# Two tips pointing in the same direction

The middle of the three singleton pentagons is cell 2. Start from
a complete colouring off this cell. The exchanges may change any
of the earlier choices, including the colours of all seven cells
used to justify entry.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace ForwardTips

def frame : Plate where
  n := 8
  k := 12
  long := by decide
  row := ![[1, 19, 18, 3, 7, 2, 6],
           [0, 6, 4, 8, 19],
           [0, 7, 5, 12, 6],
           [0, 18, 17, 16, 7],
           [1, 6, 10, 9, 8],
           [2, 7, 14, 13, 12],
           [0, 2, 12, 11, 10, 4, 1],
           [0, 3, 16, 15, 14, 5, 2]]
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
  connectedVia frame (0 : Fin 8) (by decide +kernel) i j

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
  connectedVia frame.back (0 : Fin 8) (by decide +kernel) i j

def entry : List (Pick 12) :=
  [⟨0, [], [10, 11]⟩, ⟨1, [0], [0, 11]⟩, ⟨6, [0, 1], [2, 3, 4]⟩,
   ⟨4, [1, 6], [0, 1, 2]⟩, ⟨7, [0], [6, 7, 8]⟩, ⟨3, [0, 7], [8, 9, 10]⟩,
   ⟨5, [7], [4, 5, 6]⟩]

def exit : List (Pick 12) :=
  [⟨0, [], [10, 11]⟩, ⟨2, [0], [4]⟩, ⟨6, [0, 2], [2, 3, 4]⟩,
   ⟨7, [0, 2], [6, 7, 8]⟩, ⟨1, [0, 6], [0, 11]⟩, ⟨3, [0, 7], [8, 9, 10]⟩,
   ⟨4, [1, 6], [0, 1, 2]⟩, ⟨5, [2, 7], [4, 5, 6]⟩]

theorem reads : frame.Reads (2 : Fin 8) entry := by decide +kernel
theorem cover : frame.Covers exit := by decide +kernel

set_option maxHeartbeats 8500000 in
-- Test entry inclusion after five exchange passes.
theorem reach (w : Word 12) (ok : Proper w) (start : Pick.Fills entry w) :
    Reaches (Pick.Fills exit) w :=
  Pick.solve_from entry exit (by decide +kernel) (by decide +kernel)
    (Ternary.rounds 11 5) (by decide +kernel) w ok start

theorem repair {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) {z : frame.Label → W} (h : Chart frame R z)
    (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim)) (erase : Height.Flood.EraseLow G) :
    ∃ q f, Vertex.Proper (frame.chartGraph G z) q ∧ Vertex.Route (frame.chartGraph G z) q f ∧
      Vertex.Proper G f :=
  h.route_erased geo room disk erase (0 : Fin 8) (by decide) (by decide)
    (by decide) reads cover reach

end ForwardTips
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
