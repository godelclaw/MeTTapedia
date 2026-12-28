import MettapediaFourColor.LocalPortJunctionOctagon

/-!
# A triple facing a pair with a shared tip
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace Tripod

def frame : Plate where
  n := 7
  k := 9
  long := by decide
  row := ![[1, 15, 5, 4, 11, 3, 2],
           [0, 2, 8, 7, 15],
           [0, 3, 9, 8, 1],
           [0, 11, 10, 9, 2],
           [0, 5, 6, 12, 11],
           [0, 15, 14, 6, 4],
           [4, 5, 14, 13, 12]]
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
  connectedVia frame (0 : Fin 7) (by decide +kernel) i j

def picks : List (Pick 9) :=
  [⟨0, [], [4, 8]⟩, ⟨2, [0], [1, 2]⟩, ⟨1, [0, 2], [0, 1, 8]⟩,
   ⟨3, [0, 2], [2, 3, 4]⟩, ⟨4, [0], [4, 5]⟩, ⟨5, [0, 4], [7, 8]⟩,
   ⟨6, [4, 5], [5, 6, 7]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 7000000 in
-- The anchored 9-site boundary needs 2 passes here.
theorem reach (w : Word 9) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 8 2) (by decide +kernel) w ok

theorem repair {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) {z : frame.Label → W} (h : Chart frame R z)
    (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo room disk ok (possible _ _ cover) (reach _ fun i => ok (h.sides geo room i))

end Tripod
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
