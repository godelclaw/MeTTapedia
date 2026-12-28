import MettapediaFourColor.LocalPortJunctionOctagon

/-!
# One outer tip on each side of an arbitrary pentagon
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace OuterTips

def frame : Plate where
  n := 8
  k := 12
  long := by decide
  row := ![[1, 19, 18, 3, 7, 2, 6],
           [0, 6, 4, 8, 19],
           [0, 7, 13, 12, 6],
           [0, 18, 17, 5, 7],
           [1, 6, 10, 9, 8],
           [3, 17, 16, 15, 7],
           [0, 2, 12, 11, 10, 4, 1],
           [0, 3, 5, 15, 14, 13, 2]]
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

def picks : List (Pick 12) :=
  [⟨0, [], [10, 11]⟩, ⟨6, [0], [2, 3, 4]⟩, ⟨1, [0, 6], [0, 11]⟩,
   ⟨2, [0, 6], [4, 5]⟩, ⟨7, [0, 2], [5, 6, 7]⟩, ⟨3, [0, 7], [9, 10]⟩,
   ⟨4, [1, 6], [0, 1, 2]⟩, ⟨5, [3, 7], [7, 8, 9]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 7000000 in
-- The anchored 12-site boundary needs 5 passes here.
theorem reach (w : Word 12) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 11 5) (by decide +kernel) w ok

theorem repair {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) {z : frame.Label → W} (h : Chart frame R z)
    (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo room disk ok (possible _ _ cover) (reach _ fun i => ok (h.sides geo room i))

end OuterTips
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
