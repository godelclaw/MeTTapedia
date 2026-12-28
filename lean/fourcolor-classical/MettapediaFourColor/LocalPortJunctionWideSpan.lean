import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateErased

/-!
# A branching triangle and an opposite pentagon with one arm
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace WideSpan

def frame : Plate where
  n := 10
  k := 13
  long := by decide
  row := ![[1, 22, 21, 3, 9, 8, 2],
           [0, 2, 4, 10, 22],
           [0, 8, 7, 4, 1],
           [0, 21, 20, 5, 9],
           [1, 2, 7, 6, 10],
           [3, 20, 19, 18, 9],
           [4, 7, 12, 11, 10],
           [2, 8, 14, 13, 12, 6, 4],
           [0, 9, 16, 15, 14, 7, 2],
           [0, 3, 5, 18, 17, 16, 8]]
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
  connectedVia frame (8 : Fin 10) (by decide +kernel) i j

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
  connectedVia frame.back (8 : Fin 10) (by decide +kernel) i j

def picks : List (Pick 13) :=
  [⟨0, [], [11, 12]⟩, ⟨2, [0], []⟩, ⟨8, [0, 2], [4, 5, 6]⟩,
   ⟨7, [2, 8], [2, 3, 4]⟩, ⟨4, [2, 7], [0]⟩, ⟨1, [0, 2, 4], [0, 12]⟩,
   ⟨9, [0, 8], [6, 7, 8]⟩, ⟨3, [0, 9], [10, 11]⟩, ⟨5, [3, 9], [8, 9, 10]⟩,
   ⟨6, [4, 7], [0, 1, 2]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The anchored 13-site boundary is checked with 8 passes.
theorem reach (w : Word 13) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 12 8) (by decide +kernel) w ok

theorem repair {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) {z : frame.Label → W} (h : Chart frame R z)
    (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo room disk ok (possible _ _ cover) (reach _ fun i => ok (h.sides geo room i))

end WideSpan
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
