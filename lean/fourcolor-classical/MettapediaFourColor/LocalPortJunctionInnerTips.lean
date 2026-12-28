import MettapediaFourColor.LocalPortJunctionOctagon

/-!
# Two consecutive marked pentagons and one arbitrary pentagon
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace InnerTips

def frame : Plate where
  n := 10
  k := 11
  long := by decide
  row := ![[1, 20, 19, 3, 8, 2, 9],
           [0, 9, 4, 5, 20],
           [0, 8, 7, 6, 9],
           [0, 19, 18, 17, 8],
           [1, 9, 12, 11, 5],
           [1, 4, 11, 10, 20],
           [2, 7, 14, 13, 9],
           [2, 8, 15, 14, 6],
           [0, 3, 17, 16, 15, 7, 2],
           [0, 2, 6, 13, 12, 4, 1]]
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
  connectedVia frame (0 : Fin 10) (by decide +kernel) i j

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
  connectedVia frame.back (0 : Fin 10) (by decide +kernel) i j

def picks : List (Pick 11) :=
  [⟨0, [], [9, 10]⟩, ⟨2, [0], []⟩, ⟨9, [0, 2], [2, 3]⟩,
   ⟨1, [0, 9], [10]⟩, ⟨8, [0, 2], [5, 6, 7]⟩, ⟨4, [1, 9], [1, 2]⟩,
   ⟨6, [2, 9], [3, 4]⟩, ⟨7, [2, 6, 8], [4, 5]⟩, ⟨3, [0, 8], [7, 8, 9]⟩,
   ⟨5, [1, 4], [0, 1, 10]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 7000000 in
-- The anchored 11-site boundary needs 2 passes here.
theorem reach (w : Word 11) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 10 2) (by decide +kernel) w ok

theorem repair {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) {z : frame.Label → W} (h : Chart frame R z)
    (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo room disk ok (possible _ _ cover) (reach _ fun i => ok (h.sides geo room i))

end InnerTips
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
