import MettapediaFourColor.LocalPortJunctionChoices
import MettapediaFourColor.LocalPortPlateBack

/-!
# An eight with two pairs and one isolated pentagon

One more forced pentagon next to the shared seven makes the
colouring test succeed. The same test applies in both orientations.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

/-- Connectivity through a centre, with at most one intervening cell. -/
theorem connectedVia (P : Plate) (h : P.Cell)
    (test : ∀ i, i = h ∨ (P.AtCell i (P.base h) ∧ P.AtCell h (P.base i)) ∨
      ∃ j, P.AtCell i (P.base j) ∧ P.AtCell j (P.base h) ∧
        P.AtCell h (P.base j) ∧ P.AtCell j (P.base i)) (i j : P.Cell) :
    Relation.ReflTransGen (fun c d => P.AtCell c (P.base d)) i j := by
  let R := fun c d => P.AtCell c (P.base d)
  have both (c) : Relation.ReflTransGen R c h ∧ Relation.ReflTransGen R h c := by
    rcases test c with rfl | ⟨a, b⟩ | ⟨u, a, b, d, e⟩
    · exact ⟨.refl, .refl⟩
    · exact ⟨.single a, .single b⟩
    exact ⟨.tail (.single a) b, .tail (.single d) e⟩
  exact (both i).1.trans (both j).2

namespace Octagon

def frame : Plate where
  n := 10
  k := 12
  long := by decide
  row := ![[1, 21, 5, 9, 4, 3, 13, 2],
           [0, 2, 6, 10, 21],
           [0, 13, 12, 6, 1],
           [0, 4, 7, 14, 13],
           [0, 9, 16, 7, 3],
           [0, 21, 20, 8, 9],
           [1, 2, 12, 11, 10],
           [3, 4, 16, 15, 14],
           [5, 20, 19, 18, 9],
           [0, 5, 8, 18, 17, 16, 4]]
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

def picks : List (Pick 12) :=
  [⟨0, [], [3, 11]⟩, ⟨1, [0], [0, 11]⟩, ⟨2, [0, 1], [2, 3]⟩, ⟨6, [1, 2], [0, 1, 2]⟩,
   ⟨3, [0], [3, 4]⟩, ⟨4, [0, 3], [6]⟩, ⟨7, [3, 4], [4, 5, 6]⟩,
   ⟨9, [0, 4], [6, 7, 8]⟩, ⟨5, [0, 9], [10, 11]⟩, ⟨8, [5, 9], [8, 9, 10]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 6000000 in
-- Four passes on the anchored twelve-site boundary.
theorem reach (w : Word 12) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 11 4) (by decide +kernel) w ok

theorem repair {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) {z : frame.Label → W} (h : Chart frame R z)
    (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo room disk ok (possible _ _ cover) (reach _ fun i => ok (h.sides geo room i))

end Octagon
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
