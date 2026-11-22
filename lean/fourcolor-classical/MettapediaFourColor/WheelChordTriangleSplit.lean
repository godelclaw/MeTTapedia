import MettapediaFourColor.FlankedTriangleSplit

/-!
# Every nonconsecutive rim chord supplies a proper core triangle split

The actual cyclic hub rotation supplies the two flanking neighbours.
A nonconsecutive chord leaves both off the triangle, so the original
spherical face cut supplies two proper shores with the exact boundary.
-/
namespace FourColor.WheelChordTriangleSplit

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ExceptionalOverlap ExceptionalCoreOrientation
open CliqueSeparatorColouring EvenWheelBoundaryReading

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (d : G.Dart) {n : ℕ} (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation) (minimum : ∀ v, 3 ≤ G.degree v)

include sphere arity tri minimum in
theorem supplied (i j : Fin (n + 5))
    (chord : G.Adj (petal rotation d i) (petal rotation d j))
    (previous : j ≠ i - 1) (next : j ≠ i + 1) :
    ∃ left right, Split G Finset.univ left right ∧
      left ∩ right = {d.fst,petal rotation d i,petal rotation d j} := by
  have injective := petal_injective rotation d sphere.cyclic arity
  have leftCorner : Corner rotation d.fst (petal rotation d (i - 1)) (petal rotation d i) := by
    simpa only [sub_add_cancel] using hub_corner rotation d sphere.cyclic arity (i - 1)
  have rightCorner := hub_corner rotation d sphere.cyclic arity i
  exact FlankedTriangleSplit.supplied rotation sphere tri minimum d.fst
    (petal rotation d i) (petal rotation d j) (petal rotation d (i - 1))
    (petal rotation d (i + 1)) (petal_adjacent rotation d i) chord
    (petal_adjacent rotation d j).symm leftCorner rightCorner
    (fun same => previous (injective same)) (fun same => next (injective same))

end
end FourColor.WheelChordTriangleSplit
