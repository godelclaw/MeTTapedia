import MettapediaFourColor.RefinementCornerStars
import MettapediaFourColor.NativeRefinementEdgeCorners

/-! # Simple stars throughout an actual refined sphere

Original corners, coarse-edge interiors and triangular-cell interiors
exhaust all native vertices. Each case supplies distinct actual neighbours.
-/
namespace FourColor.NativeTriangularCharts
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip
open SimpleGraphDartRotation TriangularCellSubdivision TriangularRefinementFaces
open TriangularRefinementCoordinates GoertzelV24FaceOrbitIncidence
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem simple_of_boundary {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (R : RotationSystem V E) (geometry : Geometry R)
    (d : R.D) {n : ℕ} [NeZero n] (arity : degree R (R.vertOf d) = n)
    (allowed : n = 5 ∨ n = 6)
    (distinct : Function.Injective (FanHoleStar.neighbour (n := n) R d)) :
    SimpleAt R (R.vertOf d) := by
  intro x y hx hy targets
  obtain ⟨i, rfl⟩ := FanHoleStar.hub_dart R d geometry arity allowed x hx
  obtain ⟨j, rfl⟩ := FanHoleStar.hub_dart R d geometry arity allowed y hy
  exact congrArg (FanHoleStar.spoke R d) (distinct targets)

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (root : OrbitFace rotation.toRotationSystem → G.Dart)
  (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  {k : ℕ} [NeZero k]

def nativeShort : ∀ v, degree rotation.toRotationSystem v = 5 ∨
    degree rotation.toRotationSystem v = 6 := by
  intro v
  simpa only [EulerianSimpleColouring.degree] using degrees v

theorem refined_simple : ∀ v,
    SimpleAt (refinement (k := k) rotation.toRotationSystem (ofSimple rotation sphere)
      root root_face (nativeShort G rotation degrees)) v := by
  let R := rotation.toRotationSystem
  let geom := ofSimple rotation sphere
  let A := coarse R geom root root_face
  let two := refined_two (k := k) R geom root root_face (nativeShort G rotation degrees)
  let fine := refinement (k := k) R geom root root_face (nativeShort G rotation degrees)
  have geometry : Geometry fine := refined_geometry R geom root root_face _
  apply all_vertices A (fun v => SimpleAt fine v)
  · intro c s t
    by_cases zero : t = 0
    · subst t
      refine corner_simple R geom root root_face (nativeShort G rotation degrees) ?_ (c, s)
      intro v x y hx hy targets
      apply SimpleGraph.Dart.ext
      exact Prod.ext (hx.trans hy.symm) targets
    · have positive : 0 < t.val := by
        have nonzero : t.val ≠ 0 := fun h => zero (Fin.ext h)
        omega
      refine simple_of_boundary fine geometry (c, boundaryDart s t)
        (n := 6) ?_ (Or.inr rfl) ?_
      · change degree fine (dartOrbitFace (TriangularRefinement.map A) _) = 6
        rw [CubicDualGeometry.degree_dart]
        exact TriangularRefinementFaceLengths.boundary_six A c s t positive
      · exact boundary_neighbours_distinct two (labels R geom root root_face) c s t positive
          (edge_corners_injective G rotation sphere root root_face degrees c s)
  · intro c i j h positive
    refine simple_of_boundary fine geometry (c, (down k i j h, 2))
      (n := 6) ?_ (Or.inr rfl) ?_
    · change degree fine (dartOrbitFace (TriangularRefinement.map A) _) = 6
      rw [CubicDualGeometry.degree_dart]
      exact TriangularRefinementFaceLengths.down_six A c i j h 2
    · exact interior_neighbours_distinct two (labels R geom root root_face) c
        (labels_injective R geom root root_face c) i j h positive

end
end FourColor.NativeTriangularCharts
