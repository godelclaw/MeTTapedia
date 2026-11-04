import MettapediaFourColor.NativeRouteFanReduction

/-!
# Geometry supplies the complete refined fan reduction

The input is an actual finite simple spherical triangulation whose degrees
are five or six. Minimum parity selection supplies whole paths, compatible
incident faces and their native charts. At frequency three times any
integer at least two, those paths supply a single strictly smaller Eulerian
sphere and a compatible complete colouring of the refined map.

The conclusion concerns the refinement. Restricting its colouring to the
original corners is not a colouring theorem for the unrefined graph.
-/

namespace FourColor.SuppliedNativeFanReduction

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SphericalParityRoutes
open NativeTriangularCharts NativeRouteEdges EulerianSphere NativeRouteFans
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness FanHoleBatch

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (m : ℕ) [NeZero m]

/-- No route, favourable face choice, colouring or reduction is an input. -/
theorem complete_reconstruction (large : 2 ≤ m) :
    ∃ (H : SimpleGraph V) (sub : H ≤ G),
    ∃ (routes : ∀ c : H.ConnectedComponent, Route G rotation H sub c),
    ∃ (choice : H.ConnectedComponent → ℕ → Bool),
    ∃ (root : OrbitFace rotation.toRotationSystem → G.Dart),
    ∃ (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f),
    ∃ out : ParityOutput (fine G rotation sphere degrees root root_face m)
      (sites G rotation sphere degrees H sub routes choice root root_face m),
    ∃ colouring : (rotationPrimalGraph out.rotation).Coloring (Fin 3),
    ∃ original :
      (rotationPrimalGraph (fine G rotation sphere degrees root root_face m)).Coloring (Fin 4),
      Fintype.card out.rotation.D + 12*m*H.edgeFinset.card =
        Fintype.card (fine G rotation sphere degrees root root_face m).D ∧
      Fintype.card out.rotation.D <
        Fintype.card (fine G rotation sphere degrees root root_face m).D ∧
      (∀ v : ↥(Kept (sites G rotation sphere degrees H sub routes choice root root_face m)),
        original v.val = (colouring (out.retained.symm v)).castSucc) ∧
      ∀ p, original
        (sites G rotation sphere degrees H sub routes choice root root_face m p).hub = 3 := by
  obtain ⟨H, sub, _, bound, leaves, noTriangle, paths⟩ :=
    supplied_routes_no_triangle G rotation sphere degrees
  let routes (c : H.ConnectedComponent) := Classical.choice (paths c)
  let choice (c : H.ConnectedComponent) := Classical.choose ((routes c).choices false)
  have compatible (c : H.ConnectedComponent) : NativePathChoices.Compatible rotation
      ((routes c).path.map (inclusion G H sub c)) (choice c) :=
    (Classical.choose_spec ((routes c).choices false)).2
  obtain ⟨root, root_face, agrees⟩ :=
    all_charts G rotation H sub routes choice sphere noTriangle
  refine ⟨H, sub, routes, choice, root, root_face, ?_⟩
  exact NativeRouteFans.complete_reconstruction G rotation sphere degrees H sub routes choice
    root root_face m agrees bound leaves compatible noTriangle large

theorem four_colourable (large : 2 ≤ m) :
    ∃ (root : OrbitFace rotation.toRotationSystem → G.Dart),
    ∃ (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f),
      (rotationPrimalGraph (fine G rotation sphere degrees root root_face m)).Colorable 4 := by
  obtain ⟨_, _, _, _, root, root_face, _, _, original, _⟩ :=
    complete_reconstruction G rotation sphere degrees m large
  exact ⟨root, root_face, ⟨original⟩⟩

end
end FourColor.SuppliedNativeFanReduction
