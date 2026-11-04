import MettapediaFourColor.NativeRouteFanParity
import MettapediaFourColor.NativeRouteCorridors

/-!
# One simultaneous Eulerian quotient for all native parity routes

The independent corridor centres determine a single smaller spherical map.
All parity changes cancel jointly. A complete three-colouring of the
quotient reconstructs one four-colouring with unchanged retained values.
-/

namespace FourColor.NativeRouteFans

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SphericalParityRoutes
open NativeTriangularCharts NativeRouteEdges EulerianSphere
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularRefinementCoordinates FanHoleBatch

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (H : SimpleGraph V) (sub : H ≤ G)
  (routes : ∀ c : H.ConnectedComponent, Route G rotation H sub c)
  (choice : H.ConnectedComponent → ℕ → Bool)
  (root : OrbitFace rotation.toRotationSystem → G.Dart)
  (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f)
  (m : ℕ) [NeZero m]
  (agrees : ∀ i : Index G rotation H sub routes,
    root (cell G rotation H sub routes choice i) = faceDart G rotation H sub routes choice i)
  (bound : ∀ v, H.degree v ≤ 2)
  (leaves : ∀ v, H.degree v = 1 ↔ G.degree v = 5)
  (compatible : ∀ c, NativePathChoices.Compatible rotation
    ((routes c).path.map (inclusion G H sub c)) (choice c))
  (noTriangle : ∀ v a b, H.Adj v a → H.Adj v b → ¬ G.Adj a b)
  (large : 2 ≤ m)

local notation "R" => rotation.toRotationSystem
local notation "geom" => ofSimple rotation sphere
local notation "short" => original_degrees G rotation degrees
local notation "fineR" => fine G rotation sphere degrees root root_face m
local notation "batch" => sites G rotation sphere degrees H sub routes choice root root_face m

include agrees compatible noTriangle large

theorem sites_independent : Independent fineR batch := by
  intro p q different
  exact ⟨fun same => different
    (route_centres_injective G rotation sphere H sub routes choice
      (cell G rotation H sub routes choice) root root_face agrees compatible noTriangle m large
      (refined_two R geom root root_face short) same),
    route_centres_independent G rotation sphere H sub routes choice
      (cell G rotation H sub routes choice) root root_face agrees compatible noTriangle m large
      (refined_two R geom root root_face short) p q⟩

omit agrees compatible noTriangle large in
include sphere degrees leaves in
theorem nonempty_index : Nonempty (Index G rotation H sub routes) := by
  have count := five_vertices_twelve R geom short
  obtain ⟨v, member⟩ := Finset.card_pos.mp
    (show 0 < (Finset.univ.filter fun v => degree R v = 5).card by rw [count]; decide)
  have five : G.degree v = 5 := by
    rw [← EulerianSimpleColouring.degree G rotation]
    exact (Finset.mem_filter.mp member).2
  have one := (leaves v).mpr five
  obtain ⟨w, adjacent⟩ := (H.degree_pos_iff_exists_adj v).mp (by rw [one]; decide)
  obtain ⟨i, _⟩ := covers_edge G rotation H sub routes adjacent
  exact ⟨i⟩

include bound leaves

theorem eulerian_output :
    ∃ out : ParityOutput fineR batch, EvenDegrees out.rotation ∧
      Fintype.card out.rotation.D + 12*m*H.edgeFinset.card = Fintype.card (fineR).D := by
  obtain ⟨out⟩ := parity_output_exists fineR batch
    (refined_geometry R geom root root_face short)
    (sites_independent G rotation sphere degrees H sub routes choice root root_face m
      agrees compatible noTriangle large)
  refine ⟨out, (out.eulerian _ _
    (sites_cancel G rotation sphere degrees H sub routes choice root root_face m
      agrees bound leaves)).even, ?_⟩
  have count := out.darts
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    edge_count G rotation H sub routes] at count
  convert count using 1; ring

theorem complete_reconstruction :
    ∃ out : ParityOutput fineR batch,
    ∃ colouring : (rotationPrimalGraph out.rotation).Coloring (Fin 3),
    ∃ original : (rotationPrimalGraph fineR).Coloring (Fin 4),
      Fintype.card out.rotation.D + 12*m*H.edgeFinset.card = Fintype.card (fineR).D ∧
      Fintype.card out.rotation.D < Fintype.card (fineR).D ∧
      (∀ v : ↥(Kept batch), original v.val = (colouring (out.retained.symm v)).castSucc) ∧
      ∀ p, original (batch p).hub = 3 := by
  let := nonempty_index G rotation sphere degrees H sub routes leaves
  obtain ⟨out, even, count⟩ := eulerian_output G rotation sphere degrees H sub routes choice
    root root_face m agrees bound leaves compatible noTriangle large
  obtain ⟨colouring⟩ := EulerianColouring.three_colourable out.rotation out.geometry even
  have independent := sites_independent G rotation sphere degrees H sub routes choice
    root root_face m agrees compatible noTriangle large
  refine ⟨out, colouring, out.reconstruct _ _ independent colouring, count,
    out.strict_darts _ _, ?_, ?_⟩
  · exact out.reconstruct_kept _ _ independent colouring
  · exact out.reconstruct_removed _ _ independent colouring

end
end FourColor.NativeRouteFans
