import MettapediaFourColor.NativeRouteIncidence
import MettapediaFourColor.NativeRootCorners
import MettapediaFourColor.TriangularRefinementCorridorParity
import MettapediaFourColor.FanHoleBatchWitness

/-!
# The whole native route batch cancels exactly the original defects

Corridor interiors cancel in pairs. Their actual endpoint vertices retain
the original graph's incidence count, so the selected degree-one endpoints
are precisely the degree-five defects. Every other fine vertex has even
total change.
-/

namespace FourColor.NativeRouteFans

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SphericalParityRoutes
open NativeTriangularCharts NativeRouteEdges EulerianSphere
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularRefinementCoordinates HexagonalParityTransport FanHoleBatch
open scoped BigOperators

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

include degrees in
theorem original_degrees (v : V) :
    degree rotation.toRotationSystem v = 5 ∨ degree rotation.toRotationSystem v = 6 := by
  simpa only [EulerianSimpleColouring.degree] using degrees v

local notation "R" => rotation.toRotationSystem
local notation "geom" => ofSimple rotation sphere
local notation "coarseMap" => coarse R geom root root_face
local notation "L" => labels R geom root root_face
local notation "cells" => cell G rotation H sub routes choice
local notation "short" => original_degrees G rotation degrees

variable (m : ℕ) [NeZero m]

abbrev fine := refinement (k := 3 * m) R geom root root_face short

def sites (p : Index G rotation H sub routes × (Fin m × Bool)) :
    FanHoleSite.Site (fine G rotation sphere degrees root root_face m) :=
  corridorSite L (cells p.1) m (refined_two R geom root root_face short)
    (labels_injective R geom root root_face (cells p.1))
    (edge_corners_injective G rotation sphere root root_face degrees (cells p.1)) p.2.1 p.2.2

variable (agrees : ∀ i : Index G rotation H sub routes,
    root (cell G rotation H sub routes choice i) = faceDart G rotation H sub routes choice i)
  (bound : ∀ v, H.degree v ≤ 2)
  (leaves : ∀ v, H.degree v = 1 ↔ G.degree v = 5)

include agrees

theorem endpoint_parity (i : Index G rotation H sub routes)
    (v : OrbitFace (TriangularRefinement.map (k := 3 * m) coarseMap)) :
    (∑ p : Fin m × Bool,
      (sites G rotation sphere degrees H sub routes choice
        root root_face m (i,p)).contribution v) % 2 =
      (indicator (originalVertex R geom root root_face
          (faceDart G rotation H sub routes choice i).fst) v +
        indicator (originalVertex R geom root root_face
          (faceDart G rotation H sub routes choice i).snd) v) % 2 := by
  have each := corridor_endpoint_parity m (refined_two R geom root root_face short)
    L (cells i) (labels_injective R geom root root_face (cells i))
    (edge_corners_injective G rotation sphere root root_face degrees (cells i)) v
  rw [← originalVertex_at R geom root root_face (cells i,0),
    ← originalVertex_at R geom root root_face (cells i,1)] at each
  change _ = (indicator (originalVertex R geom root root_face ((L).vertex (cells i,0))) v +
    indicator (originalVertex R geom root root_face ((L).vertex (cells i,1))) v) % 2 at each
  rw [root_corner_zero G rotation sphere root root_face (cells i),
    root_corner_one G rotation sphere root root_face (cells i), agrees i] at each
  exact each

include bound leaves

theorem joint_parity (v : OrbitFace (TriangularRefinement.map (k := 3 * m) coarseMap)) :
    (∑ p : Index G rotation H sub routes × (Fin m × Bool),
      (sites G rotation sphere degrees H sub routes choice root root_face m p).contribution v) % 2 =
      if degree (fine G rotation sphere degrees root root_face m) v = 5 then 1 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_nat_mod]
  simp_rw [endpoint_parity G rotation sphere degrees H sub routes choice root root_face m agrees]
  rw [← Finset.sum_nat_mod]
  by_cases old : ∃ w, originalVertex (k := 3 * m) R geom root root_face w = v
  · obtain ⟨w,rfl⟩ := old
    rw [image_endpoint_incidence G rotation H sub routes choice _
      (originalVertex_injective R geom root root_face)]
    rw [originalVertex_degree, EulerianSimpleColouring.degree]
    by_cases five : G.degree w = 5
    · rw [(leaves w).mpr five, if_pos five]
    · have notOne : H.degree w ≠ 1 := fun eq => five ((leaves w).mp eq)
      have atMost := bound w
      rw [if_neg five]
      omega
  · have absent : ∀ w, originalVertex (k := 3 * m) R geom root root_face w ≠ v := by
      intro w same
      exact old ⟨w,same⟩
    rw [image_endpoint_absent G rotation H sub routes choice _ v absent]
    have notFive : degree (fine G rotation sphere degrees root root_face m) v ≠ 5 := by
      intro five
      obtain ⟨w, _, same⟩ := (five_iff_original R geom root root_face short v).mp five
      exact old ⟨w,same⟩
    rw [if_neg notFive]

theorem sites_cancel :
    Cancel (sites G rotation sphere degrees H sub routes choice root root_face m) := by
  intro v _kept
  have parity := joint_parity G rotation sphere degrees H sub routes choice root root_face m
    agrees bound leaves v
  rcases refined_degrees R geom root root_face short v with five | six
  · simp only [five,ite_true] at parity ⊢
    omega
  · simp only [six, show (6 : ℕ) ≠ 5 by decide, ite_false] at parity ⊢
    omega

end
end FourColor.NativeRouteFans
