import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralConnectivity
import Mettapedia.GraphTheory.FourColor.TriangularRefinementNeighbourhoods
import Mettapedia.GraphTheory.FourColor.TriangularRefinementCurvature

/-!
# Source geometry derived from the original refined construction

The original twenty-cell construction supplies every topology and short-face
field needed by the literal belt reductions. Connectivity is lifted from
coarse paths; distinct neighbours and short faces give actual bridge freedom;
twelve pentagonal facial fibres give Euler's equation. The stopped and two-step
consumers take no source-geometry hypothesis. Contextual and branched class
closure remain separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedIcosahedralSourceGeometry

open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open RefinedBeltExterior TriangularRefinementFaceLengths
open GoertzelV24OpenTangleComposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceOrbitIncidence GoertzelV24RotationEdgeBridge
open ZigzagRing GoertzelV24HexFaceRungType
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A fixed original-cell incidence check, independent of fine frequency. -/
theorem coarse_neighbours_distinct :
    TriangularRefinementNeighbourhoods.CoarseNeighboursDistinct coarse := by
  change ∀ c : CoarseVertex, ∀ s s' : Fin 3,
    (coarse.mate (c,s)).1 = (coarse.mate (c,s')).1 → s = s'
  decide +kernel

variable {k : ℕ} [NeZero k]
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
local instance (priority := 2000) {A B : Type} [DecidableEq A] [DecidableEq B] :
    DecidableEq (A ⊕ B) := @instDecidableEqSum A B _ _

theorem pentagons_twelve :
    (TriangularRefinementCurvature.pentagons (k := k) coarse).card = 12 := by
  exact TriangularRefinementCurvature.pentagons_twelve coarse
    RefinedIcosahedralFaceSupply.coarse_face_five (by simp [CoarseVertex])

theorem euler :
    (Fintype.card (FineVertex k) : ℤ) -
      Fintype.card (TriangularRefinement.rewired (k := k) coarse).Edge +
      Fintype.card (OrbitFace (map k)) = 2 := by
  exact TriangularRefinementCurvature.euler coarse
    RefinedIcosahedralFaceSupply.coarse_face_five (by simp [CoarseVertex])

theorem bridge_free : EdgeBridgeFree (map k) :=
  TriangularRefinementNeighbourhoods.bridge_free coarse coarse_neighbours_distinct
    (fun q => Or.inl (RefinedIcosahedralFaceSupply.coarse_face_five q))

/-- The full actual source-class data is constructed, rather than supplied. -/
theorem source_class : BridgelessSphericalCubicMapData (map k) where
  spherical := ⟨RefinedIcosahedralConnectivity.cubic,euler⟩
  primalConnected := RefinedIcosahedralConnectivity.primal_connected
  vertexRotationCyclic := RefinedIcosahedralConnectivity.vertex_rotation_cyclic
  edgeBridgeFree := bridge_free

/-- Canonical descent consumes independently derived source geometry.
Every proper final input reconstructs the original actual map. -/
theorem stopped_descent (hk : 2 ≤ k) :
    let n := (k-1)%2
    let r := (k-1)/2
    n < 2 ∧
      ∃ S : TubeSlab.SlabOf (map k) (tube (5*k) (n+2*r)).data north,
        S.RotationCompatible ∧
        (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
        let final := phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
          (r : Fin (5*k)) n
        BridgelessSphericalCubicMapData final ∧ RotationSystemTaitColorable final ∧
        Fintype.card (FineVertex k) =
          Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) n).V) + 20*k*r ∧
        (0 < r → Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕
          (tube (5*k) n).V) < Fintype.card (FineVertex k)) ∧
        ∀ c : final.EdgeColoring Color, final.IsTaitEdgeColoring c →
          ∃ result : (map k).EdgeColoring Color, (map k).IsTaitEdgeColoring result ∧
            ∀ d, result ((map k).edgeOf (S.exteriorDart d)) =
              c (final.edgeOf (composeDartEquiv (.inl d))) := by
  exact RefinedIcosahedralFaceSupply.stopped_descent hk source_class

set_option maxHeartbeats 600000 in
theorem native_two_steps (n : ℕ) (height : n+5 = k) :
    ∃ S : TubeSlab.SlabOf (map k) (tube (5*k) ((n+2)+2)).data north,
      S.RotationCompatible ∧
      (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
      BridgelessSphericalCubicMapData S.firstShortening ∧
      BridgelessSphericalCubicMapData S.secondShortening ∧
      Fintype.card (FineVertex k) =
        Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) n).V) + 40*k ∧
      ∃ c : S.secondShortening.EdgeColoring Color,
        ∃ middle : S.firstShortening.EdgeColoring Color,
          ∃ result : (map k).EdgeColoring Color,
          S.secondShortening.IsTaitEdgeColoring c ∧
          S.firstShortening.IsTaitEdgeColoring middle ∧ (map k).IsTaitEdgeColoring result ∧
          (∀ d, middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d))) =
            c (S.secondShortening.edgeOf (composeDartEquiv (.inl d)))) ∧
          (∀ d, result ((map k).edgeOf (S.exteriorDart d)) =
            middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d)))) := by
  exact RefinedIcosahedralFaceSupply.native_two_steps n height source_class

end
end Mettapedia.GraphTheory.FourColor.RefinedIcosahedralSourceGeometry
