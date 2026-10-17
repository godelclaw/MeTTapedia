import Mettapedia.GraphTheory.FourColor.KempeTreeRegionRigidity
import Mettapedia.GraphTheory.FourColor.L0MinimumMarkedRegion

/-! # Facial-tree rigidity for the actual native marked region

The witness retains the original exterior history, complete source field,
maximal component and actual facial shore. An acyclic induced facial dual
supplies the boundary-spanning premise of the existing uniqueness law.
No assumption of a future successful colouring is made. The forest
condition is not supplied for every minimum, and no progress is claimed.
-/

namespace Mettapedia.GraphTheory.FourColor.L0TreeMinimumRigidity

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceOrbitIncidence GoertzelV24HexagonPairingTargetAwareBoundary L0MinimumMarkedRegion
open L0SewnCircuitCount (source outside)

noncomputable section
set_option autoImplicit false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (O : OpenTangleData V I (Fin 6))
    (initial : Coloring (outside O)) (base : OrbitFace (source O))

/-- Independent facial-tree geometry supplies spanning for this same
marked source witness; no source or exterior is replaced. -/
theorem boundary_spans (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O)) (w : Witness O initial base)
    (forest : ((RotationFaceDual.graph (source O)).induce {f | f ∈ w.faces}).IsAcyclic) :
    ∀ e ∈ FaceRegionDegree.edges (source O) w.faces,
      ∃ v ∈ (source O).endpoints e,
        v ∈ KempeJunctionCutParity.vertices (source O) w.full red blue w.component :=
  KempeTreeRegionRigidity.boundary_spans (source O)
    (PhysicalForkCodeFaces.cubic3_of (source O) sphere.spherical.cubic sphere.vertexRotationCyclic)
    two w.faces forest w.full w.component w.boundary

/-- The native actual region has a unique proper source field once its
boundary and exterior are fixed, for arbitrarily large facial trees. -/
theorem rechoice_eq (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O)) (w : Witness O initial base)
    (forest : ((RotationFaceDual.graph (source O)).induce {f | f ∈ w.faces}).IsAcyclic)
    (D : (source O).EdgeColoring Color) (taitD : (source O).IsTaitEdgeColoring D)
    (fixedBoundary : ∀ e ∈ w.full.kempeComponentSet red blue w.component, D e = w.full e)
    (fixedOutside : ∀ e, e ∉ FaceRegionDegree.edges (source O) w.faces → D e = w.full e) :
    D = w.full :=
  boundary_spanning_rechoice_eq O initial base sphere.spherical.cubic w
    (boundary_spans O initial base sphere two w forest) D taitD fixedBoundary fixedOutside

/-- Any actual current component confined to such a region must share a
literal source edge with its marked component. This includes closed
components and all three colour pairs, without a history-length bound. -/
theorem confined_component_meets_boundary
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O)) (w : Witness O initial base)
    (forest : ((RotationFaceDual.graph (source O)).induce {f | f ∈ w.faces}).IsAcyclic)
    (pair : TaitColorPair)
    (Y : (w.full.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent)
    (confined : ∀ e ∈ w.full.kempeComponentSet pair.colors.1 pair.colors.2 Y,
      e ∈ FaceRegionDegree.edges (source O) w.faces) :
    ∃ e, e ∈ w.full.kempeComponentSet red blue w.component ∧
      e ∈ w.full.kempeComponentSet pair.colors.1 pair.colors.2 Y := by
  apply KempeTreeRegionRigidity.confined_component_meets_boundary (source O)
    (PhysicalForkCodeFaces.cubic3_of (source O) sphere.spherical.cubic sphere.vertexRotationCyclic)
    sphere.spherical.cubic two w.faces forest w.full w.tait w.component w.boundary
    pair.colors.1 pair.colors.2 _ _ _ Y confined
  all_goals cases pair <;> decide +kernel

end
end Mettapedia.GraphTheory.FourColor.L0TreeMinimumRigidity
