import MettapediaFourColor.ReferenceP2Structural
import Mettapedia.GraphTheory.FourColor.L0ConnectedBoundary
import Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndGeometry
import Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndFinish

/-! # The alternating-end geometry in an actual reference counterexample

Connectedness and spherical Euler data supply the boundary return of the
literal exterior. If its reduced end has length four, the original map
therefore supplies the exact eleven-vertex, seven-port occurrence used by
the uniform repair. No connectivity hypothesis on the smaller map is added.

The single marked quadrilateral face supplies its joint word and a
reconstruction, ruling out that branch. General progress is not asserted. The reference
minimal-map structure is due to Gonthier and Werner and the Lean port to
Chris Emery; no original configuration repair is used by these roots.
-/

namespace FourColor.ReferenceP2EvenEnd

open Mettapedia.GraphTheory.FourColor
open ReferenceRotationRealization ReferenceP2Exterior
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24FaceDualConnectedness
open PhysicalForkCodeFaces

noncomputable section
attribute [local instance] Classical.propDecidable Classical.typeDecidableEq
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Fintype D] [DecidableEq D] (G : Hypermap D)
  (minimal : G.MinimalCounterExample) (point : D)
  (first : G.arity point=5) (second : G.arity (G.edge point)=5)

abbrev O := exterior G minimal point first second

theorem boundary_return :
    L0ShoreBoundary.shoreReturn (O G minimal point first second) (Equiv.refl (Fin 6)) =
      L0ShoreBoundary.cycle⁻¹ :=
  L0ConnectedBoundary.reversed_return _ _
    (L0ExteriorConnectivity.connected _ (expanded_simple G minimal point first second)
      (expanded_class G minimal point first second).spherical.cubic
      (expanded_cyclic G minimal point first second))
    (smaller_class G minimal point first second)

theorem end_period_from_four
    (four : ((smaller G minimal point first second).faceOrbit
      (composeDartEquiv (.inl (.inr 5)))).card=4) :
    ((expanded G minimal point first second).phi^5)
        (L0QuadrilateralEndGeometry.coreDart (O G minimal point first second) (.inr 0)) =
      L0QuadrilateralEndGeometry.coreDart (O G minimal point first second) (.inr 0) :=
  L0QuadrilateralEndGeometry.period_of_reduced_end_four _
    (boundary_return G minimal point first second) four

/-- Original reference minimality supplies noncollision and every outgoing
port of this end patch. The face length is the only additional local input. -/
theorem quadrilateral_end_occurrence
    (four : ((smaller G minimal point first second).faceOrbit
      (composeDartEquiv (.inl (.inr 5)))).card=4) :
    Nonempty (OpenTangleIsomorphism.Iso L0QuadrilateralEndGeometry.openPiece
      (ofVertexSide (expanded G minimal point first second)
        (L0QuadrilateralEndGeometry.keep (O G minimal point first second))
        (L0QuadrilateralEndGeometry.insideRoot (O G minimal point first second)))) := by
  let sphere := expanded_class G minimal point first second
  let cubic := cubic3_of _ sphere.spherical.cubic sphere.vertexRotationCyclic
  have room : 17 ≤ Fintype.card
      (L0PentagonPairRecognition.OutsideVertex (backing G minimal point)
        (markedDart G minimal point) ⊕ Fin 8) := by
    have count := Fintype.card_congr (sourceVertices G minimal point first second)
    have twenty := minimal_twenty_vertices G minimal point
    omega
  exact L0QuadrilateralEndGeometry.actual_occurrence _ cubic
    (expanded_simple G minimal point first second)
    (end_period_from_four G minimal point first second four)
    (L0ExteriorConnectivity.original_regular _ (expanded_simple G minimal point first second)
      sphere.spherical.cubic)
    (ReferenceP2Structural.expanded_internal_six G minimal point first second) room

/-- In a reference minimal counterexample, the marked side cannot be just
the reduced quadrilateral end. Its actual word and repair are derived from
the same full source colouring and original internal-six geometry. -/
theorem no_single_quadrilateral
    (initial : GoertzelV24PortTangleGluing.PortTangle.Coloring
      (ReferenceP2Exterior.outside G minimal point first second))
    (baseFace : GoertzelV24FaceOrbitIncidence.OrbitFace (smaller G minimal point first second))
    (w : L0MinimumMarkedRegion.Witness (O G minimal point first second) initial baseFace)
    (four : ((smaller G minimal point first second).faceOrbit
      (composeDartEquiv (.inl (.inr 5)))).card=4)
    (single : w.faces={L0MinimumEndFaces.sector (O G minimal point first second) 5}) : False := by
  let T := O G minimal point first second
  let sphere := expanded_class G minimal point first second
  let cubic := cubic3_of _ sphere.spherical.cubic sphere.vertexRotationCyclic
  have period := end_period_from_four G minimal point first second four
  have room : 17 ≤ Fintype.card
      (L0PentagonPairRecognition.OutsideVertex (backing G minimal point)
        (markedDart G minimal point) ⊕ Fin 8) := by
    have count := Fintype.card_congr (sourceVertices G minimal point first second)
    have twenty := minimal_twenty_vertices G minimal point
    omega
  obtain ⟨injective,exposed⟩ := L0QuadrilateralEndGeometry.recognized T cubic
    (expanded_simple G minimal point first second) period
    (L0ExteriorConnectivity.original_regular T (expanded_simple G minimal point first second)
      sphere.spherical.cubic)
    (ReferenceP2Structural.expanded_internal_six G minimal point first second) room
  let oldSphere := smaller_class G minimal point first second
  obtain ⟨C,tait⟩ := L0QuadrilateralEndFinish.single_face_reconstructs T cubic
    (expanded_simple G minimal point first second) period injective exposed sphere
    initial baseFace w
    (cubic3_of _ oldSphere.spherical.cubic oldSphere.vertexRotationCyclic)
    (GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided _ oldSphere)
    single
  obtain ⟨reconstructed,proper,_⟩ := L0PentagonPairRecognition.reassemble_colouring
    (backing G minimal point) (markedDart G minimal point)
    (minimal_backed_class G minimal point) (minimal_cyclic_five G minimal point)
    (ReferenceP2Exterior.room G minimal point) (first_five G minimal point first)
    (second_five G minimal point second) C tait
  exact (minimal_graphbacked G minimal point).notColorable ⟨reconstructed,proper⟩

end
end FourColor.ReferenceP2EvenEnd
