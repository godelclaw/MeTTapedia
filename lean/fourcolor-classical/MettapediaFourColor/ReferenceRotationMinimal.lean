import MettapediaFourColor.ReferenceRotationGeometry
import Mettapedia.GraphTheory.FourColor.SphericalCubicEndpointSimplicity
import Mettapedia.GraphTheory.FourColor.RotationSystemExactTransport
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalColorTransport
import Mettapedia.GraphTheory.FourColor.GoertzelV24FourEdgeCutGluing

/-! # Reference minimality supplies the geometric counterexample class

The original node/edge quotient realization is simple because its faces have
length at least five. Exact graph backing transports the same source class.
Its actual smaller-colouring witnesses give vertex minimality, so the existing
two-, three- and four-edge reconstruction arguments supply cyclic-five
connectivity. No catalogue certificate or complete Four Colour theorem is used.
-/

namespace FourColor.ReferenceRotationRealization

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalEdgePresentation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Fintype D] [DecidableEq D] (G : Hypermap D)
  (minimal : G.MinimalCounterExample) (point : D)

abbrev minimalRotation := rotation G minimal.plain (minimal_loopless G minimal) point

theorem minimal_simple : Function.Injective (minimalRotation G minimal point).endpoints := by
  apply SphericalCubicEndpointSimplicity.endpoints_injective _ (minimal_mapClass G point minimal)
  intro d
  rw [faceOrbit_card]
  have lower := minimal.pentagonal d
  omega

omit [DecidableEq D] in
/-- Euler's identity and the exact face partition supply room outside a
pentagon pair. This is a geometric bound, independent of reducibility. -/
theorem minimal_twenty_vertices (minimal : G.MinimalCounterExample) (point : D) :
    20 ≤ Fintype.card (Orbit G.node) := by
  classical
  let R := minimalRotation G minimal point
  have sphere := minimal_mapClass G point minimal
  have darts := R.card_darts_eq_three_times_card_vertices sphere.spherical.cubic
  have edges := R.card_darts_eq_twice_card_edges
  have euler := sphere.spherical.euler
  have lower (face : OrbitFace R) : 5 ≤ (orbitFaceDarts R face).card := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R face
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    change 5 ≤ ((minimalRotation G minimal point).faceOrbit d).card
    rw [faceOrbit_card]
    exact minimal.pentagonal d
  have sumLower : 5 * Fintype.card (OrbitFace R) ≤
      ∑ face : OrbitFace R, (orbitFaceDarts R face).card := by
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) (fun face _ => lower face))
  rw [sum_card_orbitFaceDarts_eq_card_darts] at sumLower
  change Fintype.card D = 3 * Fintype.card (Orbit G.node) at darts
  change Fintype.card D = 2 * Fintype.card (Orbit G.edge) at edges
  change (Fintype.card (Orbit G.node) : Int) - Fintype.card (Orbit G.edge) +
    Fintype.card (OrbitFace R) = 2 at euler
  change 5 * Fintype.card (OrbitFace R) ≤ Fintype.card D at sumLower
  omega

local instance minimalPrimalAdj : DecidableRel
    (rotationPrimalGraph (minimalRotation G minimal point)).Adj := Classical.decRel _

abbrev minimalGraphData :=
  graphData (minimalRotation G minimal point) (minimal_simple G minimal point)

theorem minimal_backed_class :
    BridgelessSphericalCubicMapData (minimalGraphData G minimal point).toRotationSystem :=
  RotationSystemExactTransport.mapClass (minimalRotation G minimal point)
    (minimalGraphData G minimal point).toRotationSystem
    (primalDartEquiv _ (minimal_simple G minimal point)) (Equiv.refl _)
    (primalDartEquiv_alpha _ _) (fun _ => rfl) (primalDartEquiv_rho _ _)
    (minimal_mapClass G point minimal)

/-- The reference's minimality provides the stronger physical induction
interface through actual reconstructed edge-colouring witnesses. -/
def minimal_graphbacked :
    GraphBackedVertexMinimalTaitCounterexample (minimalGraphData G minimal point) where
  toBridgelessSphericalCubicMapData := minimal_backed_class G minimal point
  facesTwoSided :=
    GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided _
      (minimal_backed_class G minimal point)
  notColorable := by
    rintro ⟨c, tait⟩
    apply minimal_not_tait G point minimal
    let e : (minimalRotation G minimal point).edgeAdjacencyGraph ≃g
        (minimalGraphData G minimal point).toRotationSystem.edgeAdjacencyGraph := by
      rw [GoertzelV24SimpleGraphTaitBridge.toRotationSystem_edgeAdjacencyGraph_eq_lineGraph]
      exact GoertzelV24RotationSystemPrimalColorTransport.edgeAdjacencyIso _
        (minimal_simple G minimal point)
    exact ⟨c.comp e.toHom, fun edge => tait (e edge)⟩
  smallerColorable candidate strict sphere :=
    minimal_smaller_tait G candidate minimal point sphere strict

/-- Cyclic-five is derived from the existing compatible small-cut repairs,
not identified definitionally with the reference's Birkhoff-ring predicate. -/
theorem minimal_cyclic_five :
    CyclicallyFiveEdgeConnected (rotationPrimalGraph (minimalRotation G minimal point)) :=
  GoertzelV24FourEdgeCutGluing.cyclicallyFiveEdgeConnected_of_vertexMinimalTaitCounterexample
    (minimalGraphData G minimal point) (minimal_graphbacked G minimal point)

end
end FourColor.ReferenceRotationRealization
