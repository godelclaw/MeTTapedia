import Mettapedia.GraphTheory.FourColor.L0WiredCapPhysical
import Mettapedia.GraphTheory.FourColor.SevenPortPhysicalNoncrossing
import Mettapedia.GraphTheory.FourColor.PortTanglePhysicalReindex

/-! # A spherical shore supplies the cap's outside matching guard

The seven port names are transported from the actual retained boundary
successor. Spherical separation supplies noncrossing for every current
proper outside colouring. No successful exchange or outside matching is
part of the supplied geometric data. Recognizing this decomposition in a
native L0 exterior remains a separate obligation.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapSphericalOutside

open SimpleGraph SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSideOpenTangle
open GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity PortTangleKempeRestriction
open GoertzelV24PortTanglePhysicalKempeClosure
open L0WiredCapPhysical SevenPortPhysicalNoncrossing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
local instance graphEdgeSetDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

variable (graphData : Data G) (keep : V → Prop)
  (outer : RetainedDart graphData.toRotationSystem keep)
  (data : SevenPortCyclicBondBoundaryData graphData.toRotationSystem keep)

def ports := outsideOrder.symm.trans data.order
abbrev outside := reindexed (vertexSidePortTangle graphData keep outer)
  (ports graphData keep data)

theorem outside_cubic (cubic : graphData.toRotationSystem.IsCubic) :
    IsCubic (outside graphData keep outer data) :=
  L0JunctionPlacement.cubic_reindexed _ _
    (GoertzelV24PhysicalKempeNoncrossingClosure.isCubic_vertexSidePortTangle
      graphData keep outer cubic)

/-- The universal matching guard follows from the actual spherical shore
and ordered boundary. It is not an assumption about favourable colourings. -/
theorem outside_noncrossing
    (twoSided : OrbitFacesTwoSided graphData.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (connected : G.Connected)
    (sphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (cubic : graphData.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic graphData.toRotationSystem)
    (complement : (G.induce {v | ¬keep v}).Connected) :
    OutsideNoncrossing (outside graphData keep outer data)
      (outside_cubic graphData keep outer data cubic) := by
  intro c proper pair
  let T := vertexSidePortTangle graphData keep outer
  let cubicT := GoertzelV24PhysicalKempeNoncrossingClosure.isCubic_vertexSidePortTangle
    graphData keep outer cubic
  let p := ports graphData keep data
  have nc := orderedPhysicalMate_isNoncrossing graphData twoSided dual connected
    sphere cubic rotation keep complement data outer (unindex T p c)
    (L0JunctionPlacement.proper_unindex T p c proper) pair
  have same (q : Fin 7) := congrArg data.order.symm
    (mate_unindex T p cubicT c proper pair (outsideOrder q))
  have eq :
      (fun q => outsideOrder.symm (physicalMate (outside graphData keep outer data)
        (outside_cubic graphData keep outer data cubic) c proper pair (outsideOrder q))) =
      orderedPhysicalMate data.order T cubicT (unindex T p c)
        (L0JunctionPlacement.proper_unindex T p c proper) pair := by
    funext q
    simpa [p,ports,outside,T,orderedPhysicalMate] using (same q).symm
  rw [eq]
  exact nc

/-- The actual spherical shore supplies every outside matching guard
consumed by repair. Neither an intermediate field nor its successful
component choices occur in the geometric hypotheses. -/
theorem reaches_ready
    (twoSided : OrbitFacesTwoSided graphData.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (connected : G.Connected)
    (sphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (cubic : graphData.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic graphData.toRotationSystem)
    (complement : (G.induce {v | ¬keep v}).Connected)
    (c : Coloring (composite (outside graphData keep outer data))) (proper : IsProper c)
    (boundary : ∀ i, L0WiredCapTangle.field
      (restrict₁ L0WiredCapTangle.cap (outside graphData keep outer data) c)
      (L0WiredCapSource.boundaryEdge i) = L0WiredCapSource.alternating i)
    (path : FullereneL0ColourContract.OldExtension
      (L0RimCoclosure.orderedWord nativeOrder c) ![purple,blue,red]) :
    ∃ d, PortTangleKempeHistory.History
        (composite (outside graphData keep outer data)) c d ∧ IsProper d ∧
      L0RimCoclosure.Ready (L0RimCoclosure.orderedWord nativeOrder d) :=
  alternating_cap_reaches_ready (outside graphData keep outer data)
    (outside_cubic graphData keep outer data cubic)
    (outside_noncrossing graphData keep outer data twoSided dual connected
      sphere cubic rotation complement) c proper boundary path

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapSphericalOutside
