import MettapediaFourColor.BranchedCornerDiamond
import MettapediaFourColor.PhysicalKempeHistory
import Mettapedia.GraphTheory.FourColor.BranchedCornerOpen
import Mettapedia.GraphTheory.FourColor.PhysicalKempeBoundaryGeometry

/-! # Physical reconstruction of the branched corner

Every proper input exterior colouring reaches a compatible complete patch
witness through a finite history of actual saturated-component switches.
For a spherical shore, cyclic boundary geometry supplies noncrossing; a
Kempe-closed relation is not assumed. Closed sewing reconstructs a genuine
Tait edge colouring and reads back the same final exterior field.

The patch occurrence and its cyclic boundary are still supplied. This is a
universal repair law, not a geometric occurrence-supply or strict-reduction
theorem. It reuses the existing diamond profile certificate.
-/

namespace FourColor.BranchedCornerPhysicalRepair

open Mettapedia.GraphTheory.FourColor
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24OpenTangleComposition
open PortTangleKempeHistory
open BranchedCornerDiamond (sourceField sourceField_proper)
open Mettapedia.GSLT.Ultrainfinite

noncomputable section
variable {V I P : Type} [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P]

/-- A specified input, a finite exterior history, and one joint complete
patch witness. The boundary equality holds simultaneously at every port. -/
theorem repair (T : PortTangle V I P) (order : Fin 7 ≃ P) (cubic : IsCubic T)
    (initial : PortTangle.Coloring T) (proper : IsProper initial)
    (noncrossing : ∀ c (hc : IsProper c), KempeMatchingChromogram.Noncrossing
      (PhysicalKempeHistory.orderedMate T order cubic c hc .bluePurple)) :
    ∃ (final : PortTangle.Coloring T) (k : NearLinearDiamondData.input0001.graph.Coloring Color),
      History T initial final ∧ IsProper final ∧ IsProper (sourceField k) ∧
      (∀ p, word final (order p) = word (sourceField k) p) ∧
      IsProper (BranchedCornerDual.restrict (sourceField k)) ∧
      DiamondInsertionGSLT.semantics.Supports
        NearLinearDiamondRepair.insertionRoute
        (NearLinearDiamondRepair.insertionStart (NearLinearDiamondRepair.fourColors k))
        (NearLinearDiamondRepair.insertionEnd (NearLinearDiamondRepair.fourColors k)) := by
  obtain ⟨hlen,hzero,hsum⟩ := PhysicalKempeHistory.encode_valid T order cubic initial proper
  obtain ⟨k,hpatch,⟨final,history,he⟩,hrestrict,_,insertion⟩ :=
    BranchedCornerDiamond.compatible_repair (PhysicalKempeHistory.encode T order initial)
      hlen hzero hsum (PhysicalKempeHistory.ReachableTrace T order initial)
      (PhysicalKempeHistory.reachable_closed T order cubic initial proper noncrossing)
      ⟨initial,.nil initial,rfl⟩
  refine ⟨final,k,history,history.isProper T proper,hpatch,?_,hrestrict,insertion⟩
  have words := List.ofFn_injective he
  intro p
  exact PhysicalKempeBoundary.palette.symm.injective (congrFun words p)

/-- Sewing consumes the same exterior field selected by the history. All
exterior incidences, including the seam, retain that final field's colours. -/
theorem reconstruct_open (outside : OpenTangleData V I P) (order : Fin 7 ≃ P)
    (cubic : IsCubic (ofOpenTangleData outside))
    (initial : PortTangle.Coloring (ofOpenTangleData outside)) (proper : IsProper initial)
    (noncrossing : ∀ c (hc : IsProper c), KempeMatchingChromogram.Noncrossing
      (PhysicalKempeHistory.orderedMate (ofOpenTangleData outside) order cubic c hc .bluePurple)) :
    ∃ (final : PortTangle.Coloring (ofOpenTangleData outside))
      (result : (outside.composeRotationSystem BranchedCornerOpen.openPatch order.symm).EdgeColoring
        Mettapedia.GraphTheory.FourColor.Color),
      History (ofOpenTangleData outside) initial final ∧ IsProper final ∧
      (outside.composeRotationSystem BranchedCornerOpen.openPatch order.symm).IsTaitEdgeColoring
        result ∧
      ∀ d, result ((outside.composeRotationSystem BranchedCornerOpen.openPatch order.symm).edgeOf
        (composeDartEquiv (.inl d))) = final.color d := by
  obtain ⟨final,k,history,hfinal,hpatch,agreement,_,_⟩ :=
    repair (ofOpenTangleData outside) order cubic initial proper noncrossing
  have houtside : OpenTangleClosedWitness.IsColor outside final.color :=
    ⟨final.invariant,fun hv hn => hfinal.2 _ _ hv hn,hfinal.1⟩
  obtain ⟨result,hresult,readback⟩ := OpenTangleClosedWitness.glueOpen outside
    BranchedCornerOpen.openPatch order.symm final.color (sourceField k).color
    houtside (BranchedCornerOpen.color _ hpatch)
    (fun p => by simpa [word] using agreement (order.symm p))
  exact ⟨final,result,history,hfinal,hresult,readback⟩

section Embedded
open SimpleGraph SimpleGraphDartRotation GoertzelV24CyclicBondBoundary
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24RotationCutDartDecomposition
open GoertzelV24VertexSidePrimalKempeTrail

variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
local instance graphEdgeSetDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

/-- Geometry supplies closure for all finite reachable colourings. Every
proper input on this literal shore therefore admits compatible physical
reconstruction. No independently chosen exterior language is a premise. -/
theorem reconstruct_vertexSide
    (graphData : Data G)
    (htwoSided : OrbitFacesTwoSided graphData.toRotationSystem)
    (hdual : (interiorDualGraph (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (hconnected : G.Connected)
    (hsphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (hcubic : graphData.toRotationSystem.IsCubic)
    (hrotation : VertexRotationCyclic graphData.toRotationSystem)
    (keep : W → Prop) (hcomplement : (G.induce {v | ¬keep v}).Connected)
    (data : CyclicBondBoundaryData graphData.toRotationSystem keep) (hlen : data.length = 7)
    (outer : RetainedDart graphData.toRotationSystem keep)
    (initial : PortTangle.Coloring (vertexSidePortTangle graphData keep outer))
    (proper : IsProper initial) :
    let order := (Equiv.cast (congrArg Fin hlen.symm)).trans data.order
    let outside := OpenTangleData.ofVertexSide graphData.toRotationSystem keep outer
    ∃ (final : PortTangle.Coloring (ofOpenTangleData outside))
      (result : (outside.composeRotationSystem BranchedCornerOpen.openPatch order.symm).EdgeColoring
        Mettapedia.GraphTheory.FourColor.Color),
      History (ofOpenTangleData outside) initial final ∧ IsProper final ∧
      (outside.composeRotationSystem BranchedCornerOpen.openPatch order.symm).IsTaitEdgeColoring
        result ∧
      ∀ d, result ((outside.composeRotationSystem BranchedCornerOpen.openPatch order.symm).edgeOf
        (composeDartEquiv (.inl d))) = final.color d := by
  rcases data with ⟨length,two,order,successor⟩
  dsimp only at hlen
  subst length
  let data : CyclicBondBoundaryData graphData.toRotationSystem keep := ⟨7,two,order,successor⟩
  apply reconstruct_open _ order
    (isCubic_vertexSidePortTangle graphData keep outer hcubic) initial proper
  intro c hc
  exact PhysicalKempeBoundaryGeometry.orderedMate_noncrossing graphData htwoSided hdual
    hconnected hsphere hcubic hrotation keep hcomplement data outer c hc .bluePurple

end Embedded
end
end FourColor.BranchedCornerPhysicalRepair
