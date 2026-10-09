import MettapediaFourColor.BranchedCornerRecognition
import MettapediaFourColor.BranchedCornerPhysicalRepair
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexOccurrence

/-! # Physical repair of a specified smaller colouring in the original map

The facial occurrence supplies the complete branched patch and the exact
exterior boundary. Its reversed port coordinates turn the existing opposite
face return into the positive cycle required by physical noncrossing.
Every colouring of the five-vertex replacement restricts to an initial
exterior field. A finite history changes that field, and exact occurrence
reassembly returns a genuine colouring of the original map, with final
exterior colours read back on its original edges.

The local facial pattern and ambient normal form remain hypotheses. Neither
successive occurrence supply nor an unbounded stopped family follows here.
-/

namespace FourColor.BranchedCornerSourceRepair

open Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24TwoEdgeCutMinimality GoertzelV24WeightedOrbitFaceCorridor
open GoertzelV24MinimalFaceSize GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24ComplementaryShoreBoundaryOrder GoertzelV24DeletedRegionRotationSplice
open GoertzelV24RetainedRegionBoundaryOrder GoertzelV24VertexSideReassembly
open GoertzelV24VertexSidePrimalKempeTrail GoertzelV24CyclicBondBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure
open GoertzelV24SimpleGraphFaceDualConnectedness GoertzelV24FaceDualConnectedness
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity PortTangleKempeHistory

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

local instance sourceRepairEdgeFintype : Fintype G.edgeSet := SimpleGraph.fintypeEdgeSet G
local instance sourceRepairEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

variable (rotation : Data G) (root : G.Dart) (hfaces : MixedDiamond.FaceLengths rotation root)
  (h : BridgelessSphericalCubicMapData rotation.toRotationSystem)
  (hminimum : OrbitFaceMinimumFive rotation.toRotationSystem)
  (hinternal : CubicDualInternallySixConnected G)

abbrev deleted := MixedDiamondPatch.Tangle.Recognition.deleted rotation root
abbrev inside := MixedDiamondPatch.Tangle.Recognition.rootIn rotation root
  (MixedDiamondPatch.Tangle.FaceRecognition.cubic rotation h) hfaces
abbrev occurrence := BranchedCornerRecognition.recognized rotation root hfaces h hminimum hinternal

def order := OpenTangleVertexOccurrence.ports rotation.toRotationSystem (deleted rotation root)
  (inside rotation root hfaces h) BranchedCornerOpen.openPatch
  (occurrence rotation root hfaces h hminimum hinternal)

abbrev outside := OpenTangleVertexOccurrence.outside rotation.toRotationSystem
  (deleted rotation root)
  (inside rotation root hfaces h) BranchedCornerOpen.openPatch
  (occurrence rotation root hfaces h hminimum hinternal) 5

theorem order_eq : order rotation root hfaces h hminimum hinternal =
    BranchedCornerRecognition.iso.boundary.trans
      (MixedDiamondPatch.Tangle.FaceRecognition.ports
        rotation root hfaces h hminimum hinternal) := rfl

theorem outside_eq : outside rotation root hfaces h hminimum hinternal =
    MixedDiamondPatch.Tangle.FaceRecognition.outside
      rotation root hfaces h hminimum hinternal := rfl

private theorem reversed_ports (p : Fin 7) :
    BranchedCornerRecognition.iso.boundary (finRotate 7 p) =
      (finRotate 7).symm (BranchedCornerRecognition.iso.boundary p) := by
  revert p
  decide +kernel

include hfaces h hminimum hinternal in
/-- The complete cyclic boundary is derived from the recognized source,
rather than supplied as an independent repair guard. -/
theorem exterior_cycle (htwo : OrbitFacesTwoSided rotation.toRotationSystem) :
    (order rotation root hfaces h hminimum hinternal).permCongr (finRotate 7) =
      retainedRegionBoundarySuccessor rotation.toRotationSystem
        (deletedRegionKeep (deleted rotation root)) := by
  let seam := MixedDiamondPatch.Tangle.FaceRecognition.ports
    rotation root hfaces h hminimum hinternal
  let next := retainedRegionBoundarySuccessor rotation.toRotationSystem
    (deletedRegionKeep (deleted rotation root))
  let ordered := order rotation root hfaces h hminimum hinternal
  have old := MixedDiamondPatch.Tangle.FaceRecognition.exterior_order
    rotation root hfaces h hminimum hinternal htwo
  apply Equiv.ext
  intro b
  change ordered (finRotate 7 (ordered.symm b)) = next b
  let p := BranchedCornerRecognition.iso.boundary (ordered.symm b)
  have backward := congrArg next (Equiv.congr_fun old (seam ((finRotate 7).symm p)))
  change next (seam (finRotate 7 (seam.symm (seam ((finRotate 7).symm p))))) =
    next (next.symm (seam ((finRotate 7).symm p))) at backward
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at backward
  calc
    ordered (finRotate 7 (ordered.symm b)) =
        seam (BranchedCornerRecognition.iso.boundary (finRotate 7 (ordered.symm b))) := rfl
    _ = seam ((finRotate 7).symm p) := congrArg seam (reversed_ports (ordered.symm b))
    _ = next (seam p) := backward.symm
    _ = next (ordered (ordered.symm b)) := rfl
    _ = next b := congrArg next (ordered.apply_symm_apply b)

def boundary (htwo : OrbitFacesTwoSided rotation.toRotationSystem) :
    CyclicBondBoundaryData rotation.toRotationSystem
      (deletedRegionKeep (deleted rotation root)) where
  length := 7
  two_le_length := by omega
  order := order rotation root hfaces h hminimum hinternal
  successor_eq := exterior_cycle rotation root hfaces h hminimum hinternal htwo

abbrev field := ofOpenTangleData (outside rotation root hfaces h hminimum hinternal)

include hfaces h hminimum hinternal in
theorem physical_noncrossing (htwo : OrbitFacesTwoSided rotation.toRotationSystem)
    (c : PortTangle.Coloring (field rotation root hfaces h hminimum hinternal))
    (proper : IsProper c) :
    KempeMatchingChromogram.Noncrossing
      (PhysicalKempeHistory.orderedMate (field rotation root hfaces h hminimum hinternal)
        (order rotation root hfaces h hminimum hinternal)
        (isCubic_vertexSidePortTangle rotation _ _ h.spherical.cubic) c proper .bluePurple) := by
  have connected : G.Connected := by
    simpa only [rotationPrimalGraph_toRotationSystem_eq] using h.primalConnected
  have dual := orbitFaceInteriorDual_connected rotation.toRotationSystem h.spherical.cubic
    h.primalConnected h.vertexRotationCyclic
  exact PhysicalKempeBoundaryGeometry.orderedMate_noncrossing rotation htwo dual connected
    h.spherical h.spherical.cubic h.vertexRotationCyclic _
    (MixedDiamondPatch.Tangle.FaceRecognition.inside_connected
      rotation root hfaces h hminimum hinternal)
    (boundary rotation root hfaces h hminimum hinternal htwo) _ c proper .bluePurple

abbrev sourceDart (d : _) := OpenTangleVertexOccurrence.darts rotation.toRotationSystem
  (deleted rotation root) (inside rotation root hfaces h) BranchedCornerOpen.openPatch
  (occurrence rotation root hfaces h hminimum hinternal) 5 (composeDartEquiv (.inl d))

include hfaces h hminimum hinternal in
/-- A physical history and the same final exterior field reconstruct an
actual original-map colouring, not merely an unrelated sewn graph. -/
theorem reconstruct_source (htwo : OrbitFacesTwoSided rotation.toRotationSystem)
    (initial : PortTangle.Coloring (field rotation root hfaces h hminimum hinternal))
    (proper : IsProper initial) :
    ∃ (final : PortTangle.Coloring (field rotation root hfaces h hminimum hinternal))
      (result : rotation.toRotationSystem.EdgeColoring Mettapedia.GraphTheory.FourColor.Color),
      History (field rotation root hfaces h hminimum hinternal) initial final ∧ IsProper final ∧
      rotation.toRotationSystem.IsTaitEdgeColoring result ∧
      ∀ d, result (rotation.toRotationSystem.edgeOf
        (sourceDart rotation root hfaces h hminimum hinternal d)) = final.color d := by
  obtain ⟨final,sewn,history,hfinal,hsewn,readback⟩ :=
    BranchedCornerPhysicalRepair.reconstruct_open
      (outside rotation root hfaces h hminimum hinternal)
      (order rotation root hfaces h hminimum hinternal)
      (isCubic_vertexSidePortTangle rotation _ _ h.spherical.cubic) initial proper
      (physical_noncrossing rotation root hfaces h hminimum hinternal htwo)
  obtain ⟨result,hresult,original⟩ := OpenTangleVertexOccurrence.reassemble_colouring
    rotation.toRotationSystem (deleted rotation root) (inside rotation root hfaces h)
    BranchedCornerOpen.openPatch (occurrence rotation root hfaces h hminimum hinternal) 5 sewn hsewn
  exact ⟨final,result,history,hfinal,hresult,fun d =>
    (original (composeDartEquiv (.inl d))).trans (readback d)⟩

include hfaces h hminimum hinternal in
/-- Every specified colouring of the strict five-vertex replacement feeds
the same repair. Initial restriction and final reconstruction retain the
literal exterior observations on their respective actual maps. -/
theorem every_smaller_input (htwo : OrbitFacesTwoSided rotation.toRotationSystem)
    (c : (MixedDiamondPatch.Tangle.FaceReduction.smaller
      rotation root hfaces h hminimum hinternal).EdgeColoring
        Mettapedia.GraphTheory.FourColor.Color)
    (proper : (MixedDiamondPatch.Tangle.FaceReduction.smaller
      rotation root hfaces h hminimum hinternal).IsTaitEdgeColoring c) :
    ∃ (initial final : PortTangle.Coloring (field rotation root hfaces h hminimum hinternal))
      (result : rotation.toRotationSystem.EdgeColoring Mettapedia.GraphTheory.FourColor.Color),
      IsProper initial ∧
      (∀ d, initial.color d = c ((MixedDiamondPatch.Tangle.FaceReduction.smaller
        rotation root hfaces h hminimum hinternal).edgeOf (composeDartEquiv (.inl d)))) ∧
      History (field rotation root hfaces h hminimum hinternal) initial final ∧ IsProper final ∧
      rotation.toRotationSystem.IsTaitEdgeColoring result ∧
      ∀ d, result (rotation.toRotationSystem.edgeOf
        (sourceDart rotation root hfaces h hminimum hinternal d)) = final.color d := by
  obtain ⟨r,_,hr,_,_,restriction⟩ := OpenTangleClosedWitness.restrictOpen
    (MixedDiamondPatch.Tangle.FaceRecognition.outside rotation root hfaces h hminimum hinternal)
    SevenPortTree.piece
    (MixedDiamondPatch.Tangle.FaceRecognition.ports rotation root hfaces h hminimum hinternal).symm
    c proper
  let initial : PortTangle.Coloring (field rotation root hfaces h hminimum hinternal) :=
    ⟨r,hr.1⟩
  have hi : IsProper initial := ⟨hr.2.2,fun d e hv hn => hr.2.1 hv hn⟩
  obtain ⟨final,result,history,hfinal,hresult,readback⟩ :=
    reconstruct_source rotation root hfaces h hminimum hinternal htwo initial hi
  exact ⟨initial,final,result,hi,restriction,history,hfinal,hresult,readback⟩

end
end FourColor.BranchedCornerSourceRepair
