import Mettapedia.GraphTheory.FourColor.L0FarPairSourcePatch
import Mettapedia.GraphTheory.FourColor.ComplementaryShoreKempeNoncrossing
import Mettapedia.GraphTheory.FourColor.PortTanglePhysicalReindex
import Mettapedia.GraphTheory.FourColor.VertexShoreKempeTransport
import Mettapedia.GraphTheory.FourColor.L0FarPairWindow

/-! # Native supply of the complete nine-contact blue source window

The stated exposed eleven-vertex source patch has a connected patch side.
Its exact cyclic boundary determines noncrossing for every proper
field on the actual complement, without requiring that complement to be
connected. Contacts are retained individually in their source order.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairSourceNative

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24ComplementaryShoreBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24VertexSideReassembly GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24OrbitFaceTwoSided GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open PortTangleKempeRestriction Compositional.CyclicBoundaryMatching
open Compositional.BoundaryKempeSwitch
open L0FarPairTrace L0FarPairSourcePatch
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root) (injective : Function.Injective (vertex data root))
  (exposed : ∀ p : Realization.Unpaired (P := diagram),
    ¬ (F data root cubic closing).imageSide ((F data root cubic closing).dart p.val).snd)
local instance sourceNativeEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def boundaryData : GoertzelV24CyclicBondBoundary.CyclicBondBoundaryData data.toRotationSystem (keep data root) where
  length := 9
  two_le_length := by decide
  order := (occurrence data root cubic closing injective exposed).boundary
  successor_eq := by
    let e := occurrence data root cubic closing injective exposed
    have code := e.returnCode
    rw [OpenTangleVertexSideReturn.returnCode_eq] at code
    change e.boundary.permCongr (finRotate 9) = retainedRegionBoundarySuccessor data.toRotationSystem (keep data root)
    apply Equiv.ext
    intro b
    obtain ⟨p,rfl⟩ := e.boundary.surjective b
    have result := congrArg (fun f => f (e.boundary p)) code
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply,boundary_return,finRotate_apply] using result

abbrev ports : Fin 9 ≃ BoundaryDart data.toRotationSystem (fun v => ¬keep data root v) :=
  ComplementaryShoreKempeNoncrossing.outsideOrder data (keep data root)
  (boundaryData data root cubic closing injective exposed)
abbrev contactPorts := L0FarPairWindow.contactOrder.trans (ports data root cubic closing injective exposed)
abbrev outer := (ports data root cubic closing injective exposed 0).val
abbrev outside := reindexed
  (vertexSidePortTangle data (fun v => ¬keep data root v) (outer data root cubic closing injective exposed))
  (contactPorts data root cubic closing injective exposed)

theorem ports_val (p : Fin 9) : (ports data root cubic closing injective exposed p).val.val =
    (rawDart data root cubic closing (.inr p)).symm := rfl

theorem outside_cubic (h : data.toRotationSystem.IsCubic) : GoertzelV24PortTangleCutParity.IsCubic (outside data root cubic closing injective exposed) :=
  L0JunctionPlacement.cubic_reindexed _ _ (isCubic_vertexSidePortTangle data
    (fun v => ¬keep data root v) (outer data root cubic closing injective exposed) h)

variable (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
  (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
  (rotation : VertexRotationCyclic data.toRotationSystem)

include sphere two connected rotation in
/-- The geometric patch supplies the nine-contact matching guard for every
current proper outside field, with no outside connectedness assumption. -/
theorem outside_noncrossing
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (c : Coloring (outside data root cubic closing injective exposed)) (proper : IsProper c) pair :
    IsNoncrossingMatching (fun a => L0FarPairWindow.contactOrder
      (physicalMate (outside data root cubic closing injective exposed)
        (outside_cubic data root cubic closing injective exposed sphere.cubic) c proper pair
          (L0FarPairWindow.contactOrder.symm a))) := by
  let T := vertexSidePortTangle data (fun v => ¬keep data root v) (outer data root cubic closing injective exposed)
  let p := contactPorts data root cubic closing injective exposed
  let order := ports data root cubic closing injective exposed
  let cubicT := isCubic_vertexSidePortTangle data (fun v => ¬keep data root v)
    (outer data root cubic closing injective exposed) sphere.cubic
  have nc := ComplementaryShoreKempeNoncrossing.physical_mate_noncrossing data (keep data root)
    two dual connected sphere sphere.cubic rotation (actual_connected data root cubic closing)
    (boundaryData data root cubic closing injective exposed) (outer data root cubic closing injective exposed)
    (unindex T p c) (L0JunctionPlacement.proper_unindex T p c proper) pair
  have eq : (fun a => physicalMateInCoordinates order T cubicT (unindex T p c)
      (L0JunctionPlacement.proper_unindex T p c proper) pair a) =
      (fun a => L0FarPairWindow.contactOrder (physicalMate (outside data root cubic closing injective exposed)
        (outside_cubic data root cubic closing injective exposed sphere.cubic) c proper pair
          (L0FarPairWindow.contactOrder.symm a))) := by
    funext a
    have same := congrArg order.symm (mate_unindex T p cubicT c proper pair (L0FarPairWindow.contactOrder.symm a))
    simpa only [physicalMateInCoordinates,p,order,contactPorts,Equiv.trans_apply,Equiv.symm_apply_apply,
      Equiv.apply_symm_apply] using same
  change IsNoncrossingMatching (fun a => physicalMateInCoordinates order T cubicT (unindex T p c)
    (L0JunctionPlacement.proper_unindex T p c proper) pair a) at nc
  rw [eq] at nc
  exact nc

end
end Mettapedia.GraphTheory.FourColor.L0FarPairSourceNative
