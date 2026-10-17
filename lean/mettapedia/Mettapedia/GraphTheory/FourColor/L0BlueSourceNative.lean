import Mettapedia.GraphTheory.FourColor.L0BlueSourceExposure
import Mettapedia.GraphTheory.FourColor.ComplementaryShoreKempeNoncrossing
import Mettapedia.GraphTheory.FourColor.PortTanglePhysicalReindex
import Mettapedia.GraphTheory.FourColor.VertexShoreKempeTransport
import Mettapedia.GraphTheory.FourColor.L0BlueWindow

/-! # Native supply of the complete nine-contact blue source window

The existing marked source supplies an exposed thirteen-vertex patch.
Its connected patch-side boundary determines noncrossing for every proper
field on the actual complement, without requiring that complement to be
connected. Contacts are retained individually in their source order.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueSourceNative

open Equiv Equiv.Perm SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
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
open L0RedClosingTrace L0BlueSourcePatch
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
abbrev contactPorts := L0BlueWindow.contactOrder.trans (ports data root cubic closing injective exposed)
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
    IsNoncrossingMatching (fun a => L0BlueWindow.contactOrder
      (physicalMate (outside data root cubic closing injective exposed)
        (outside_cubic data root cubic closing injective exposed sphere.cubic) c proper pair
          (L0BlueWindow.contactOrder.symm a))) := by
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
      (fun a => L0BlueWindow.contactOrder (physicalMate (outside data root cubic closing injective exposed)
        (outside_cubic data root cubic closing injective exposed sphere.cubic) c proper pair
          (L0BlueWindow.contactOrder.symm a))) := by
    funext a
    have same := congrArg order.symm (mate_unindex T p cubicT c proper pair (L0BlueWindow.contactOrder.symm a))
    simpa only [physicalMateInCoordinates,p,order,contactPorts,Equiv.trans_apply,Equiv.symm_apply_apply,
      Equiv.apply_symm_apply] using same
  change IsNoncrossingMatching (fun a => physicalMateInCoordinates order T cubicT (unindex T p c)
    (L0JunctionPlacement.proper_unindex T p c proper) pair a) at nc
  rw [eq] at nc
  exact nc

def sourceWord : L0BlueWindow.Contact → Color := fun p =>
  ![purple,purple,purple,purple,red,red,purple,blue,red] (L0BlueWindow.contactOrder p)

def initial (C : data.toRotationSystem.EdgeColoring Color) : Coloring (outside data root cubic closing injective exposed) where
  color d := (VertexShoreKempeTransport.sourceView data (fun v => ¬keep data root v)
    (outer data root cubic closing injective exposed) C).color
      (Sum.map id (contactPorts data root cubic closing injective exposed) d)
  invariant i := (VertexShoreKempeTransport.sourceView data (fun v => ¬keep data root v)
    (outer data root cubic closing injective exposed) C).invariant i

theorem initial_proper (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C) : IsProper (initial data root cubic closing injective exposed C) := by
  have proper := VertexShoreKempeTransport.sourceView_proper data (fun v => ¬keep data root v)
    (outer data root cubic closing injective exposed) C tait
  refine ⟨fun d => proper.1 _,?_⟩
  intro d e vertex ne
  apply proper.2 _ _ vertex
  exact (Sum.map_injective.mpr ⟨Function.injective_id,
    (contactPorts data root cubic closing injective exposed).injective⟩).ne ne

theorem initial_word (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ d, reading data root C d = L0BlueClosingGeometry.colours d) :
    word (initial data root cubic closing injective exposed C) = sourceWord := by
  funext p
  change C (data.toRotationSystem.edgeOf (ports data root cubic closing injective exposed
    (L0BlueWindow.contactOrder p)).val.val) = _
  rw [ports_val]
  have finite : ∀ q : Fin 9, L0BlueClosingGeometry.colours (coordinates (.inr q)) =
      sourceWord (L0BlueWindow.contactOrder.symm q) := by decide +kernel
  exact (congrArg C (data.toRotationSystem.edge_alpha (rawDart data root cubic closing
    (.inr (L0BlueWindow.contactOrder p))))).trans
      ((profile (coordinates (.inr (L0BlueWindow.contactOrder p)))).trans (by
        simpa only [Equiv.symm_apply_apply] using finite (L0BlueWindow.contactOrder p)))

omit closing injective exposed sphere two connected rotation in
/-- The original marked source supplies the exposed nine-contact window.
No favourable future colouring, return guard or matching is assumed. -/
theorem marked_pair_window (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (component : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈ C.kempeComponentSet red blue component ↔
      NestedKempeRegionExchange.Separates data.toRotationSystem (L0MarkedPentagonPair.faces data root) d)
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (small : (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 6)
    (pathPort : reading data root C (1,1) = blue)
    (pathBlue : reading data root C (8,2) = blue)
    (pathRed : reading data root C (9,2) = red)
    (lastPort : reading data root C (10,1) = purple)
    (blueEdge : reading data root C (11,2) = blue) :
    ∃ closing : Closings data root, ∃ inj : Function.Injective (vertex data root),
      ∃ exposure : ∀ p : Realization.Unpaired (P := diagram),
        ¬ (F data root cubic closing).imageSide ((F data root cubic closing).dart p.val).snd,
      (∀ d, reading data root C d = L0BlueClosingGeometry.colours d) ∧
      IsProper (initial data root cubic closing inj exposure C) ∧
      word (initial data root cubic closing inj exposure C) = sourceWord ∧
      ∀ (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
        (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
        (c : Coloring (outside data root cubic closing inj exposure)) (proper : IsProper c) pair,
        IsNoncrossingMatching (fun a => L0BlueWindow.contactOrder
          (physicalMate (outside data root cubic closing inj exposure)
            (outside_cubic data root cubic closing inj exposure sphere.cubic) c proper pair
              (L0BlueWindow.contactOrder.symm a))) := by
  obtain ⟨closing,inj,profile,coreExposure,tip,conn⟩ := L0BlueClosingCore.marked_pair_core data root cubic C tait
    component boundary regular cyclic space sphere two connected rotation first second small pathPort pathBlue pathRed lastPort blueEdge
  let exposure := L0BlueSourceExposure.nine_ports_leave data root cubic closing inj
    (fun d => C (data.toRotationSystem.edgeOf d))
    (fun d => congrArg C (data.toRotationSystem.edge_alpha d)) profile coreExposure conn sphere two connected rotation
  exact ⟨closing,inj,exposure,profile,initial_proper data root cubic closing inj exposure C tait,
    initial_word data root cubic closing inj exposure C profile,
    fun dual c proper pair => outside_noncrossing data root cubic closing inj exposure sphere two connected rotation dual c proper pair⟩

end
end Mettapedia.GraphTheory.FourColor.L0BlueSourceNative
