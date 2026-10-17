import Mettapedia.GraphTheory.FourColor.L0BlueClosingPatch
import Mettapedia.GraphTheory.FourColor.Compositional.AlternatingLensTransport
import Mettapedia.GraphTheory.FourColor.PortTanglePhysicalReindex
import Mettapedia.GraphTheory.FourColor.PortTangleCircuitMultigraph
import Mettapedia.GraphTheory.FourColor.VertexShoreKempeTransport
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexOccurrence

/-! # The actual eight-port outside of the blue closing core

The exposed twelve-vertex occurrence supplies a complete dart interface.
Spherical complementary-shore geometry derives its cyclic port order and
noncrossing for every actual proper outside field. The last old-path
vertex remains in this outside, retaining possible return attachments.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingBoundary

open Equiv Equiv.Perm
open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24ComplementaryShoreBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24VertexSideReassembly
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePrimalKempeGraph
open PortTangleKempeRestriction Compositional Compositional.CyclicBoundaryMatching
open Compositional.BoundaryKempeSwitch
open L0RedClosingTrace L0BlueClosingPatch
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem noncrossing_reflect {n : Nat} (m : Fin n → Fin n) (h : CyclicBoundaryMatching.IsNoncrossingMatching m) :
    CyclicBoundaryMatching.IsNoncrossingMatching (fun i => (m i.rev).rev) := by
  have reverseCross : ∀ a aa b bb : Fin n,
      ChordsCross a aa b bb → ChordsCross a.rev aa.rev b.rev bb.rev := by
    intro a aa b bb crossed
    unfold ChordsCross at crossed ⊢
    simp only [Fin.val_rev]
    omega
  intro a b cross
  have reversed := reverseCross a (m a.rev).rev b (m b.rev).rev cross
  exact h a.rev b.rev (by simpa only [Fin.rev_rev] using reversed)

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired (P := L0BlueClosingCore.core),
    ¬ (F data root cubic closing).imageSide
      ((F data root cubic closing).dart p.val).snd)
local instance boundaryGraphEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev outsideKeep := deletedRegionKeep (deleted data root)
abbrev ports := OpenTangleVertexOccurrence.ports data.toRotationSystem (deleted data root)
  (insideRoot data root cubic closing) piece (occurrence data root cubic closing injective exposed)
abbrev positivePorts := (Fin.revPerm (n := 8)).trans
  (ports data root cubic closing injective exposed)
abbrev outer := (ports data root cubic closing injective exposed 0).val

variable (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
  (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
  (rotation : VertexRotationCyclic data.toRotationSystem)
  (outsideConnected : (G.induce {v | outsideKeep data root v}).Connected)

include sphere two connected rotation outsideConnected in
theorem outside_return (p : Fin 8) :
    retainedRegionBoundarySuccessor data.toRotationSystem (outsideKeep data root)
      (ports data root cubic closing injective exposed p) =
        ports data root cubic closing injective exposed (p-1) := by
  let e := occurrence data root cubic closing injective exposed
  let matching := complementBoundaryAlphaEquiv data.toRotationSystem (deleted data root)
  have code := e.returnCode
  rw [OpenTangleVertexSideReturn.returnCode_eq] at code
  have step (i : Fin 8) :
      retainedRegionBoundarySuccessor data.toRotationSystem (keep data root) (e.boundary i) =
        e.boundary (i+1) := by
    have result := congrArg (fun f => f (e.boundary i)) code
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply,boundary_return] using result.symm
  apply matching.injective
  apply (retainedRegionBoundarySuccessor data.toRotationSystem (keep data root)).injective
  have opposite := boundarySuccessors_opposite_of_planarBond data (deleted data root)
    sphere two connected rotation outsideConnected
    (actual_connected data root cubic closing)
    (ports data root cubic closing injective exposed p)
  rw [opposite]
  change e.boundary p =
    retainedRegionBoundarySuccessor data.toRotationSystem (keep data root) (e.boundary (p-1))
  rw [step]
  simp

def boundaryData : GoertzelV24CyclicBondBoundary.CyclicBondBoundaryData data.toRotationSystem (outsideKeep data root) where
  length := 8
  two_le_length := by decide
  order := positivePorts data root cubic closing injective exposed
  successor_eq := by
    apply Equiv.ext
    intro b
    obtain ⟨p,rfl⟩ := (positivePorts data root cubic closing injective exposed).surjective b
    simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,finRotate_apply]
    change ports data root cubic closing injective exposed (p+1).rev =
      retainedRegionBoundarySuccessor data.toRotationSystem (outsideKeep data root)
        (ports data root cubic closing injective exposed p.rev)
    rw [outside_return data root cubic closing injective exposed sphere two connected rotation
      outsideConnected]
    have finite : ∀ i : Fin 8, (i+1).rev = i.rev-1 := by decide +kernel
    rw [finite]

abbrev outside := reindexed
  (vertexSidePortTangle data (outsideKeep data root)
    (outer data root cubic closing injective exposed))
  (ports data root cubic closing injective exposed)

theorem outside_cubic (h : data.toRotationSystem.IsCubic) :
    GoertzelV24PortTangleCutParity.IsCubic (outside data root cubic closing injective exposed) :=
  L0JunctionPlacement.cubic_reindexed _ _
    (GoertzelV24PhysicalKempeNoncrossingClosure.isCubic_vertexSidePortTangle
      data (outsideKeep data root) (outer data root cubic closing injective exposed) h)

include sphere two connected rotation outsideConnected in
/-- Spherical separation supplies the matching guard in the literal
unreflected cap coordinates for every current proper outside field. -/
theorem outside_noncrossing
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected) :
    ∀ (c : Coloring (outside data root cubic closing injective exposed)) (proper : IsProper c) pair,
      IsNoncrossingMatching (physicalMate (outside data root cubic closing injective exposed)
        (outside_cubic data root cubic closing injective exposed sphere.cubic) c proper pair) := by
  intro c proper pair
  let T := vertexSidePortTangle data (outsideKeep data root)
    (outer data root cubic closing injective exposed)
  let p := ports data root cubic closing injective exposed
  let cubicT := GoertzelV24PhysicalKempeNoncrossingClosure.isCubic_vertexSidePortTangle
    data (outsideKeep data root) (outer data root cubic closing injective exposed) sphere.cubic
  let bd := boundaryData data root cubic closing injective exposed sphere two connected rotation
    outsideConnected
  have nc := physicalMateInCoordinates_isNoncrossing data two dual connected sphere sphere.cubic rotation
    (outsideKeep data root) (by
      simpa only [outsideKeep,deletedSideKeep] using
        actual_connected data root cubic closing)
    (by change 2 ≤ 8; decide) bd.order bd.successor_eq (outer data root cubic closing injective exposed) (unindex T p c)
    (L0JunctionPlacement.proper_unindex T p c proper) pair
  have reflected := noncrossing_reflect _ nc
  have same (q : Fin 8) := congrArg (ports data root cubic closing injective exposed).symm
    (mate_unindex T p cubicT c proper pair q)
  have eq : (fun q =>
      (physicalMateInCoordinates bd.order T cubicT (unindex T p c)
        (L0JunctionPlacement.proper_unindex T p c proper) pair q.rev).rev) =
      (fun q => physicalMate (outside data root cubic closing injective exposed)
        (outside_cubic data root cubic closing injective exposed sphere.cubic) c proper pair q) := by
    funext q
    simpa only [physicalMateInCoordinates,bd,boundaryData,positivePorts,Equiv.trans_apply,
      Equiv.symm_trans_apply,Fin.revPerm_symm,Fin.revPerm_apply,Fin.rev_rev,
      p,Equiv.symm_apply_apply] using same q
  change IsNoncrossingMatching (fun q : Fin 8 =>
    (physicalMateInCoordinates bd.order T cubicT (unindex T p c)
      (L0JunctionPlacement.proper_unindex T p c proper) pair q.rev).rev) at reflected
  rw [eq] at reflected
  exact reflected

def sourceWord : Fin 8 → Color := ![purple,purple,purple,purple,red,red,red,red]

theorem ports_val (p : Fin 8) : (ports data root cubic closing injective exposed p).val.val =
    (rawDart data root cubic closing (.inr p)).symm :=
  complementBoundaryAlphaEquiv_symm_val data.toRotationSystem (deleted data root)
    ((occurrence data root cubic closing injective exposed).boundary p)

def initial (C : data.toRotationSystem.EdgeColoring Color) :
    Coloring (outside data root cubic closing injective exposed) where
  color d := (VertexShoreKempeTransport.sourceView data (outsideKeep data root)
    (outer data root cubic closing injective exposed) C).color
    (Sum.map id (ports data root cubic closing injective exposed) d)
  invariant i := (VertexShoreKempeTransport.sourceView data (outsideKeep data root)
    (outer data root cubic closing injective exposed) C).invariant i

theorem initial_internal (C : data.toRotationSystem.EdgeColoring Color)
    (i : InternalDart data.toRotationSystem (outsideKeep data root)) :
    (initial data root cubic closing injective exposed C).color (.inl i) =
      C (data.toRotationSystem.edgeOf i.val.val) := rfl

theorem initial_proper (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C) :
    IsProper (initial data root cubic closing injective exposed C) := by
  have proper := VertexShoreKempeTransport.sourceView_proper data (outsideKeep data root)
    (outer data root cubic closing injective exposed) C tait
  refine ⟨fun d => proper.1 _,?_⟩
  intro d e vertex ne
  apply proper.2 _ _ vertex
  exact (Sum.map_injective.mpr ⟨Function.injective_id,
    (ports data root cubic closing injective exposed).injective⟩).ne ne

theorem initial_word (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ d, reading data root C d = L0BlueClosingGeometry.colours d) :
    word (initial data root cubic closing injective exposed C) = sourceWord := by
  funext p
  change C (data.toRotationSystem.edgeOf (ports data root cubic closing injective exposed p).val.val) = _
  rw [ports_val]
  have expected : ∀ p : Fin 8,
      L0BlueClosingGeometry.colours (L0BlueClosingCore.coreSlot (coordinates (.inr p))) = sourceWord p := by
    decide +kernel
  exact (congrArg C (data.toRotationSystem.edge_alpha (rawDart data root cubic closing (.inr p)))).trans
    ((profile (L0BlueClosingCore.coreSlot (coordinates (.inr p)))).trans (expected p))

abbrev contact (p : Fin 8) := (outside data root cubic closing injective exposed).vert (.inr p)
abbrev joined (c : Coloring (outside data root cubic closing injective exposed)) :=
  AlternatingLens.attached
    (primalKempeGraph (outside data root cubic closing injective exposed) c .redPurple)
    (contact data root cubic closing injective exposed)

include sphere two connected rotation outsideConnected in
/-- The native geometric outside, with one current complete field, supplies
the closed lens from the two stated joint readings. Relating these readings
to permanent avoidance in the original six-port exterior is separate. -/
theorem locks_supply_lens
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (c : Coloring (outside data root cubic closing injective exposed)) (proper : IsProper c)
    (shape : word c = sourceWord)
    (first : (joined data root cubic closing injective exposed c false).Reachable
        (contact data root cubic closing injective exposed 2) (contact data root cubic closing injective exposed 5) ∧
      (joined data root cubic closing injective exposed c false).Reachable
        (contact data root cubic closing injective exposed 6) (contact data root cubic closing injective exposed 7))
    (second : (joined data root cubic closing injective exposed c true).Reachable
        (contact data root cubic closing injective exposed 4) (contact data root cubic closing injective exposed 7) ∧
      (joined data root cubic closing injective exposed c true).Reachable
        (contact data root cubic closing injective exposed 5) (contact data root cubic closing injective exposed 6)) :
    ∀ q, (joined data root cubic closing injective exposed c false).Reachable
      (contact data root cubic closing injective exposed 3) (contact data root cubic closing injective exposed q) ↔
        q = 3 ∨ q = 4 := by
  let E := outside data root cubic closing injective exposed
  let cubicE := outside_cubic data root cubic closing injective exposed sphere.cubic
  have active (p : Fin 8) : pairActiveDart c .redPurple (.inr p) := by
    change pairActiveColor .redPurple (word c p)
    rw [shape]
    have finite : ∀ p, pairActiveColor .redPurple (sourceWord p) := by
      unfold pairActiveColor Color.twoColor
      decide +kernel
    exact finite p
  apply AlternatingLens.actual_locks_force_closed_lens
    (primalKempeGraph E c .redPurple) (contact data root cubic closing injective exposed)
    (physicalMate E cubicE c proper .redPurple)
    (physicalMate_involutive E cubicE c proper .redPurple)
  · intro p q
    have actual := PortTangleCircuitMultigraph.port_reach_iff E c .redPurple cubicE proper p q
      (active p) (active q)
    rw [PortTangleCircuitMultigraph.reach_iff] at actual
    exact actual
  · intro p
    exact physicalMate_ne_of_active E cubicE c proper .redPurple p (active p)
  · exact outside_noncrossing data root cubic closing injective exposed sphere two connected rotation
      outsideConnected dual c proper .redPurple
  · exact first
  · exact second

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingBoundary
