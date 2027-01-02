import Mettapedia.GraphTheory.FourColor.L0WiredCapPatch
import Mettapedia.GraphTheory.FourColor.L0WiredCapSphericalOutside
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexOccurrence
import Mettapedia.GraphTheory.FourColor.CyclicFiveSevenPortConnectivity

/-! # The complementary shore has the derived seven-port order

The face-derived eleven-vertex occurrence has a single boundary return.
Spherical complementary-shore geometry reverses this return. Reflection
preserves noncrossing, so the actual outside matching satisfies the cap
repair's guard in its literal, unreversed coordinates.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapBoundary

open Equiv Equiv.Perm
open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24ComplementaryShoreBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open PortTangleKempeRestriction SevenPortPhysicalNoncrossing L0WiredCapPhysical
open L0WiredCapTrace L0WiredCapPatch
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem noncrossing_reflect (m : Fin 7 → Fin 7) (h : L0WiredCapFinite.Noncrossing m) :
    L0WiredCapFinite.Noncrossing (fun i => (m i.rev).rev) := by
  have reverseCross : ∀ a aa b bb : Fin 7,
      (min a aa < min b bb ∧ min b bb < max a aa ∧ max a aa < max b bb) →
      (min b.rev bb.rev < min a.rev aa.rev ∧
        min a.rev aa.rev < max b.rev bb.rev ∧
        max b.rev bb.rev < max a.rev aa.rev) := by decide +kernel
  intro a b cross
  have reversed := reverseCross a (m a.rev).rev b (m b.rev).rev cross
  exact h b.rev a.rev (by simpa only [Fin.rev_rev] using reversed)

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired (P := diagram),
    ¬ (realization data root cubic closing).imageSide
      ((realization data root cubic closing).dart p.val).snd)
local instance boundaryGraphEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev outsideKeep := deletedRegionKeep (deleted data root)
abbrev ports := OpenTangleVertexOccurrence.ports data.toRotationSystem (deleted data root)
  (insideRoot data root) piece (occurrence data root cubic closing injective exposed)
abbrev positivePorts := (Fin.revPerm (n := 7)).trans
  (ports data root cubic closing injective exposed)
abbrev outer := (ports data root cubic closing injective exposed 0).val

include cubic closing injective in
/-- The actual complement is connected by the seven-port counting law.
Neither an occurrence outside the source nor connectivity is supplied. -/
theorem outside_connected
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V) :
    (G.induce {v | outsideKeep data root v}).Connected := by
  let F := realization data root cubic closing
  have count := F.card_imageSide injective
  simp only [Fintype.card_fin] at count
  have bound := F.crossing_card_le
  have portCount : Fintype.card (PartialCubicDartSeparation.Realization.Unpaired
      (P := diagram)) = 7 := by rw [Fintype.card_subtype]; decide +kernel
  rw [portCount] at bound
  have insideCycle := CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
    regular F.imageSide (Fintype.card_pos_iff.mp (by omega)) (by omega)
  have partition := Fintype.card_subtype_compl F.imageSide
  have result := CyclicFiveSevenPortConnectivity.complement_connected regular cyclic F.imageSide
    insideCycle bound (by omega)
  have eq : {v | ¬ F.imageSide v} = {v | outsideKeep data root v} := by
    refine Set.ext fun v => ?_
    change (¬(realization data root cubic closing).imageSide v) ↔ outsideKeep data root v
    rw [← keep_iff data root cubic closing]
    simp only [keep,deletedSideKeep,not_not]
  rw [eq] at result
  exact result

variable (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
  (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
  (rotation : VertexRotationCyclic data.toRotationSystem)
  (outsideConnected : (G.induce {v | outsideKeep data root v}).Connected)

include sphere two connected rotation outsideConnected in
theorem outside_return (p : Fin 7) :
    retainedRegionBoundarySuccessor data.toRotationSystem (outsideKeep data root)
      (ports data root cubic closing injective exposed p) =
        ports data root cubic closing injective exposed (p-1) := by
  let e := occurrence data root cubic closing injective exposed
  let matching := complementBoundaryAlphaEquiv data.toRotationSystem (deleted data root)
  have code := e.returnCode
  rw [OpenTangleVertexSideReturn.returnCode_eq] at code
  have step (i : Fin 7) :
      retainedRegionBoundarySuccessor data.toRotationSystem (keep data root) (e.boundary i) =
        e.boundary (i+1) := by
    have result := congrArg (fun f => f (e.boundary i)) code
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply,boundary_return] using result.symm
  apply matching.injective
  apply (retainedRegionBoundarySuccessor data.toRotationSystem (keep data root)).injective
  have opposite := boundarySuccessors_opposite_of_planarBond data (deleted data root)
    sphere two connected rotation outsideConnected
    (actual_connected data root cubic closing injective exposed)
    (ports data root cubic closing injective exposed p)
  rw [opposite]
  change e.boundary p =
    retainedRegionBoundarySuccessor data.toRotationSystem (keep data root) (e.boundary (p-1))
  rw [step]
  simp

def boundaryData : SevenPortCyclicBondBoundaryData data.toRotationSystem (outsideKeep data root) where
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
    have finite : ∀ i : Fin 7, (i+1).rev = i.rev-1 := by decide +kernel
    rw [finite]

abbrev outside := reindexed
  (vertexSidePortTangle data (outsideKeep data root)
    (outer data root cubic closing injective exposed))
  (outsideOrder.symm.trans (ports data root cubic closing injective exposed))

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
    OutsideNoncrossing (outside data root cubic closing injective exposed)
      (outside_cubic data root cubic closing injective exposed sphere.cubic) := by
  intro c proper pair
  let T := vertexSidePortTangle data (outsideKeep data root)
    (outer data root cubic closing injective exposed)
  let p := outsideOrder.symm.trans (ports data root cubic closing injective exposed)
  let cubicT := GoertzelV24PhysicalKempeNoncrossingClosure.isCubic_vertexSidePortTangle
    data (outsideKeep data root) (outer data root cubic closing injective exposed) sphere.cubic
  let bd := boundaryData data root cubic closing injective exposed sphere two connected rotation
    outsideConnected
  have nc := orderedPhysicalMate_isNoncrossing data two dual connected sphere sphere.cubic rotation
    (outsideKeep data root) (by
      simpa only [outsideKeep,deletedSideKeep] using
        actual_connected data root cubic closing injective exposed)
    bd (outer data root cubic closing injective exposed) (unindex T p c)
    (L0JunctionPlacement.proper_unindex T p c proper) pair
  have reflected := noncrossing_reflect _ nc
  have same (q : Fin 7) := congrArg (ports data root cubic closing injective exposed).symm
    (mate_unindex T p cubicT c proper pair (outsideOrder q))
  have eq : (fun q =>
      (orderedPhysicalMate bd.order T cubicT (unindex T p c)
        (L0JunctionPlacement.proper_unindex T p c proper) pair q.rev).rev) =
      (fun q => outsideOrder.symm (physicalMate (outside data root cubic closing injective exposed)
        (outside_cubic data root cubic closing injective exposed sphere.cubic) c proper pair
        (outsideOrder q))) := by
    funext q
    simpa only [orderedPhysicalMate,bd,boundaryData,positivePorts,Equiv.trans_apply,
      Equiv.symm_trans_apply,Fin.revPerm_symm,Fin.revPerm_apply,Fin.rev_rev,
      p,outsideOrder.symm_apply_apply,Equiv.symm_apply_apply] using same q
  rw [eq] at reflected
  exact reflected

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapBoundary
