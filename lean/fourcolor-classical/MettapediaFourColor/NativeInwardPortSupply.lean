import MettapediaFourColor.ReversedBoundaryLocal

/-!
# Source-supplied port cases on a peeled native five-cut

The old ports and the inward targets partition the actual ten-cycle.
Consequently every corner without an old port supplies a new outside
port. A real inward edge also seeds the reversed outside circuit.
-/
namespace FourColor.NativeInwardPortSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness GoertzelV24OrbitFaceWalk
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter InducedShoreRotation
open NativeShoreGraphPatch PlanePatchCurvature NativeTriangularDual
open InducedRotationStep BoundaryRotationCorners ReversedBoundaryLocal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

private theorem shore_fintype (cut : ExactSizedCyclicEdgeCut H 5) :
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
      (fun f : OrbitFace R => f ∈ ({f | cut.side f} : Set _)) =
    (inferInstance : Fintype ({f | cut.side f} : Set (OrbitFace R))) := Subsingleton.elim _ _

include sphere degrees in
theorem supply (cut : ExactSizedCyclicEdgeCut H 5)
    (old : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : old.walk.length = 10)
    (d : ((H).induce {f | cut.side f}).Dart) (member : d ∈ old.walk.darts)
    (noPort : ∀ p : BoundaryDart (D).toRotationSystem cut.side,
      p.val.val.fst ≠ d.fst.val) :
    ∃ p : BoundaryDart (D).toRotationSystem (· ∈ exteriorSide D {f | cut.side f} old),
      p.val.val.fst = d.fst.val := by
  have partition := InwardPortRoles.boundary_partition rotation sphere degrees cut old large ten
  have boundaryMember := BoundaryCycleNeighbours.support_boundary D _ old d.fst
    (old.walk.dart_fst_mem_support_of_mem_darts member)
  rw [shore_fintype rotation sphere cut] at boundaryMember
  have whole : d.fst.val ∈
      (boundaryVertices (patchData D _ old).toRotationSystem).image Subtype.val :=
    Finset.mem_image.mpr ⟨d.fst,boundaryMember,rfl⟩
  rw [← partition.2] at whole
  rcases Finset.mem_union.mp whole with oldPort | inward
  · obtain ⟨p,_,same⟩ := Finset.mem_image.mp oldPort
    exact (noPort p same).elim
  · obtain ⟨p,_,same⟩ := Finset.mem_image.mp inward
    refine ⟨⟨⟨p.val.val.symm,p.property⟩,?_⟩,same⟩
    exact not_not_intro p.val.property

include sphere degrees in
theorem seed (cut : ExactSizedCyclicEdgeCut H 5)
    (old : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : old.walk.length = 10)
    (new : BoundaryCycle D (exteriorSide D {f | cut.side f} old))
    (uniqueNew : Function.Injective
      (fun p : BoundaryDart (D).toRotationSystem (· ∈ exteriorSide D {f | cut.side f} old) =>
        p.val.val.fst)) :
    ∃ d ∈ old.walk.darts,
      OnBoundary D (exteriorSide D {f | cut.side f} old) new (ambient _ d).symm := by
  obtain ⟨next,inside,_,_⟩ := ExactFivePeeling.inward rotation sphere degrees cut old large ten
  have count := NativeFiveShorePatch.port_count rotation sphere degrees next
  rw [inside] at count
  have positive : 0 < Fintype.card (BoundaryDart (D).toRotationSystem
      (PlanePatchInwardCut.interiorSide D _ old)) := by
    rw [← Nat.card_eq_fintype_card,count]
    decide
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp positive
  obtain ⟨within,onBoundary⟩ := InwardPortRoles.target_boundary rotation sphere degrees cut old p
  obtain ⟨d,onOuter,source⟩ := Finset.mem_image.mp onBoundary
  have onOld : d ∈ old.walk.darts := by
    have sourceDarts := old.darts
    rw [shore_fintype rotation sphere cut] at sourceDarts
    rw [sourceDarts]
    exact (mem_faceOrbitDarts_iff (inducedData D _ old.outer) old.root d).mpr
      ((mem_orbitFaceDarts_iff (patchData D _ old).toRotationSystem _ d).mp onOuter)
  have based : d.fst.val = p.val.val.snd := congrArg Subtype.val source
  have noPort : ∀ q : BoundaryDart (D).toRotationSystem cut.side,
      q.val.val.fst ≠ d.fst.val := by
    intro q same
    exact InwardPortRoles.target_ne_port rotation sphere degrees cut old p q
      (based.symm.trans same.symm)
  let reversed : BoundaryDart (D).toRotationSystem
      (· ∈ exteriorSide D {f | cut.side f} old) :=
    ⟨⟨p.val.val.symm,p.property⟩,not_not_intro p.val.property⟩
  have entered := new_port D _
    (graph_geometry rotation sphere (NativeFiveSixDual.low degrees)) old new uniqueNew d onOld
    noPort reversed based.symm
  exact ⟨predecessor D _ old d,predecessor_mem D _ old d onOld,entered⟩

end
end FourColor.NativeInwardPortSupply
