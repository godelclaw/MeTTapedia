import MettapediaFourColor.NativeFivePortRoles
import MettapediaFourColor.FivePortPositions

/-!
# Both five-port interfaces of an actual native ten-cycle

The sorted marked positions enumerate the original outer cut darts.
The remaining positions enumerate actual inward cut darts, read at their
original targets on the row. Both maps are bijections and retain the
literal original endpoints. Cyclic first-return compatibility is separate.
-/
namespace FourColor.NativeFivePortInterfaces

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness GoertzelV24OrbitFaceWalk
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual
open NativeShoreGraphPatch PlanePatchCurvature InducedShoreRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

set_option backward.isDefEq.respectTransparency false in
theorem boundary_support {U : Type} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} [DecidableRel J.Adj] (datum : Data J) (side : Set U)
    (boundary : BoundaryCycle datum side) (v : side)
    (member : v ∈ boundaryVertices (patchData datum side boundary).toRotationSystem) :
    v ∈ boundary.walk.support := by
  obtain ⟨d,onOuter,based⟩ := Finset.mem_image.mp member
  have onFace := (mem_orbitFaceDarts_iff (patchData datum side boundary).toRotationSystem
    _ d).mp onOuter
  change dartOrbitFace (inducedData datum side boundary.outer).toRotationSystem d =
    dartOrbitFace (inducedData datum side boundary.outer).toRotationSystem boundary.root at onFace
  have sameFinite :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun v : U => v ∈ side) = (inferInstance : Fintype side) := Subsingleton.elim _ _
  have actualDarts := boundary.darts
  rw [sameFinite] at actualDarts
  have onWalk : d ∈ boundary.walk.darts := by
    rw [actualDarts]
    apply (mem_faceOrbitDarts_iff (inducedData datum side boundary.outer) boundary.root d).mpr
    exact onFace
  exact based ▸ boundary.walk.dart_fst_mem_support_of_mem_darts onWalk

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere

variable (cut : ExactSizedCyclicEdgeCut (graph rotation sphere) 5)
  (boundary : BoundaryCycle (data rotation sphere (NativeFiveSixDual.low degrees))
    {f | cut.side f}) (ten : boundary.walk.length = 10)

local notation "mask" => NativeFivePortRoles.mask rotation sphere degrees cut boundary ten
local notation "five" => NativeFivePortRoles.five rotation sphere degrees cut boundary ten
local notation "row" => NativeFivePortRoles.point rotation sphere degrees cut boundary ten

theorem outer_exists (i : Fin 5) :
    ∃ p : BoundaryDart (D).toRotationSystem cut.side,
      row (FivePortLayerWitness.position (mask).val true i) = p.val.val.fst :=
  (NativeFivePortRoles.bit_iff rotation sphere degrees cut boundary ten _).mp
    (FivePortPositions.selected mask five true i)

def outerPort (i : Fin 5) : BoundaryDart (D).toRotationSystem cut.side :=
  (outer_exists rotation sphere degrees cut boundary ten i).choose

theorem outer_at (i : Fin 5) :
    row (FivePortLayerWitness.position (mask).val true i) =
      (outerPort rotation sphere degrees cut boundary ten i).val.val.fst :=
  (outer_exists rotation sphere degrees cut boundary ten i).choose_spec

theorem outer_bijective :
    Function.Bijective (outerPort rotation sphere degrees cut boundary ten) := by
  constructor
  · intro i j same
    apply FivePortPositions.injective mask five true
    apply NativeFivePortRoles.at_injective rotation sphere degrees cut boundary ten
    exact (outer_at rotation sphere degrees cut boundary ten i).trans
      ((congrArg (fun p : BoundaryDart (D).toRotationSystem cut.side => p.val.val.fst) same).trans
        (outer_at rotation sphere degrees cut boundary ten j).symm)
  · intro p
    let index := NativeFivePortRoles.index rotation sphere degrees cut boundary ten p
    have selected :=
      (NativeFivePortRoles.bit_iff rotation sphere degrees cut boundary ten index).mpr
      ⟨p,NativeFivePortRoles.index_at rotation sphere degrees cut boundary ten p⟩
    obtain ⟨i,actual⟩ := FivePortPositions.covers mask five true index selected
    refine ⟨i,ExactFivePeeling.port_unique rotation sphere degrees cut ?_⟩
    exact (outer_at rotation sphere degrees cut boundary ten i).symm.trans
      ((congrArg row actual).trans
        (NativeFivePortRoles.index_at rotation sphere degrees cut boundary ten p))

def outerOrder : Fin 5 ≃ BoundaryDart (D).toRotationSystem cut.side :=
  Equiv.ofBijective _ (outer_bijective rotation sphere degrees cut boundary ten)

variable (large : 6 ≤ Nat.card {f // cut.side f})

private theorem shore_fintype :
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
      (fun f : OrbitFace R => f ∈ ({f | cut.side f} : Set _)) =
    (inferInstance : Fintype ({f | cut.side f} : Set (OrbitFace R))) := Subsingleton.elim _ _

include large in
theorem inward_role (j : Fin 10) : (mask).val.testBit j.val = false ↔
    ∃ p : BoundaryDart (D).toRotationSystem
      (PlanePatchInwardCut.interiorSide D _ boundary), row j = p.val.val.snd := by
  have partition := InwardPortRoles.boundary_partition rotation sphere degrees
    cut boundary large ten
  constructor
  · intro selected
    have onBoundary := BoundaryCycleNeighbours.support_boundary D _ boundary
      (NativeCycleCoordinates.vertex boundary.walk ten j)
      (NativeCycleCoordinates.on_support boundary.walk ten j)
    rw [shore_fintype rotation sphere cut] at onBoundary
    have whole : row j ∈
        (boundaryVertices (patchData D _ boundary).toRotationSystem).image Subtype.val :=
      Finset.mem_image.mpr ⟨_,onBoundary,rfl⟩
    rw [← partition.2] at whole
    rcases Finset.mem_union.mp whole with old | inward
    · obtain ⟨p,_,based⟩ := Finset.mem_image.mp old
      have actual := (NativeFivePortRoles.bit_iff rotation sphere degrees cut boundary ten j).mpr
        ⟨p,based.symm⟩
      rw [selected] at actual
      cases actual
    · obtain ⟨p,_,based⟩ := Finset.mem_image.mp inward
      exact ⟨p,based.symm⟩
  · rintro ⟨p,based⟩
    have notOld : (mask).val.testBit j.val ≠ true := by
      intro selected
      obtain ⟨q,atOld⟩ :=
        (NativeFivePortRoles.bit_iff rotation sphere degrees cut boundary ten j).mp selected
      exact InwardPortRoles.target_ne_port rotation sphere degrees cut boundary p q
        (based.symm.trans atOld)
    cases actual : (mask).val.testBit j.val <;> simp_all

include large in
theorem inner_exists (i : Fin 5) :
    ∃ p : BoundaryDart (D).toRotationSystem
      (PlanePatchInwardCut.interiorSide D _ boundary),
      row (FivePortLayerWitness.position (mask).val false i) = p.val.val.snd :=
  (inward_role rotation sphere degrees cut boundary ten large _).mp
    (FivePortPositions.selected mask five false i)

def innerPort (i : Fin 5) : BoundaryDart (D).toRotationSystem
    (PlanePatchInwardCut.interiorSide D _ boundary) :=
  (inner_exists rotation sphere degrees cut boundary ten large i).choose

theorem inner_at (i : Fin 5) :
    row (FivePortLayerWitness.position (mask).val false i) =
      (innerPort rotation sphere degrees cut boundary ten large i).val.val.snd :=
  (inner_exists rotation sphere degrees cut boundary ten large i).choose_spec

theorem inner_bijective :
    Function.Bijective (innerPort rotation sphere degrees cut boundary ten large) := by
  constructor
  · intro i j same
    apply FivePortPositions.injective mask five false
    apply NativeFivePortRoles.at_injective rotation sphere degrees cut boundary ten
    exact (inner_at rotation sphere degrees cut boundary ten large i).trans
      ((congrArg (fun p : BoundaryDart (D).toRotationSystem
        (PlanePatchInwardCut.interiorSide D _ boundary) => p.val.val.snd) same).trans
        (inner_at rotation sphere degrees cut boundary ten large j).symm)
  · intro p
    obtain ⟨inside,onBoundary⟩ :=
      InwardPortRoles.target_boundary rotation sphere degrees cut boundary p
    have onWalk := boundary_support D _ boundary ⟨p.val.val.snd,inside⟩ onBoundary
    obtain ⟨j,based⟩ := NativeCycleCoordinates.covers boundary.walk ten _ onWalk
    have atVertex : row j = p.val.val.snd := congrArg Subtype.val based
    have selected := (inward_role rotation sphere degrees cut boundary ten large j).mpr
      ⟨p,atVertex⟩
    obtain ⟨i,actual⟩ := FivePortPositions.covers mask five false j selected
    refine ⟨i,InwardPortRoles.target_injective rotation sphere degrees cut boundary large ten ?_⟩
    exact (inner_at rotation sphere degrees cut boundary ten large i).symm.trans
      ((congrArg row actual).trans atVertex)

def innerOrder : Fin 5 ≃ BoundaryDart (D).toRotationSystem
    (PlanePatchInwardCut.interiorSide D _ boundary) :=
  Equiv.ofBijective _ (inner_bijective rotation sphere degrees cut boundary ten large)

end
end FourColor.NativeFivePortInterfaces
