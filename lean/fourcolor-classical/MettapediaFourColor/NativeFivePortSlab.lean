import MettapediaFourColor.NativeFivePortDarts
import MettapediaFourColor.FivePortOpenLayer

/-!
# The actual inward peeling step is a complete physical cycle layer

All slab fields are constructed from the original spherical source and
its actual facial boundary. Inward and outward interfaces are the old
cut darts themselves. Adding the row recovers precisely the old shore.
This recognition is independent of every colouring and of minimality.
-/
namespace FourColor.NativeFivePortSlab

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual
open NativeShoreGraphPatch PlanePatchCurvature TubeSlab
open GoertzelV24OrbitFaceWalk InducedShoreRotation

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

section Generic
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype

theorem interior_or_boundary {U : Type} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} [DecidableRel J.Adj] (datum : Data J) (side : Set U)
    (boundary : BoundaryCycle datum side) (v : U) (kept : v ∈ side) :
    PlanePatchInwardCut.interiorSide datum side boundary v ∨
      ∃ h : v ∈ side, (⟨v,h⟩ : side) ∈ boundary.walk.support := by
  by_cases member : (⟨v,kept⟩ : side) ∈
      boundaryVertices (patchData datum side boundary).toRotationSystem
  · right
    obtain ⟨d,onOuter,based⟩ := Finset.mem_image.mp member
    have onFace := (mem_orbitFaceDarts_iff (patchData datum side boundary).toRotationSystem
      _ d).mp onOuter
    have onWalk : d ∈ boundary.walk.darts := by
      rw [boundary.darts]
      apply (mem_faceOrbitDarts_iff (inducedData datum side boundary.outer) boundary.root d).mpr
      exact onFace
    exact ⟨kept,based ▸ boundary.walk.dart_fst_mem_support_of_mem_darts onWalk⟩
  · exact Or.inl ⟨kept,member⟩
end Generic

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere

variable (cut : ExactSizedCyclicEdgeCut (graph rotation sphere) 5)
  (boundary : BoundaryCycle (data rotation sphere (NativeFiveSixDual.low degrees))
    {f | cut.side f}) (ten : boundary.walk.length = 10)
  (large : 6 ≤ Nat.card {f // cut.side f})

local notation "mask" => NativeFivePortRoles.mask rotation sphere degrees cut boundary ten
local notation "five" => NativeFivePortRoles.five rotation sphere degrees cut boundary ten
local notation "row" => NativeFivePortRoles.point rotation sphere degrees cut boundary ten

abbrev innerSide : OrbitFace rotation.toRotationSystem → Prop :=
  PlanePatchInwardCut.interiorSide D {f | cut.side f} boundary

local notation "inside" => innerSide rotation sphere degrees cut boundary

def ambient (x : FivePortCycleTangle.Interior ⊕ (Fin 5 ⊕ Fin 5)) :
    (graph rotation sphere).Dart := NativeTenCycleDarts.nativeDart rotation sphere degrees
      cut boundary ten (FivePortOpenLayer.dartOrder mask five x)

theorem ambient_vertex (x : FivePortCycleTangle.Interior ⊕ (Fin 5 ⊕ Fin 5)) :
    (ambient rotation sphere degrees cut boundary ten x).fst =
      row ((FivePortOpenLayer.tangle mask five).vertOf x) := by
  rw [ambient,NativeTenCycleDarts.native_vertex,FivePortOpenLayer.actual_vertex]
  rfl

theorem inward_exact (i : Fin 5) :
    ambient rotation sphere degrees cut boundary ten (.inr (.inl i)) =
      (NativeFivePortInterfaces.innerPort rotation sphere degrees
        cut boundary ten large i).val.val.symm :=
  NativeFivePortDarts.inward rotation sphere degrees cut boundary ten large i

theorem outward_exact (i : Fin 5) :
    ambient rotation sphere degrees cut boundary ten (.inr (.inr i)) =
      (NativeFivePortInterfaces.outerPort rotation sphere degrees cut boundary ten i).val.val :=
  NativeFivePortDarts.outward rotation sphere degrees cut boundary ten i

def slab : SlabOf (D).toRotationSystem (FivePortOpenLayer.tangle mask five) inside where
  ι := ambient rotation sphere degrees cut boundary ten
  vtx := row
  ι_inj := (NativeTenCycleDarts.native_injective rotation sphere degrees cut boundary ten).comp
    (FivePortOpenLayer.dartOrder mask five).injective
  vtx_inj := NativeFivePortRoles.at_injective rotation sphere degrees cut boundary ten
  vtx_not_inner := NativeFivePortDarts.row_not_inside rotation sphere degrees cut boundary ten
  vert_ι := ambient_vertex rotation sphere degrees cut boundary ten
  alpha_interior := by
    intro x
    exact (NativeTenCycleDarts.native_flip rotation sphere degrees cut boundary ten x).symm
  in_inner := by
    intro i
    change inside (ambient rotation sphere degrees cut boundary ten (.inr (.inl i))).snd
    rw [inward_exact rotation sphere degrees cut boundary ten large i]
    exact (NativeFivePortInterfaces.innerPort rotation sphere degrees
      cut boundary ten large i).val.property
  out_not_inner := by
    intro i
    change ¬ inside (ambient rotation sphere degrees cut boundary ten (.inr (.inr i))).snd
    rw [outward_exact rotation sphere degrees cut boundary ten i]
    intro inner
    exact (NativeFivePortInterfaces.outerPort rotation sphere degrees cut boundary ten i).property
      inner.choose
  out_not_slab := by
    intro i v same
    change (ambient rotation sphere degrees cut boundary ten (.inr (.inr i))).snd = row v at same
    rw [outward_exact rotation sphere degrees cut boundary ten i] at same
    apply (NativeFivePortInterfaces.outerPort rotation sphere degrees cut boundary ten i).property
    change cut.side
      (NativeFivePortInterfaces.outerPort rotation sphere degrees cut boundary ten i).val.val.snd
    rw [same]
    exact NativeFivePortDarts.row_kept rotation sphere degrees cut boundary ten v
  cubic_slab := by
    intro d based
    obtain ⟨x,actual⟩ := NativeTenCycleDarts.native_covers rotation sphere degrees
      cut boundary ten d based
    refine ⟨(FivePortOpenLayer.dartOrder mask five).symm x,?_⟩
    change ambient rotation sphere degrees cut boundary ten
      ((FivePortOpenLayer.dartOrder mask five).symm x) = d
    dsimp only [ambient]
    rw [Equiv.apply_symm_apply]
    exact actual
  boundary_inner := by
    intro b
    let order := NativeFivePortInterfaces.innerOrder rotation sphere degrees cut boundary ten large
    refine ⟨order.symm b,?_⟩
    change b.val.val =
      (ambient rotation sphere degrees cut boundary ten (.inr (.inl (order.symm b)))).symm
    rw [inward_exact rotation sphere degrees cut boundary ten large]
    change b.val.val =
      (NativeFivePortInterfaces.innerPort rotation sphere degrees
        cut boundary ten large (order.symm b)).val.val
    exact (congrArg (fun p : BoundaryDart (D).toRotationSystem inside => p.val.val)
      (order.apply_symm_apply b)).symm

theorem recovered_side :
    (slab rotation sphere degrees cut boundary ten large).inner' = cut.side := by
  funext v
  apply propext
  change (inside v ∨ ∃ i : Fin 10, v = row i) ↔ cut.side v
  constructor
  · rintro (inner | ⟨i,rfl⟩)
    · exact inner.choose
    · exact NativeFivePortDarts.row_kept rotation sphere degrees cut boundary ten i
  · intro kept
    rcases interior_or_boundary D _ boundary v kept with inner | ⟨kept,onWalk⟩
    · exact Or.inl inner
    · obtain ⟨i,same⟩ := NativeCycleCoordinates.covers boundary.walk ten _ onWalk
      exact Or.inr ⟨i,(congrArg Subtype.val same).symm⟩

end
end FourColor.NativeFivePortSlab
