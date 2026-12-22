import MettapediaFourColor.FiveCutLayerBoundary
import Mettapedia.GraphTheory.FourColor.PhysicalForkCodeFold

/-!
# The actual boundary direction immediately after a port

At a cubic star with a unique outgoing port, its next original rotation
dart is internal. The port-face witness identifies that precise dart on
the supplied boundary circuit. This retains orientation, rather than
merely observing that some boundary dart has the same base vertex.
-/
namespace FourColor.PortBoundaryOrder

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter InducedShoreRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceWalk PhysicalForkCodeFaces
open RetainedShoreFaceReturn
open GoertzelV24RetainedRegionBoundaryOrder

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G) (side : Set V)
  (cubic : data.toRotationSystem.IsCubic)
  (rotation : VertexRotationCyclic data.toRotationSystem)
  (unique : Function.Injective
    (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))

local notation "R" => data.toRotationSystem

include cubic rotation unique in
theorem after_port_inside (p : BoundaryDart R (· ∈ side)) : ((R).rho p.val.val).snd ∈ side := by
  have based : ((R).rho p.val.val).fst = p.val.val.fst := (R).vert_rho _
  by_contra outside
  let q : BoundaryDart R (· ∈ side) := ⟨⟨(R).rho p.val.val,by
    change ((R).rho p.val.val).fst ∈ side
    rw [based]
    exact p.val.property⟩,outside⟩
  have same : q = p := unique based
  have actual := congrArg (fun p : BoundaryDart R (· ∈ side) => p.val.val) same
  exact (cubic3_of R cubic rotation).moves p.val.val actual

def afterPort (p : BoundaryDart R (· ∈ side)) : LiteralDart data side :=
  ⟨(R).rho p.val.val,(mem_keep_dart side _).mpr
    ⟨by
      change (R).vertOf ((R).rho p.val.val) ∈ side
      rw [(R).vert_rho]
      exact p.val.property,
      after_port_inside data side cubic rotation unique p⟩⟩

include cubic rotation unique in
theorem after_port_mem (boundary : BoundaryCycle data side) (p : BoundaryDart R (· ∈ side)) :
    dartEquiv data side (afterPort data side cubic rotation unique p) ∈ boundary.walk.darts := by
  let after := afterPort data side cubic rotation unique p
  have step : retainedCappedFacePerm R (· ∈ side) p.val = (internalEquiv data side after).val := by
    rw [retainedCappedFacePerm,Equiv.Perm.mul_apply,
      retainedCappedAlpha_apply_boundary R (· ∈ side) p.val p.property]
    rfl
  have samePort : (retainedCappedFacePerm R (· ∈ side)).SameCycle p.val
      (internalEquiv data side after).val := by
    rw [← step]
    exact ⟨1,by simp⟩
  have literalFace : (literal data side boundary.outer).phi.SameCycle after
      ((dartEquiv data side).symm boundary.root) := by
    apply (same_face_iff data side boundary.outer _ _).mpr
    exact samePort.symm.trans (boundary.portFace p)
  have induced := (RotationSystemExactTransport.sameFace_iff
    (literal data side boundary.outer) (inducedData data side boundary.outer).toRotationSystem
    (dartEquiv data side) (dart_alpha data side boundary.outer)
    (dart_rho data side boundary.outer) _ _).mp literalFace
  rw [boundary.darts]
  apply (mem_faceOrbitDarts_iff _ boundary.root _).mpr
  apply Quotient.sound
  change ((inducedData data side boundary.outer).toRotationSystem.phi).SameCycle
    (dartEquiv data side after) boundary.root
  dsimp only [dartEquiv] at induced
  exact induced

include cubic rotation unique in
theorem port_successor (boundary : BoundaryCycle data side) (p : BoundaryDart R (· ∈ side)) :
    ∃ d ∈ boundary.walk.darts,
      (⟨(d.fst.val,d.snd.val),d.adj⟩ : G.Dart) = (R).rho p.val.val := by
  exact ⟨dartEquiv data side (afterPort data side cubic rotation unique p),
    after_port_mem data side cubic rotation unique boundary p,rfl⟩

include cubic rotation unique in
theorem port_direction (boundary : BoundaryCycle data side) (p : BoundaryDart R (· ∈ side))
    (d : (G.induce side).Dart) (member : d ∈ boundary.walk.darts)
    (based : d.fst.val = p.val.val.fst) :
    (⟨(d.fst.val,d.snd.val),d.adj⟩ : G.Dart) = (R).rho p.val.val := by
  obtain ⟨e,onBoundary,actual⟩ := port_successor data side cubic rotation unique boundary p
  have ebase : e.fst.val = p.val.val.fst := by
    have first := congrArg (fun d : G.Dart => d.fst) actual
    change e.fst.val = (R).vertOf ((R).rho p.val.val) at first
    rwa [(R).vert_rho] at first
  have nodup : (boundary.walk.darts.map (fun d => d.fst)).Nodup := by
    rw [SimpleGraph.Walk.map_fst_darts]
    exact boundary.cycle.nodup_dropLast_support
  have same : d = e := List.inj_on_of_nodup_map nodup member onBoundary
    (Subtype.ext (based.trans ebase.symm))
  exact same ▸ actual

end
end FourColor.PortBoundaryOrder

namespace FourColor.NativeFivePortOrder

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual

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

local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem successor (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (p : BoundaryDart (D).toRotationSystem cut.side) :
    ∃ d ∈ boundary.walk.darts,
      (⟨(d.fst.val,d.snd.val),d.adj⟩ : (H).Dart) = (D).toRotationSystem.rho p.val.val := by
  have geometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)
  exact PortBoundaryOrder.port_successor D _ geometry.spherical.cubic geometry.vertexRotationCyclic
    (ExactFivePeeling.port_unique rotation sphere degrees cut) boundary p

include sphere degrees in
theorem direction (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (p : BoundaryDart (D).toRotationSystem cut.side)
    (d : ((H).induce {f | cut.side f}).Dart) (member : d ∈ boundary.walk.darts)
    (based : d.fst.val = p.val.val.fst) :
    (⟨(d.fst.val,d.snd.val),d.adj⟩ : (H).Dart) = (D).toRotationSystem.rho p.val.val := by
  have geometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)
  exact PortBoundaryOrder.port_direction D _ geometry.spherical.cubic geometry.vertexRotationCyclic
    (ExactFivePeeling.port_unique rotation sphere degrees cut) boundary p d member based

end
end FourColor.NativeFivePortOrder
