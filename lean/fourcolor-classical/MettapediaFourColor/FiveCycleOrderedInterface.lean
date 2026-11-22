import MettapediaFourColor.FiveCycleNativeCone
import MettapediaFourColor.NativePentagonalTraceClosure

/-!
# Actual pentagonal shores retain the complete ordered source interface

The disk's facial order agrees with the five original cycle vertices up
to reversal. Its complete boundary relation is Kempe closed in that source
order. Every complete cone colouring reads back the same colours at all
five actual ports and at every retained shore vertex. Colourability of
caps and a compatible pair of shore fields are not assumed or supplied.
-/
namespace FourColor.FiveCycleOrderedInterface

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere KempeBoundarySplit

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local instance : DecidableEq (NativeFaceSideRotation.Vertex rotation.toRotationSystem side) :=
  Subtype.instDecidableEq
local instance : DecidableEq (EulerianDartDeletion.Edge rotation.toRotationSystem
    (NativeFaceSideRotation.keep rotation.toRotationSystem side)) := Subtype.instDecidableEq

local notation "R" => rotation.toRotationSystem
local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "left" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side

def ports : Fin 5 ↪ NativeFaceSideRotation.Vertex (R) side :=
  ⟨FiveCycleNativePorts.port rotation C side cut,
    FiveCycleNativePorts.port_injective rotation C side cut⟩

include sphere in
theorem boundary_ports (v : NativeFaceSideRotation.Vertex (R) side) :
    boundary (S) v ↔ ∃ i, ports rotation C side cut i = v :=
  FiveCycleNativePorts.boundary_iff rotation sphere C side cut v

include sphere in
theorem port_edges (i j : Fin 5) : (rotationPrimalGraph (S)).Adj
    (ports rotation C side cut i) (ports rotation C side cut j) ↔ (cycleGraph 5).Adj i j :=
  FiveCycleNativePorts.adjacency rotation sphere C side cut i j

theorem on_left (i : Fin 5) : C i ∈ left := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inl ?_⟩
  rw [InducedFiveCycleShores.rim]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

def point (i : Fin 5) : ↥(left : Set V) := ⟨C i,on_left rotation C side i⟩

include sphere in
theorem iso_port (i : Fin 5) :
    FiveCycleNativeDisk.graphIso rotation sphere C side cut (ports rotation C side cut i) =
      point rotation C side i := by
  apply Subtype.ext
  exact FiveCycleNativeDisk.graphIso_value rotation sphere C side cut _

include sphere in
theorem inverse_port (i : Fin 5) :
    (FiveCycleNativeDisk.graphIso rotation sphere C side cut).symm (point rotation C side i) =
      ports rotation C side cut i := by
  apply (FiveCycleNativeDisk.graphIso rotation sphere C side cut).injective
  exact ((FiveCycleNativeDisk.graphIso rotation sphere C side cut).toEquiv.apply_symm_apply _).trans
    (iso_port rotation sphere C side cut i).symm

include sphere in
theorem ordered :
    let root := NativePentagonalBoundaryOrder.root (S) (ports rotation C side cut)
      (boundary_ports rotation sphere C side cut)
    ((NativeDiskTraceClosure.ring (S) root).map (S).vertOf) =
      List.ofFn (ports rotation C side cut) ∨
    ((NativeDiskTraceClosure.ring (S) root).map (S).vertOf) =
      [ports rotation C side cut 0,ports rotation C side cut 4,
        ports rotation C side cut 3,ports rotation C side cut 2,ports rotation C side cut 1] :=
  NativePentagonalBoundaryOrder.ordered (S) (FiveCycleNativeDisk.disk rotation sphere C side cut)
    (FiveCycleNativeCone.outer_five rotation sphere C side cut) (ports rotation C side cut)
    (boundary_ports rotation sphere C side cut) (port_edges rotation sphere C side cut)

include sphere cut in
theorem closed : KempeClosed (GraphTrace (G.induce (left : Set V))
    (List.ofFn (point rotation C side))) := by
  have native := NativePentagonalTraceClosure.closed (S)
    (FiveCycleNativeDisk.disk rotation sphere C side cut)
    (FiveCycleNativeDisk.simple rotation C side cut)
    (FiveCycleNativeCone.outer_five rotation sphere C side cut) (ports rotation C side cut)
    (boundary_ports rotation sphere C side cut) (port_edges rotation sphere C side cut)
  have moved := GraphTraceSymmetry.iso_closed (FiveCycleNativeDisk.graphIso rotation sphere
    C side cut) (List.ofFn (ports rotation C side cut)) native
  simpa only [List.map_ofFn,Function.comp_def,iso_port] using moved

include sphere in
theorem cone_at_port {Palette : Type*}
    (colour : (FiveCycleNativeCone.graph rotation C side cut).Coloring Palette) (i : Fin 5) :
    FiveCycleNativeCone.shoreColouring rotation sphere C side cut colour
      (point rotation C side i) = colour (FiveCycleNativeCone.port rotation C side cut i) := by
  change colour (NativeDiskCone.old (S)
    ((FiveCycleNativeDisk.graphIso rotation sphere C side cut).symm
      (point rotation C side i))) = _
  rw [inverse_port]
  rfl

include sphere in
theorem cone_avoids_apex {Palette : Type*}
    (colour : (FiveCycleNativeCone.graph rotation C side cut).Coloring Palette) (i : Fin 5) :
    FiveCycleNativeCone.shoreColouring rotation sphere C side cut colour
      (point rotation C side i) ≠ colour (NativeDiskCone.apex (S)) := by
  rw [cone_at_port]
  exact colour.valid (FiveCycleNativeCone.apex_ports rotation sphere C side cut i).symm

include sphere in
theorem cone_whole_field {Palette : Type*}
    (colour : (FiveCycleNativeCone.graph rotation C side cut).Coloring Palette)
    (v : NativeFaceSideRotation.Vertex (R) side) :
    FiveCycleNativeCone.shoreColouring rotation sphere C side cut colour
      (FiveCycleNativeDisk.graphIso rotation sphere C side cut v) =
        colour (NativeDiskCone.old (S) v) := by
  let iso := FiveCycleNativeDisk.graphIso rotation sphere C side cut
  have same : iso.symm (iso v) = v := iso.symm_apply_apply v
  exact congrArg (fun w => colour (NativeDiskCone.old (S) w)) same

end
end FourColor.FiveCycleOrderedInterface
