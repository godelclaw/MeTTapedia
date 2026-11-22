import MettapediaFourColor.NativeQuadrilateralTraceClosure
import MettapediaFourColor.FourCycleOrderedFillings

/-!
# An actual induced four-cycle shore has its required ordered Kempe closure

The complete native disk is isomorphic to the complete induced shore.
Its outer face contains exactly the four source ports in their cyclic
order. The geometric closure theorem transports every colouring witness;
there is no presumed compatibility or smaller-map colouring hypothesis.
-/
namespace FourColor.FourCycleShoreTraceClosure

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open KempeBoundarySplit

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 4 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FourCycleNativeDisk.cut C))

local instance : DecidableEq (NativeFaceSideRotation.Vertex rotation.toRotationSystem side) :=
  Subtype.instDecidableEq
local instance : DecidableEq (EulerianDartDeletion.Edge rotation.toRotationSystem
    (NativeFaceSideRotation.keep rotation.toRotationSystem side)) := Subtype.instDecidableEq

include sphere cut in
theorem closed : KempeClosed (GraphTrace
    (G.induce (CycleFaceShores.left rotation (InducedFourCycleShores.walk C) side : Set V))
    (List.ofFn (FourCycleOrderedFillings.point rotation C side))) := by
  have native := NativeQuadrilateralTraceClosure.closed
    (FourCycleNativeDisk.raw rotation C side cut)
    (FourCycleNativeDisk.disk rotation sphere C side cut)
    (FourCycleNativeDisk.simple rotation C side cut)
    (FourCycleFilledShore.four rotation sphere C side cut)
    (FourCycleOrderedFillings.ports rotation C side cut)
    (FourCycleOrderedFillings.boundary_ports rotation sphere C side cut)
    (FourCycleOrderedFillings.port_edges rotation sphere C side cut)
  have moved := GraphTraceSymmetry.iso_closed (FourCycleNativeDisk.graphIso rotation sphere
    C side cut) (List.ofFn (FourCycleOrderedFillings.ports rotation C side cut)) native
  simpa only [List.map_ofFn,Function.comp_def,FourCycleOrderedFillings.iso_port] using moved

end
end FourColor.FourCycleShoreTraceClosure
