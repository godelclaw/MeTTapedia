import MettapediaFourColor.FourCycleNativePorts
import MettapediaFourColor.FourCycleFilledShore
import MettapediaFourColor.QuadrilateralDiagonalPorts

/-!
# Both actual shore diagonals in the original ordered source interface

The source cycle names the native disk ports. Choosing the spoke at port
one fills diagonal zero--two; the spoke at zero fills one--three. Every
complete cap colouring transports to the whole induced source shore and
retains the corresponding inequality at the original source vertices.
Independent recursive cap admission is not assumed by this construction.
-/
namespace FourColor.FourCycleOrderedFillings

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere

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

abbrev raw := FourCycleNativeDisk.raw rotation C side cut

def ports : Fin 4 ↪ NativeFaceSideRotation.Vertex rotation.toRotationSystem side :=
  ⟨FourCycleNativePorts.port rotation C side cut,FourCycleNativePorts.port_injective
    rotation C side cut⟩

include sphere

theorem boundary_ports (v : NativeFaceSideRotation.Vertex rotation.toRotationSystem side) :
    boundary (raw rotation C side cut) v ↔ ∃ i, ports rotation C side cut i = v :=
  FourCycleNativePorts.boundary_iff rotation sphere C side cut v

theorem port_edges (i j : Fin 4) : (rotationPrimalGraph (raw rotation C side cut)).Adj
    (ports rotation C side cut i) (ports rotation C side cut j) ↔ (cycleGraph 4).Adj i j :=
  FourCycleNativePorts.adjacency rotation sphere C side cut i j

abbrev filling (i : Fin 4) := QuadrilateralDiagonalPorts.filling (raw rotation C side cut)
  (FourCycleNativeDisk.disk rotation sphere C side cut)
  (FourCycleNativeDisk.simple rotation C side cut)
  (FourCycleFilledShore.four rotation sphere C side cut)
  (ports rotation C side cut) (boundary_ports rotation sphere C side cut) i

theorem geometry (i : Fin 4) : Geometry (filling rotation sphere C side cut i) :=
  NativeQuadrilateralFilling.sphere (raw rotation C side cut)
    (FourCycleNativeDisk.disk rotation sphere C side cut)
    (FourCycleNativeDisk.simple rotation C side cut)
    (FourCycleFilledShore.four rotation sphere C side cut)
    (QuadrilateralDiagonalPorts.outerDart (raw rotation C side cut)
      (ports rotation C side cut) (boundary_ports rotation sphere C side cut) i)

theorem darts (i : Fin 4) : Nat.card (filling rotation sphere C side cut i).D =
    Nat.card (raw rotation C side cut).D + 2 :=
  NativeQuadrilateralFilling.darts (raw rotation C side cut)
    (FourCycleNativeDisk.disk rotation sphere C side cut)
    (FourCycleNativeDisk.simple rotation C side cut)
    (FourCycleFilledShore.four rotation sphere C side cut)
    (QuadrilateralDiagonalPorts.outerDart (raw rotation C side cut)
      (ports rotation C side cut) (boundary_ports rotation sphere C side cut) i)

theorem strict_darts (low : ∀ v, 3 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f}) (i : Fin 4) :
    Nat.card (filling rotation sphere C side cut i).D < Nat.card G.Dart :=
  FourCycleFilledShore.strict_darts rotation sphere C side cut low selected other
    (QuadrilateralDiagonalPorts.outerDart (raw rotation C side cut)
      (ports rotation C side cut) (boundary_ports rotation sphere C side cut) i)

theorem endpoints (i : Fin 4) :
    let d := QuadrilateralDiagonalPorts.outerDart (raw rotation C side cut)
      (ports rotation C side cut) (boundary_ports rotation sphere C side cut) i
    let first := NativeQuadrilateralGraph.endpoint (raw rotation C side cut)
      (FourCycleNativeDisk.disk rotation sphere C side cut)
      (FourCycleNativeDisk.simple rotation C side cut)
      (FourCycleFilledShore.four rotation sphere C side cut) d 2
    let second := NativeQuadrilateralGraph.endpoint (raw rotation C side cut)
      (FourCycleNativeDisk.disk rotation sphere C side cut)
      (FourCycleNativeDisk.simple rotation C side cut)
      (FourCycleFilledShore.four rotation sphere C side cut) d 3
    (first = ports rotation C side cut (i-1) ∧ second = ports rotation C side cut (i+1)) ∨
      (first = ports rotation C side cut (i+1) ∧ second = ports rotation C side cut (i-1)) :=
  QuadrilateralDiagonalPorts.endpoints (raw rotation C side cut)
    (FourCycleNativeDisk.disk rotation sphere C side cut)
    (FourCycleNativeDisk.simple rotation C side cut)
    (FourCycleFilledShore.four rotation sphere C side cut)
    (ports rotation C side cut) (boundary_ports rotation sphere C side cut)
    (port_edges rotation sphere C side cut) i

def nativeColour {Palette : Type*} (i : Fin 4)
    (colour : (rotationPrimalGraph (filling rotation sphere C side cut i)).Coloring Palette) :
    (rotationPrimalGraph (raw rotation C side cut)).Coloring Palette :=
  QuadrilateralDiagonalPorts.colour (raw rotation C side cut)
    (FourCycleNativeDisk.disk rotation sphere C side cut)
    (FourCycleNativeDisk.simple rotation C side cut)
    (FourCycleFilledShore.four rotation sphere C side cut)
    (ports rotation C side cut) (boundary_ports rotation sphere C side cut) i colour

theorem native_different {Palette : Type*} (i : Fin 4)
    (colour : (rotationPrimalGraph (filling rotation sphere C side cut i)).Coloring Palette) :
    nativeColour rotation sphere C side cut i colour (ports rotation C side cut (i-1)) ≠
      nativeColour rotation sphere C side cut i colour (ports rotation C side cut (i+1)) :=
  QuadrilateralDiagonalPorts.different (raw rotation C side cut)
    (FourCycleNativeDisk.disk rotation sphere C side cut)
    (FourCycleNativeDisk.simple rotation C side cut)
    (FourCycleFilledShore.four rotation sphere C side cut)
    (ports rotation C side cut) (boundary_ports rotation sphere C side cut)
    (port_edges rotation sphere C side cut) i colour

omit sphere in
theorem on_left (i : Fin 4) :
    C i ∈ CycleFaceShores.left rotation (InducedFourCycleShores.walk C) side := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inl ?_⟩
  rw [InducedFourCycleShores.rim]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

def point (i : Fin 4) :
    ↥(CycleFaceShores.left rotation (InducedFourCycleShores.walk C) side : Set V) :=
  ⟨C i,on_left rotation C side i⟩

theorem iso_port (i : Fin 4) :
    FourCycleNativeDisk.graphIso rotation sphere C side cut (ports rotation C side cut i) =
      point rotation C side i := by
  apply Subtype.ext
  rfl

theorem inverse_port (i : Fin 4) :
    (FourCycleNativeDisk.graphIso rotation sphere C side cut).symm (point rotation C side i) =
      ports rotation C side cut i := by
  apply (FourCycleNativeDisk.graphIso rotation sphere C side cut).injective
  exact ((FourCycleNativeDisk.graphIso rotation sphere C side cut).toEquiv.apply_symm_apply _).trans
    (iso_port rotation sphere C side cut i).symm

def colour {Palette : Type*} (i : Fin 4)
    (capColour : (rotationPrimalGraph (filling rotation sphere C side cut i)).Coloring Palette) :
    (G.induce
      (CycleFaceShores.left rotation (InducedFourCycleShores.walk C) side : Set V)).Coloring
        Palette :=
  FourCycleNativeDisk.shoreColouring rotation sphere C side cut
    (nativeColour rotation sphere C side cut i capColour)

theorem at_port {Palette : Type*} (i : Fin 4)
    (capColour : (rotationPrimalGraph (filling rotation sphere C side cut i)).Coloring Palette)
    (j : Fin 4) : colour rotation sphere C side cut i capColour (point rotation C side j) =
      nativeColour rotation sphere C side cut i capColour (ports rotation C side cut j) := by
  change nativeColour rotation sphere C side cut i capColour
    ((FourCycleNativeDisk.graphIso rotation sphere C side cut).symm (point rotation C side j)) = _
  rw [inverse_port]

theorem different {Palette : Type*} (i : Fin 4)
    (capColour : (rotationPrimalGraph (filling rotation sphere C side cut i)).Coloring Palette) :
    colour rotation sphere C side cut i capColour (point rotation C side (i-1)) ≠
      colour rotation sphere C side cut i capColour (point rotation C side (i+1)) := by
  rw [at_port,at_port]
  exact native_different rotation sphere C side cut i capColour

theorem diagonal02 {Palette : Type*}
    (capColour : (rotationPrimalGraph (filling rotation sphere C side cut 1)).Coloring Palette) :
    colour rotation sphere C side cut 1 capColour (point rotation C side 0) ≠
      colour rotation sphere C side cut 1 capColour (point rotation C side 2) :=
  different rotation sphere C side cut 1 capColour

theorem diagonal13 {Palette : Type*}
    (capColour : (rotationPrimalGraph (filling rotation sphere C side cut 0)).Coloring Palette) :
    colour rotation sphere C side cut 0 capColour (point rotation C side 1) ≠
      colour rotation sphere C side cut 0 capColour (point rotation C side 3) :=
  (different rotation sphere C side cut 0 capColour).symm

end
end FourColor.FourCycleOrderedFillings
