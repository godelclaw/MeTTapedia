import MettapediaFourColor.FourCycleNativeDisk

/-!
# The source four-cycle supplies all four actual native boundary ports

The retained darts name the original source vertices literally. Each
cycle vertex occurs on the outer facial boundary, and no other vertex
does. The induced four-cycle adjacency is preserved on those ports.
These geometric facts supply the interface used by diagonal fillings.
-/
namespace FourColor.FourCycleNativePorts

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

local notation "R" => rotation.toRotationSystem
local notation "S" => FourCycleNativeDisk.raw rotation C side cut

private theorem next (i : Fin 4) : (cycleGraph 4).Adj i (i + 1) := by
  fin_cases i <;> decide +kernel

def forward (i : Fin 4) : G.Dart := ⟨(C i,C (i+1)),C.map_adj_iff.mpr (next i)⟩

theorem forward_cut (i : Fin 4) : (R).edgeOf (forward C i) ∈ FourCycleNativeDisk.cut C :=
  (FourCycleNativeDisk.cut_member rotation C _).mpr
    (FourCycleNativeDisk.boundary_edge_support C i (i+1) (next i))

def port (i : Fin 4) : NativeFaceSideRotation.Vertex (R) side :=
  ⟨C i,forward C i,NativeFaceSideRotation.cut_kept (R) side (FourCycleNativeDisk.cut C)
    cut _ (forward_cut rotation C i),rfl⟩

theorem port_value (i : Fin 4) : (port rotation C side cut i).val = C i := rfl

theorem port_injective : Function.Injective (port rotation C side cut) := by
  intro i j same
  exact C.injective (congrArg Subtype.val same)

include sphere in
theorem adjacency (i j : Fin 4) :
    (rotationPrimalGraph (S)).Adj (port rotation C side cut i) (port rotation C side cut j) ↔
      (cycleGraph 4).Adj i j := by
  have old := NativeFaceSideShore.adjacency (R) (InducedFourCycleShores.vertices C)
    side (FourCycleNativeDisk.cut C) cut (EulerianSphere.ofSimple rotation sphere)
    (FourCycleNativeDisk.endpoints rotation C) (FourCycleNativeDisk.boundary_edges rotation C)
    (FourCycleNativeDisk.root rotation C side cut)
    (port rotation C side cut i) (port rotation C side cut j)
  exact old.trans (by rw [EulerianSimpleColouring.primal]; exact C.map_adj_iff)

include sphere in
theorem outer_of_opposite (x : NativeFaceSideRotation.Dart (R) side)
    (outside : ¬ side (dartOrbitFace (R) x.val)) :
    dartOrbitFace (S) x = outer (S) := by
  have member : x ∈ NativeFaceSideRotation.opposite (R) side :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩
  rw [← NativeFourSideBoundary.face_darts (R) side (FourCycleNativeDisk.cut C) cut
    (EulerianSphere.ofSimple rotation sphere) (FourCycleNativeDisk.old_simple rotation)
    (FourCycleNativeDisk.cut_four C) (FourCycleNativeDisk.root rotation C side cut)
    (FourCycleNativeDisk.root_outside rotation C side cut),mem_orbitFaceDarts_iff] at member
  exact member

include sphere in
theorem port_boundary (i : Fin 4) : boundary (S) (port rotation C side cut i) := by
  let a := forward C i
  have onCut := forward_cut rotation C i
  have kept := NativeFaceSideRotation.cut_kept (R) side (FourCycleNativeDisk.cut C) cut a onCut
  rcases (cut a).mp onCut with ⟨selected,back⟩ | ⟨_selected,outside⟩
  · let x : NativeFaceSideRotation.Dart (R) side :=
      ⟨(R).alpha a,NativeFaceSideRotation.closed (R) side a kept⟩
    let y := NativeFaceSideRotation.facial (R) side x
    have nextOutside := NativeFaceSideRotation.opposite_forward (R) side
      (EulerianSphere.ofSimple rotation sphere) x back
    refine ⟨y,outer_of_opposite rotation sphere C side cut y nextOutside,?_⟩
    apply Subtype.ext
    have step := NativeFourSideFaces.source_step (R) side x
    change (R).vertOf (NativeFaceSideRotation.facial (R) side x).val = C i
    have label : (R).vertOf a = C i := rfl
    simpa only [x,(R).alpha_involutive,label] using step
  · let x : NativeFaceSideRotation.Dart (R) side := ⟨a,kept⟩
    exact ⟨x,outer_of_opposite rotation sphere C side cut x outside,Subtype.ext rfl⟩

include sphere in
theorem boundary_iff (v : NativeFaceSideRotation.Vertex (R) side) :
    boundary (S) v ↔ ∃ i : Fin 4, port rotation C side cut i = v := by
  constructor
  · rintro ⟨x,face,source⟩
    have member : x ∈ NativeFaceSideRotation.opposite (R) side := by
      rw [← NativeFourSideBoundary.face_darts (R) side (FourCycleNativeDisk.cut C) cut
        (EulerianSphere.ofSimple rotation sphere) (FourCycleNativeDisk.old_simple rotation)
        (FourCycleNativeDisk.cut_four C) (FourCycleNativeDisk.root rotation C side cut)
        (FourCycleNativeDisk.root_outside rotation C side cut),mem_orbitFaceDarts_iff]
      exact face
    have onCut := NativeFaceSideRotation.opposite_is_cut (R) side
      (FourCycleNativeDisk.cut C) cut x (Finset.mem_filter.mp member).2
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp (FourCycleNativeDisk.endpoints rotation C x.val onCut)
    exact ⟨i,Subtype.ext (same.trans (congrArg Subtype.val source))⟩
  · rintro ⟨i,rfl⟩
    exact port_boundary rotation sphere C side cut i

end
end FourColor.FourCycleNativePorts
