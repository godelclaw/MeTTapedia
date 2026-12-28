import MettapediaFourColor.FourCycleBelow

/-!
# Both diagonals on each side supply a common boundary word
-/
namespace FourColor.FourCycleDescent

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

open FourCycleOrderedFillings

local notation "R" => rotation.toRotationSystem
local notation "X" => raw rotation C side cut
local notation "disk₀" => FourCycleNativeDisk.disk rotation sphere C side cut
local notation "simple₀" => FourCycleNativeDisk.simple rotation C side cut
local notation "four₀" => FourCycleFilledShore.four rotation sphere C side cut
local notation "p" => ports rotation C side cut
local notation "b" => boundary_ports rotation sphere C side cut
local notation "chi" => port_edges rotation sphere C side cut
local notation "T" => filling rotation sphere C side cut
local notation "pt" => QuadrilateralFillingDegrees.point (X) disk₀ simple₀ four₀ (p) b


include sphere C in
theorem four_cycle (low : ∀ v, 3 ≤ G.degree v) (ih : StarSmaller G) : G.Colorable 4 := by
  obtain ⟨left,_width,separates,inside,outside⟩ :=
    NativeSphericalCycleCut.exists_cut rotation sphere
      (fun v => (low v).trans_eq (G.degree_instance_independent v _ _))
      (InducedFourCycleShores.walk C) (InducedFourCycleShores.walk_cycle C)
  have seam : NativeFaceSideRotation.Cut R left (FourCycleNativeDisk.cut C) :=
    fun d => (FourCycleNativeDisk.cut_member rotation C d).trans (separates d)
  have reverse := FourCycleNativeDegreeSum.reverseCut rotation C left seam
  have twice : Nonempty {f // ¬¬ left f} := by simpa only [not_not] using inside
  obtain ⟨a02⟩ := fill rotation sphere C left seam low inside outside ih 1
  obtain ⟨a13⟩ := fill rotation sphere C left seam low inside outside ih 0
  obtain ⟨b02⟩ := fill rotation sphere C _ reverse low outside twice ih 1
  obtain ⟨b13⟩ := fill rotation sphere C _ reverse low outside twice ih 0
  exact FourCycleGeometricGluing.colourable rotation sphere C left seam
    (colour rotation sphere C left seam 1 a02) (colour rotation sphere C left seam 0 a13)
    (colour rotation sphere C _ reverse 1 b02) (colour rotation sphere C _ reverse 0 b13)
    (diagonal02 rotation sphere C left seam a02) (diagonal13 rotation sphere C left seam a13)
    (diagonal02 rotation sphere C _ reverse b02) (diagonal13 rotation sphere C _ reverse b13)

end
end FourColor.FourCycleDescent
