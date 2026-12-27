import MettapediaFourColor.FourCycleGeometricGluing
import MettapediaFourColor.QuadrilateralFillingDegrees
import MettapediaFourColor.QuadrilateralFillingSimplicity

/-!
# Neither diagonal raises an original degree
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

theorem simple (i : Fin 4) : NativeSimpleCore.Simple (T i) :=
  QuadrilateralFillingSimplicity.ordered_simple (X) disk₀ simple₀ four₀ (p) b chi i

theorem degree_le (i : Fin 4) (v : NativeFaceSideRotation.Vertex R side) :
    degree (T i) (pt i v) ≤ G.degree v.val := by
  have eq := QuadrilateralFillingDegrees.degree (X) disk₀ simple₀ four₀ (p) b chi i v
  rw [eq]
  have strict (j : Fin 4) :
      degree (X) (p j) + 1 ≤ G.degree (p j).val :=
    FourCycleNativeDegreeSum.upper rotation C side cut sphere j _ le_rfl
  have ne : p (i-1) ≠ p (i+1) :=
    (p).injective.ne ((show ∀ j : Fin 4, j-1 ≠ j+1 by decide) i)
  by_cases a : p (i-1) = v
  · subst v
    rw [ite_eq_left rfl,ite_eq_right ne.symm,Nat.add_zero]
    exact strict _
  rw [ite_eq_right a,Nat.add_zero]
  by_cases c : p (i+1) = v
  · subst v
    rw [ite_eq_left rfl]
    exact strict _
  rw [ite_eq_right c,Nat.add_zero]
  exact (NativeFaceSideShore.degree_le (R) side
    (FourCycleNativeDisk.root rotation C side cut) v).trans
    (le_of_eq (EulerianSimpleColouring.degree G rotation v.val))

end
end FourColor.FourCycleDescent
