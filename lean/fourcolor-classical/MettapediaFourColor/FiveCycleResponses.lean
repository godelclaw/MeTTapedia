import MettapediaFourColor.FiveCycleFanBelow
import MettapediaFourColor.FiveCyclePairBelow

/-!
# Why a missing fan supplies an actual move across the cut
-/
namespace FourColor.FiveCycleChoice

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere FourCycleDescent
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "R" => rotation.toRotationSystem
local notation "shore" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side
local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut
local notation "T" => SimpleGraphDartRotation.Data.toRotationSystem
  (FiveCycleNativeCone.graph rotation C side cut)
  (FiveCycleNativeCone.data rotation sphere C side cut)
local notation "p" => FiveCycleNativeCone.port rotation C side cut

local instance responseVertexFinite : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

local notation "u" => FiveCycleOrderedInterface.point rotation C side
local notation "trace₀" => Side (G.induce ((shore) : Set V)) (u)

variable (low : ∀ v, 5 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f})
    (ih : EdgeSmaller G)

include sphere cut in
theorem ear_size (i : Fin 5) (small : (H).degree (p i) ≤ 4) :
    ((G.induce ((shore) : Set V)).neighborSet (u i)).ncard ≤ 3 := by
  let eqv := FiveCycleNativeDisk.graphIso rotation sphere C side cut
  let v := FiveCycleNativePorts.port rotation C side cut i
  have rep : eqv v = u i := FiveCycleOrderedInterface.iso_port rotation sphere C side cut i
  rw [← rep,ncardDegree,eqv.degree_eq]
  have count : (rotationPrimalGraph (S)).degree v = degree (S) v :=
    ((rotationPrimalGraph (S)).degree_instance_independent v _ _).trans
      (NativeSimpleRealization.degree (S) (FiveCycleNativeDisk.simple rotation C side cut) v)
  rw [FiveCycleConeDegree.at_port rotation sphere C side cut] at small
  rw [count]
  exact Nat.le_of_succ_le_succ small

include sphere low selected other ih in
theorem responses {P : List Color → Prop}
    (small : ∀ i, ¬ Fan P i → (H).degree (p i) ≤ 4) :
    Responses P trace₀ where
  ear i missing :=
    ear (u) (fun _ _ h => C.injective (congrArg Subtype.val h)) (steps rotation C side)
      (FiveCycleOrderedInterface.closed rotation sphere C side cut) i
      (ear_size rotation sphere C side cut i (small _ missing))
  two i a b := pair_state rotation sphere C side cut low selected other ih i
    (small _ a) (small _ b)

local notation "op" => (fun f => ¬ side f)
local notation "rev" => FiveCycleNativeDegreeSum.reverseCut rotation C side cut
local notation "K" => FiveCycleNativeCone.graph rotation C (op) (rev)
local notation "q" => FiveCycleNativeCone.port rotation C (op) (rev)
local notation "opp" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) (op)
local notation "v₀" => FiveCycleOrderedInterface.point rotation C (op)
local notation "trace₁" => Side (G.induce ((opp) : Set V)) (v₀)

include sphere cut low selected other ih in
theorem both_responses : Responses trace₀ trace₁ ∧ Responses trace₁ trace₀ := by
  have twice : Nonempty {f // ¬¬ side f} := by simpa only [not_not] using selected
  constructor
  · apply responses rotation sphere C (op) (rev) low other twice ih
    intro i miss
    have budget := FiveCycleConeDegree.complementary_sum rotation sphere C side cut i
    by_contra! h
    exact miss (fan_state rotation sphere C side cut low selected other ih i (by omega))
  · apply responses rotation sphere C side cut low selected other ih
    intro i miss
    have budget := FiveCycleConeDegree.complementary_sum rotation sphere C side cut i
    by_contra! h
    exact miss (fan_state rotation sphere C (op) (rev) low other twice ih i (by omega))

end
end FourColor.FiveCycleChoice
