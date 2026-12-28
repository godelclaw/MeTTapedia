import MettapediaFourColor.FiveCycleConeBelow

/-!
# A fan is affordable whenever the other shore has two interior neighbours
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

local instance fanVertexFinite : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

local notation "u" => FiveCycleOrderedInterface.point rotation C side
local notation "trace₀" => Side (G.induce ((shore) : Set V)) (u)

variable (low : ∀ v, 5 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f})
    (ih : StarSmaller G)

open FiveCycleFanFillings

local instance (i : Fin 5) : DecidableEq
    (Vertex rotation sphere C side cut i) := Subtype.instDecidableEq
local instance (i : Fin 5) : DecidableEq
    (Edge rotation sphere C side cut i) := Subtype.instDecidableEq

local notation "F" => FiveCycleFanFillings.map rotation sphere C side cut
local notation "root" => FiveCycleNativePorts.port rotation C side cut

set_option maxHeartbeats 800000 in
-- Compare the retained subtype with its actual vertex in the cone.
theorem fan_bound (i : Fin 5) (room : (H).degree (p i) + 1 ≤ G.degree (C i))
    (j : NativeDiskCone.Vertex (S) ↪ V)
    (value : ∀ w, j (NativeDiskCone.old (S) w) = w.val)
    (bound : ∀ v, (H).degree v ≤ G.degree (j v))
    (v : Vertex rotation sphere C side cut i) :
    degree (F i) v ≤ G.degree (j v.val) := by
  by_cases same : v = old rotation sphere C side cut i (root i)
  · subst v
    rw [FiveCycleFanDegree.root_degree]
    change (H).degree (p i) + 1 ≤ G.degree (j (NativeDiskCone.old (S) (root i)))
    rw [value]
    exact room
  have account := FanHoleStar.degree_balance (T)
    (spoke rotation sphere C side cut i) (geometry rotation sphere C side cut)
    (five rotation sphere C side cut i) (Or.inl rfl) (boundary rotation sphere C side cut i) v
  have diff : FanHoleStar.neighbour (T) (spoke rotation sphere C side cut i)
      (0 : Fin 5) ≠ v.val := fun eq => same (Subtype.ext eq.symm)
  rw [ite_eq_right diff,ite_eq_right diff,EulerianSimpleColouring.degree] at account
  change degree (F i) v + _ + _ + _ = (H).degree v.val + 0 at account
  simp only [Nat.add_zero,Nat.mul_zero] at account
  exact ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans_eq account)).trans (bound _)

-- Relate the cone ports, fan vertices and their retained labels.
set_option maxHeartbeats 600000 in
include sphere low selected other ih in
theorem fan_state (i : Fin 5) (room : (H).degree (p i) + 1 ≤ G.degree (C i)) :
    Fan trace₀ i := by
  obtain ⟨j,value,bound⟩ := cap_embedding rotation sphere C side cut low selected other
  have keep : ∀ x y : FiveCycleFanFillings.Vertex rotation sphere C side cut i,
      G.Adj (j x.val) (j y.val) → (rotationPrimalGraph (F i)).Adj x y := by
    intro x y h
    obtain ⟨x,rfl⟩ := old_surjective rotation sphere C side cut i x
    obtain ⟨y,rfl⟩ := old_surjective rotation sphere C side cut i y
    change G.Adj (j (NativeDiskCone.old (S) x)) (j (NativeDiskCone.old (S) y)) at h
    rw [value,value] at h
    exact preserved rotation sphere C side cut i
      ((FiveCycleNativeDisk.graphIso rotation sphere C side cut).map_rel_iff.mp h)
  have coloured : Nonempty ((rotationPrimalGraph (F i)).Coloring Color) := by
    refine ih.on_rotation _ (spherical rotation sphere C side cut i)
      (strict_darts rotation sphere C side cut (fun v => (by decide : 3 ≤ 5).trans (low v))
        selected other i)
      ⟨fun v => j v.val, j.injective.comp Subtype.val_injective⟩ (fun v => ?_) ?_ ?_
    case refine_3 =>
      intro centre
      left
      rcases five_fringe rotation sphere C side cut centre with ⟨w,rfl⟩|all
      · refine ⟨old rotation sphere C side cut i w,fun v h => ?_⟩
        change Near G w.val (j v.val) at h
        rw [← value w] at h
        exact Or.imp (fun e => Subtype.ext (j.injective e)) (keep _ _) h
      refine ⟨old rotation sphere C side cut i (FiveCycleNativePorts.port rotation C side cut i),?_⟩
      intro v h
      obtain ⟨w,rfl⟩ := old_surjective rotation sphere C side cut i v
      change Near G centre (j (NativeDiskCone.old (S) w)) at h
      rw [value] at h
      obtain ⟨k,eq⟩ := all w h
      have at_port : FiveCycleNativePorts.port rotation C side cut k = w := Subtype.ext eq
      subst w
      by_cases same : i = k
      · subst k
        exact .inl rfl
      exact .inr (root_adjacent rotation sphere C side cut i k same)
    · exact (fan_bound rotation sphere C side cut i room j value bound v).trans_eq
        (G.degree_instance_independent _ _ _)
    exact keep
  obtain ⟨c⟩ := coloured
  exact of_fan (u) (steps rotation C side)
    (FiveCycleOrderedInterface.closed rotation sphere C side cut)
    (sourceColour rotation sphere C side cut i c) i
    (root_different rotation sphere C side cut i c)

end
end FourColor.FiveCycleChoice
