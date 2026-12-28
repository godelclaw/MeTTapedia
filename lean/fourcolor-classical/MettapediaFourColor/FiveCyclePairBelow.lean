import MettapediaFourColor.PairHoleEdges
import MettapediaFourColor.FiveCycleConeBelow
import MettapediaFourColor.FiveCyclePairFillings
import MettapediaFourColor.PairHoleBound

/-!
# Supply the equality at two ears by a strictly smaller spherical fold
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

local instance pairVertexFinite : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

local notation "u" => FiveCycleOrderedInterface.point rotation C side
local notation "trace₀" => Side (G.induce ((shore) : Set V)) (u)

variable (low : ∀ v, 5 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f})
    (ih : StarSmaller G)

open FiveCyclePairFillings

local instance {U : Type} [DecidableEq U] (pred : U → Prop) :
    DecidableEq {v // pred v} := Subtype.instDecidableEq

local notation "d" => dart rotation sphere C side cut
local notation "geo" => FiveCycleFanFillings.geometry rotation sphere C side cut

theorem small_endpoints (i : Fin 5) (first : (H).degree (p i) ≤ 4)
    (last : (H).degree (p (i + 2)) ≤ 4) :
    degree (T) (PairHoleStar.neighbour (T) (d i) 1) ≤ 4 ∧
    degree (T) (PairHoleStar.neighbour (T) (d i) 3) ≤ 4 := by
  rw [EulerianSimpleColouring.degree,EulerianSimpleColouring.degree]
  rcases endpoints rotation sphere C side cut i with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
    exact ⟨first,last⟩
  · rw [a,b]
    exact ⟨last,first⟩

-- Relating the folded vertex subtype to the two cone presentations takes extra reduction.
set_option maxHeartbeats 600000 in
include sphere low selected other ih in
theorem pair_state (i : Fin 5) (first : (H).degree (p (i - 1)) ≤ 4)
    (last : (H).degree (p (i + 1)) ≤ 4) :
    Pair trace₀ i := by
  let r := i - 1
  have far : r + 2 = i + 1 := by unfold r; ring
  obtain ⟨a,b⟩ := small_endpoints rotation sphere C side cut r first (by rw [far]; exact last)
  obtain ⟨j,value,bound⟩ := cap_embedding rotation sphere C side cut low selected other
  let J := EulerianFourStar.FoldVertex
    (PairHoleStar.flipped (T) (d r) (geo) (five rotation sphere C side cut r)
      (simple rotation sphere C side cut r))
    (PairHoleStar.nextDart (T) (d r) (geo) (five rotation sphere C side cut r)
      (simple rotation sphere C side cut r))
  have keep : ∀ x y : J, G.Adj (j x.val) (j y.val) →
      (rotationPrimalGraph (FiveCyclePairFillings.map rotation sphere C side cut low r)).Adj x y := by
    intro x y h
    refine PairHoleStar.representatives (T) (d r) (geo) (five rotation sphere C side cut r)
      (simple rotation sphere C side cut r) (minimum rotation sphere C side cut low)
      (nonadjacent rotation sphere C side cut r) (x := x) (y := y) ?_
    rw [EulerianSimpleColouring.primal]
    refine cone_keeps rotation sphere C side cut value ?_ ?_ h
    · rw [← at_apex rotation sphere C side cut r]
      exact PairHoleStar.avoids (T) (d r) (geo) (five rotation sphere C side cut r)
        (simple rotation sphere C side cut r) x
    · rw [← at_apex rotation sphere C side cut r]
      exact PairHoleStar.avoids (T) (d r) (geo) (five rotation sphere C side cut r)
        (simple rotation sphere C side cut r) y
  have coloured : Nonempty ((rotationPrimalGraph
      (FiveCyclePairFillings.map rotation sphere C side cut low r)).Coloring Color) := by
    refine ih.on_rotation _ (spherical rotation sphere C side cut low r)
      (strict_darts rotation sphere C side cut low selected other r)
      ⟨fun v => j v.val, j.injective.comp Subtype.val_injective⟩ (fun v => ?_) ?_ ?_
    case refine_3 =>
      apply Fringe.all
      · refine restricted_fringe rotation sphere C side cut value
          ⟨Subtype.val,Subtype.val_injective⟩ ?_ ?_ ?_
        · have lost : ∃ i, PairHoleStar.neighbour (T) (d r) 3 = p i := by
            rcases endpoints rotation sphere C side cut r with ⟨_,e₃⟩|⟨_,e₃⟩ <;> exact ⟨_,e₃⟩
          obtain ⟨t,eq⟩ := lost
          refine ⟨t,fun v e => v.property.2 ?_⟩
          refine Eq.trans ?_ ((PairHoleStar.neighbour_two (T) (d r) (geo)
            (five rotation sphere C side cut r) (simple rotation sphere C side cut r)).trans eq).symm
          exact j.injective (e.trans (value (FiveCycleNativePorts.port rotation C side cut t)).symm)
        · intro x
          rw [← at_apex rotation sphere C side cut r]
          exact PairHoleStar.avoids (T) (d r) (geo) (five rotation sphere C side cut r)
            (simple rotation sphere C side cut r) x
        intro w ne
        by_cases end₃ : w = PairHoleStar.neighbour (T) (d r) 3
        · right
          rw [end₃]
          rwa [EulerianSimpleColouring.degree] at b
        left
        refine ⟨⟨w,?_,?_⟩,rfl⟩
        · rw [PairHoleStar.next_at,at_apex rotation sphere C side cut r]
          exact ne
        rw [PairHoleStar.neighbour_two]
        exact end₃
      · exact keep
    · have result := PairHoleStar.bound (T) (d r) (geo) (five rotation sphere C side cut r)
        (simple rotation sphere C side cut r) (minimum rotation sphere C side cut low)
        (nonadjacent rotation sphere C side cut r) a b v
      rcases result with small | mono
      · exact small.trans ((low (j v.val)).trans_eq (G.degree_instance_independent _ _ _))
      · rw [EulerianSimpleColouring.degree] at mono
        exact mono.trans ((bound v.val).trans_eq (G.degree_instance_independent _ _ _))
    exact keep
  obtain ⟨c⟩ := coloured
  have pair := pair_equal rotation sphere C side cut low r c
  rw [far] at pair
  exact of_pair (u) (steps rotation C side)
    (FiveCycleOrderedInterface.closed rotation sphere C side cut)
    (sourceColour rotation sphere C side cut low r c) i pair

end
end FourColor.FiveCycleChoice
