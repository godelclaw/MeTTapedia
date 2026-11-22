import MettapediaFourColor.FiveCycleFanFillings
import MettapediaFourColor.FiveCycleConeCoveredRemote
import MettapediaFourColor.FourStarOppositeNonedge
import MettapediaFourColor.NativeCoveredFourContinuation
import MettapediaFourColor.NativeFourLowCurvature

/-!
# A low boundary port supplies a genuine pentagonal cone normalization

Fold the degree-four port one, identifying ports zero and two. Induced
boundary geometry supplies legality, and those two ports cover all possible
low boundary vertices. Interior degrees, the off-core bound and the odd
budget then supply native admission after two-star cleanup. Complete
colourings reconstruct the cone. The low-port and core-degree conditions
are explicit geometric hypotheses; universal supply is not asserted.
-/
namespace FourColor.FiveCycleConeFoldContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut
local notation "T" => SimpleGraphDartRotation.Data.toRotationSystem
  (FiveCycleNativeCone.graph rotation C side cut)
  (FiveCycleNativeCone.data rotation sphere C side cut)
local notation "p" => FiveCycleNativeCone.port rotation C side cut

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

def dart : (T).D := ⟨(p 1,p 0),
  (FiveCycleNativeCone.port_adjacency rotation sphere C side cut 1 0).mpr (by decide)⟩

theorem source_at : (T).vertOf (dart rotation sphere C side cut) = p 1 := rfl
theorem first_at : neighbour (T) (dart rotation sphere C side cut) 0 = p 0 := rfl

abbrev FoldVertex := EulerianFourStar.FoldVertex (T) (dart rotation sphere C side cut)
abbrev FoldEdge := EulerianFourStar.FoldEdge (T) (dart rotation sphere C side cut)

local instance : DecidableEq (FoldVertex rotation sphere C side cut) := Subtype.instDecidableEq
local instance : DecidableEq (FoldEdge rotation sphere C side cut) := Subtype.instDecidableEq

variable (atLow : (FiveCycleNativeCone.graph rotation C side cut).degree
  (FiveCycleNativeCone.port rotation C side cut 1) = 4)

include atLow in
theorem four : degree (T) ((T).vertOf (dart rotation sphere C side cut)) = 4 := by
  rw [source_at,EulerianSimpleColouring.degree]
  exact atLow

include atLow in
theorem opposite : neighbour (T) (dart rotation sphere C side cut) 2 = p 2 := by
  apply FourStarOppositeNonedge.opposite (T) (dart rotation sphere C side cut)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (four rotation sphere C side cut atLow)
  · rw [source_at,EulerianSimpleColouring.primal]
    exact (FiveCycleNativeCone.port_adjacency rotation sphere C side cut 1 2).mpr (by decide)
  · rw [first_at]
    exact fun same => (by decide : (0 : Fin 5) ≠ 2)
      (FiveCycleNativeCone.port_injective rotation C side cut same)
  · rw [first_at,EulerianSimpleColouring.primal,
      FiveCycleNativeCone.port_adjacency rotation sphere C side cut]
    decide

include atLow in
theorem legal : LegalPair (T) (dart rotation sphere C side cut) := by
  constructor
  · rw [first_at,opposite rotation sphere C side cut atLow]
    exact fun same => (by decide : (0 : Fin 5) ≠ 2)
      (FiveCycleNativeCone.port_injective rotation C side cut same)
  · rw [first_at,opposite rotation sphere C side cut atLow,EulerianSimpleColouring.primal,
      FiveCycleNativeCone.port_adjacency rotation sphere C side cut]
    decide

variable (low : ∀ v, 5 ≤ G.degree v)
  (upper : ∀ v, v ≠ C 0 → G.degree v ≤ 6)

include low in
theorem minimum (v : NativeDiskCone.Vertex (S)) : 3 ≤ degree (T) v := by
  rw [EulerianSimpleColouring.degree]
  exact (by decide : 3 ≤ 4).trans
    (FiveCycleConeDegree.minimum rotation sphere C side cut low v)

include upper in
theorem higher (v : NativeDiskCone.Vertex (S)) (away : v ≠ p 0) : degree (T) v ≤ 6 := by
  rw [EulerianSimpleColouring.degree]
  exact FiveCycleConeDegree.off_core_upper rotation sphere C side cut (C 0) rfl upper v away

include atLow low in
theorem covered (v : NativeDiskCone.Vertex (S))
    (atZero : v ≠ neighbour (T) (dart rotation sphere C side cut) 0)
    (atTwo : v ≠ neighbour (T) (dart rotation sphere C side cut) 2)
    (fromZero : ¬ (rotationPrimalGraph (T)).Adj
      (neighbour (T) (dart rotation sphere C side cut) 0) v)
    (fromTwo : ¬ (rotationPrimalGraph (T)).Adj
      (neighbour (T) (dart rotation sphere C side cut) 2) v) : 5 ≤ degree (T) v := by
  rw [first_at] at atZero fromZero
  rw [opposite rotation sphere C side cut atLow] at atTwo fromTwo
  rw [EulerianSimpleColouring.primal] at fromZero fromTwo
  rw [EulerianSimpleColouring.degree]
  exact FiveCycleConeCoveredRemote.lower rotation sphere C side cut low v
    atZero atTwo fromZero fromTwo

include atLow low upper in
theorem odd_budget (small : (H).degree (p 0) ≤ 8) :
    (NativeCoreParity.oddOutside (T) (p 0)).card ≤ 12 := by
  apply NativeFourLowCurvature.twelve (T)
    (FiveCycleFanFillings.geometry rotation sphere C side cut) (p 0) (p 1)
  · exact fun same => (by decide : (1 : Fin 5) ≠ 0)
      (FiveCycleNativeCone.port_injective rotation C side cut same)
  · rw [EulerianSimpleColouring.degree]
    exact atLow
  · intro v
    rw [EulerianSimpleColouring.degree]
    exact FiveCycleConeDegree.minimum rotation sphere C side cut low v
  · exact higher rotation sphere C side cut upper
  · rwa [EulerianSimpleColouring.degree]

abbrev folded := reduced (T) (dart rotation sphere C side cut)
  (FiveCycleFanFillings.geometry rotation sphere C side cut)
  (four rotation sphere C side cut atLow) (minimum rotation sphere C side cut low)
  (legal rotation sphere C side cut atLow)

theorem strict_normalized
    (next : NativeTwoNormalization.Form (folded rotation sphere C side cut atLow low)) :
    Nat.card next.map.D < Nat.card (H).Dart :=
  NativeCoveredFourContinuation.strict_normalized (T) (dart rotation sphere C side cut)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (four rotation sphere C side cut atLow) (minimum rotation sphere C side cut low)
    (legal rotation sphere C side cut atLow) next

include sphere atLow low upper in
theorem normalized (small : (H).degree (p 0) ≤ 8) :
    (H).Colorable 4 ∨
      Nonempty (NativeTwoNormalization.Form (folded rotation sphere C side cut atLow low)) := by
  have result := NativeCoveredFourContinuation.normalized (T) (dart rotation sphere C side cut)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (four rotation sphere C side cut atLow) (minimum rotation sphere C side cut low)
    (legal rotation sphere C side cut atLow)
    (by rw [first_at]; exact higher rotation sphere C side cut upper)
    (covered rotation sphere C side cut atLow low)
    (by rw [first_at]; exact odd_budget rotation sphere C side cut atLow low upper small)
  rcases result with solved | pending
  · left
    rwa [EulerianSimpleColouring.primal] at solved
  · exact Or.inr pending

include sphere atLow low upper in
theorem colourable (small : (H).degree (p 0) ≤ 8)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F)
    (size : Nat.card (H).Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) : (H).Colorable 4 := by
  have colour := NativeCoveredFourContinuation.colourable (T) (dart rotation sphere C side cut)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (four rotation sphere C side cut atLow) (minimum rotation sphere C side cut low)
    (legal rotation sphere C side cut atLow)
    (by rw [first_at]; exact higher rotation sphere C side cut upper)
    (covered rotation sphere C side cut atLow low)
    (by rw [first_at]; exact odd_budget rotation sphere C side cut atLow low upper small)
    parent size smaller
  rwa [EulerianSimpleColouring.primal] at colour

end
end FourColor.FiveCycleConeFoldContinuation
