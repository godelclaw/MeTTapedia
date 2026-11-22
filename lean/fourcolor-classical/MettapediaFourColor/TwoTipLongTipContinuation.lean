import MettapediaFourColor.TwoTipTipCapProfile
import MettapediaFourColor.NativeEvenHubContinuation

/-!
# Actual long tip caps with outer degree four or five close continuation

The exact native profile supplies an eight-valent simple spherical hub
whose neighbours all have degree five. A four-valent extra lies at distance
two and is absorbed by the geometrically selected hat parity. A five-valent
extra returns to the ordinary all-five wheel law. The degree-three pinched
extra is not included. Strict source dart descent and the complete source
shore colouring remain explicit throughout.
-/
namespace FourColor.TwoTipLongTipContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)
  (shared : TwoTipRepeatedExtraCut.extra N = TwoTipRepeatedExtraCut.otherExtra N)
  (positive : 1 ≤ N.k) (proper : N.k ≤ 3)
  (side : OrbitFace N.rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
    (FourCycleNativeDisk.cut (TwoTipRepeatedExtraShores.cycle N shared positive proper)))

local instance : DecidableEq (NativeFaceSideRotation.Vertex N.rotation.toRotationSystem side) :=
  Subtype.instDecidableEq
local instance : DecidableEq (EulerianDartDeletion.Edge N.rotation.toRotationSystem
    (NativeFaceSideRotation.keep N.rotation.toRotationSystem side)) := Subtype.instDecidableEq

local notation "C" => TwoTipRepeatedExtraShores.cycle N shared positive proper
local notation "R" => FourCycleNativeDisk.raw N.rotation (C) side cut
local notation "D" => FourCycleNativeDisk.disk N.rotation N.sphere (C) side cut
local notation "simple" => FourCycleNativeDisk.simple N.rotation (C) side cut
local notation "four" => FourCycleFilledShore.four N.rotation N.sphere (C) side cut
local notation "ports" => FourCycleOrderedFillings.ports N.rotation (C) side cut
local notation "boundaryPorts" => FourCycleOrderedFillings.boundary_ports
  N.rotation N.sphere (C) side cut
local notation "edges" => FourCycleOrderedFillings.port_edges N.rotation N.sphere (C) side cut
local notation "S" => TwoTipTipCapContinuation.cap N shared positive proper side cut
local notation "P" => TwoTipTipCapContinuation.point N shared positive proper side cut

local notation "H" => rotationPrimalGraph (S)

abbrev backing := NativeSimpleRealization.data (S)
  (TwoTipTipCapContinuation.simple_cap N shared positive proper side cut)

def root : (H).Dart := ⟨(P (ports 0),P (ports 1)),by
  apply (QuadrilateralFillingDegrees.adjacent (R) (D) simple four ports boundaryPorts edges
    0 (ports 0) (ports 1)).mpr
  exact Or.inl ((edges 0 1).mpr (by decide))⟩

local notation "d" => root N shared positive proper side cut
local notation "back" => backing N shared positive proper side cut

theorem degree (v : NativeQuadrilateralFilling.Vertex (R) (D) simple four
    (QuadrilateralDiagonalPorts.outerDart (R) ports boundaryPorts 0)) :
    (H).degree v = EulerianSphere.degree (S) v :=
  ((H).degree_instance_independent v _ _).trans
    (NativeSimpleRealization.degree (S)
      (TwoTipTipCapContinuation.simple_cap N shared positive proper side cut) v)

theorem sphere : SphericalSixStarSupply.Sphere (H) back :=
  NativeSimpleRealization.sphere (S)
    (TwoTipTipCapContinuation.simple_cap N shared positive proper side cut)
    (FourCycleOrderedFillings.geometry N.rotation N.sphere (C) side cut 0)

theorem fringe : ∀ v, (H).Adj (d).fst v → (H).degree v = 5 := by
  intro v adjacent
  rw [degree]
  exact TwoTipTipCapProfile.hub_neighbours N shared positive proper side cut v adjacent

theorem ordinary : ∀ v, v ≠ (d).fst → v ≠ P (ports 2) →
    (H).degree v = 5 ∨ (H).degree v = 6 := by
  intro v notHub notExtra
  rw [degree]
  exact TwoTipTipCapProfile.ordinary N shared positive proper side cut v notHub notExtra

theorem hub_degree (long : EulerianSphere.degree (R) (ports 0) = 8) :
    (H).degree (d).fst = 8 := by
  rw [degree]
  exact (TwoTipTipCapProfile.boundary_degrees N shared positive proper side cut).1.trans long

theorem extra_degree : (H).degree (P (ports 2)) = EulerianSphere.degree (R) (ports 2) := by
  rw [degree]
  exact (TwoTipTipCapProfile.boundary_degrees N shared positive proper side cut).2.2.1

theorem extra_two_away : ∃ v, (H).Adj (d).fst v ∧ (H).Adj v (P (ports 2)) := by
  refine ⟨P (ports 1),(d).adj,?_⟩
  apply (QuadrilateralFillingDegrees.adjacent (R) (D) simple four ports boundaryPorts edges
    0 (ports 1) (ports 2)).mpr
  exact Or.inl ((edges 1 2).mpr (by decide))

theorem graph_darts : Nat.card (H).Dart = Nat.card (S).D :=
  (Nat.card_congr (NativeSimpleRealization.dartEquiv (S)
    (TwoTipTipCapContinuation.simple_cap N shared positive proper side cut))).symm

set_option maxHeartbeats 1000000 in
-- Align actual retained carriers with the parent native induction's size.
theorem parent_size {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card G.Dart ≤ Nat.card parent.D) :
    Nat.card (H).Dart ≤ Nat.card parent.D := by
  rw [graph_darts]
  exact ((TwoTipTipCapContinuation.strict_darts N shared positive proper side cut).trans_le size).le

set_option maxHeartbeats 1000000 in
-- Match the geometrically supplied whole cap to the existing strict wheel consumer.
theorem four_colourable (long : EulerianSphere.degree (R) (ports 0) = 8)
    (extra : EulerianSphere.degree (R) (ports 2) = 4)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) : (H).Colorable 4 := by
  obtain ⟨a,_b,c,_d⟩ := TwoTipTipCapProfile.boundary_degrees N shared positive proper side cut
  have hub : EulerianSphere.degree (S) (P (ports 0)) = 8 := a.trans long
  have atExtra : EulerianSphere.degree (S) (P (ports 2)) = 4 := c.trans extra
  have second : (H).Adj (P (ports 1)) (P (ports 2)) := by
    apply (QuadrilateralFillingDegrees.adjacent (R) (D) simple four ports boundaryPorts edges
      0 (ports 1) (ports 2)).mpr
    exact Or.inl ((edges 1 2).mpr (by decide))
  have small : Nat.card (S).D ≤ Nat.card parent.D :=
    ((TwoTipTipCapContinuation.strict_darts N shared positive proper side cut).trans_le size).le
  exact NativeEvenHubContinuation.four_colourable (S)
    (TwoTipTipCapContinuation.simple_cap N shared positive proper side cut)
    (FourCycleOrderedFillings.geometry N.rotation N.sphere (C) side cut 0)
    (P (ports 0)) (P (ports 1)) (P (ports 2)) (d).adj hub
    (TwoTipTipCapProfile.hub_neighbours N shared positive proper side cut)
    (TwoTipTipCapProfile.ordinary N shared positive proper side cut) atExtra second
      parent small smaller

set_option maxHeartbeats 1000000 in
-- The ordinary wheel sees the same complete cap and literal dart bound.
theorem five_colourable (long : EulerianSphere.degree (R) (ports 0) = 8)
    (extra : EulerianSphere.degree (R) (ports 2) = 5)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) : (H).Colorable 4 := by
  obtain ⟨a,_b,c,_d⟩ := TwoTipTipCapProfile.boundary_degrees N shared positive proper side cut
  have hub : EulerianSphere.degree (S) (P (ports 0)) = 8 := a.trans long
  have atExtra : EulerianSphere.degree (S) (P (ports 2)) = 5 := c.trans extra
  have small : Nat.card (S).D ≤ Nat.card parent.D :=
    ((TwoTipTipCapContinuation.strict_darts N shared positive proper side cut).trans_le size).le
  exact NativeEvenHubContinuation.five_colourable (S)
    (TwoTipTipCapContinuation.simple_cap N shared positive proper side cut)
    (FourCycleOrderedFillings.geometry N.rotation N.sphere (C) side cut 0)
    (P (ports 0)) (P (ports 1)) (P (ports 2)) (d).adj hub
    (TwoTipTipCapProfile.hub_neighbours N shared positive proper side cut)
    (TwoTipTipCapProfile.ordinary N shared positive proper side cut) atExtra
      parent small smaller

end
end FourColor.TwoTipLongTipContinuation
