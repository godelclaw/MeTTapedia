import MettapediaFourColor.TwoTipLongTipContinuation

/-!
# All actual repeated-extra tip caps reduce to one named geometric residual

Short hub shores use native admission or original-source return. Long
shores whose extra has degree four or five use the supplied wheel laws.
The only remaining alternative has hub degree eight and extra degree
three. No colouring of that residual or induction discharge is claimed.
-/
namespace FourColor.TwoTipTipCapDecision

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

set_option maxHeartbeats 1000000 in
-- The decision aligns the same retained cap across its proved consumers.
theorem colourable_or_long_three {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent)
    (sources : NativeSourceReturnFrontier.SourceSmaller parent) :
    (rotationPrimalGraph (S)).Colorable 4 ∨
      (degree (R) (ports 0) = 8 ∧ degree (R) (ports 2) = 3) := by
  by_cases short : degree (R) (ports 0) ≤ 6
  · exact Or.inl (TwoTipTipCapContinuation.short_colourable N shared positive proper side cut
      short parent size smaller sources)
  have hubCases := TwoTipShoreHubDegrees.possibilities N shared positive proper side cut
  change degree (R) (ports 0) = 4 ∨ degree (R) (ports 0) = 6 ∨
    degree (R) (ports 0) = 8 at hubCases
  have long : degree (R) (ports 0) = 8 := by omega
  have extraBounds := TwoTipRepeatedExtraDegrees.boundary_bounds N shared positive proper
    side cut 2 (by decide)
  change 3 ≤ degree (R) (ports 2) ∧ degree (R) (ports 2) ≤ 5 at extraBounds
  by_cases three : degree (R) (ports 2) = 3
  · exact Or.inr ⟨long,three⟩
  have alternatives : degree (R) (ports 2) = 4 ∨ degree (R) (ports 2) = 5 := by omega
  rcases alternatives with caseFour | caseFive
  · exact Or.inl (TwoTipLongTipContinuation.four_colourable N shared positive proper side cut
      long caseFour parent size smaller)
  · exact Or.inl (TwoTipLongTipContinuation.five_colourable N shared positive proper side cut
      long caseFive parent size smaller)

include cut in
theorem shore_or_long_three {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent)
    (sources : NativeSourceReturnFrontier.SourceSmaller parent) :
    (∃ colour : (G.induce
      (CycleFaceShores.left N.rotation (InducedFourCycleShores.walk (C)) side : Set V)).Coloring
        (Fin 4),
      colour (FourCycleOrderedFillings.point N.rotation (C) side 1) ≠
        colour (FourCycleOrderedFillings.point N.rotation (C) side 3)) ∨
      (degree (R) (ports 0) = 8 ∧ degree (R) (ports 2) = 3) := by
  rcases colourable_or_long_three N shared positive proper side cut parent size smaller sources
    with coloured | remaining
  · exact Or.inl ⟨FourCycleOrderedFillings.colour N.rotation N.sphere (C) side cut 0 coloured.some,
      FourCycleOrderedFillings.diagonal13 N.rotation N.sphere (C) side cut coloured.some⟩
  · exact Or.inr remaining

end
end FourColor.TwoTipTipCapDecision
