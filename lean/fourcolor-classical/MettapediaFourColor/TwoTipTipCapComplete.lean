import MettapediaFourColor.TwoTipLongThreeContinuation

/-!
# Every actual repeated-extra tip cap supplies a complete shore colouring

The final three-valent-extra branch joins the short and ordinary long
cap continuations. Every cap is spherical, endpoint-simple and strictly
smaller in actual darts. Both parent induction hypotheses remain explicit;
whole-source Kempe compatibility is a separate obligation.
-/
namespace FourColor.TwoTipTipCapComplete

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
-- Combine the checked consumers on exactly the same retained shore.
theorem colourable {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent)
    (sources : NativeSourceReturnFrontier.SourceSmaller parent) :
    (rotationPrimalGraph (S)).Colorable 4 := by
  rcases TwoTipTipCapDecision.colourable_or_long_three N shared positive proper side cut
    parent size smaller sources with solved | remaining
  · exact solved
  · exact TwoTipLongThreeContinuation.colourable N shared positive proper side cut
      remaining.1 remaining.2 parent size smaller

include cut in
theorem shore_with_tip_inequality {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent)
    (sources : NativeSourceReturnFrontier.SourceSmaller parent) :
    ∃ colour : (G.induce
      (CycleFaceShores.left N.rotation (InducedFourCycleShores.walk (C)) side : Set V)).Coloring
        (Fin 4),
      colour (FourCycleOrderedFillings.point N.rotation (C) side 1) ≠
        colour (FourCycleOrderedFillings.point N.rotation (C) side 3) := by
  have full := colourable N shared positive proper side cut parent size smaller sources
  exact ⟨FourCycleOrderedFillings.colour N.rotation N.sphere (C) side cut 0 full.some,
    FourCycleOrderedFillings.diagonal13 N.rotation N.sphere (C) side cut full.some⟩

end
end FourColor.TwoTipTipCapComplete
