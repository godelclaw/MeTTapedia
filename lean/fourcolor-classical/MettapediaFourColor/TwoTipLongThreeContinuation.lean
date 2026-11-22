import MettapediaFourColor.TwoTipTipCapDecision
import MettapediaFourColor.NativeEightHubThreeContinuation

/-!
# The actual long tip cap with a three-valent extra also continues

The two named tip ports are distinct hub neighbours and both meet the
extra. The cap's actual sphere and complete degree profile therefore
supply the coordinated three-star deletion and four-fold. Strict descent
is measured in original source darts; recursive colouring stays explicit.
-/
namespace FourColor.TwoTipLongThreeContinuation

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

theorem port_edge (i j : Fin 4) (adjacent : (cycleGraph 4).Adj i j) :
    (rotationPrimalGraph (S)).Adj (P (ports i)) (P (ports j)) :=
  (QuadrilateralFillingDegrees.adjacent (R) (D) simple four ports boundaryPorts edges
    0 (ports i) (ports j)).mpr (Or.inl ((edges i j).mpr adjacent))

set_option maxHeartbeats 1000000 in
-- Align the actual cap carriers with the generic native joint continuation.
theorem colourable (long : degree (R) (ports 0) = 8)
    (extra : degree (R) (ports 2) = 3)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph (S)).Colorable 4 := by
  obtain ⟨a,_b,c,_d⟩ := TwoTipTipCapProfile.boundary_degrees N shared positive proper side cut
  have hub : degree (S) (P (ports 0)) = 8 := a.trans long
  have three : degree (S) (P (ports 2)) = 3 := c.trans extra
  have distinct : P (ports 1) ≠ P (ports 3) := by
    intro same
    have equal := QuadrilateralFillingDegrees.point_injective (R) (D) simple four ports
      boundaryPorts 0 same
    exact (by decide : (1 : Fin 4) ≠ 3) ((ports).injective equal)
  have small : Nat.card (S).D ≤ Nat.card parent.D :=
    ((TwoTipTipCapContinuation.strict_darts N shared positive proper side cut).trans_le size).le
  exact NativeEightHubThreeContinuation.colourable (S)
    (TwoTipTipCapContinuation.simple_cap N shared positive proper side cut)
    (FourCycleOrderedFillings.geometry N.rotation N.sphere (C) side cut 0)
    (P (ports 0)) (P (ports 2)) (P (ports 1)) (P (ports 3)) hub three
    (TwoTipTipCapProfile.hub_neighbours N shared positive proper side cut)
    (TwoTipTipCapProfile.ordinary N shared positive proper side cut)
    (port_edge N shared positive proper side cut 0 1 (by decide))
    (port_edge N shared positive proper side cut 0 3 (by decide))
    (port_edge N shared positive proper side cut 2 1 (by decide))
    (port_edge N shared positive proper side cut 2 3 (by decide)) distinct parent small smaller

end
end FourColor.TwoTipLongThreeContinuation
