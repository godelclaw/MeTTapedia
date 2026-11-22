import MettapediaFourColor.TwoTipHubCapAdmission
import MettapediaFourColor.QuadrilateralTipCapFrame
import MettapediaFourColor.QuadrilateralSourceReturn

/-!
# Actual short shores supply the second diagonal continuation

For a repeated-extra cut whose native hub shore degree is at most six,
the tip diagonal has one of two independently stated geometric profiles.
A low hub or extra gives native admission with a marked tip. Otherwise
the entire cap is an actual simple five/six sphere and uses source
induction. Both branches preserve every shore vertex and the tip inequality.
The long shore with hub degree eight is not included.
-/
namespace FourColor.TwoTipTipCapContinuation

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

abbrev cap := FourCycleOrderedFillings.filling N.rotation N.sphere (C) side cut 0
abbrev point := QuadrilateralFillingDegrees.point (R) (D) simple four ports boundaryPorts 0
abbrev core := point N shared positive proper side cut (ports 1)

local notation "S" => cap N shared positive proper side cut
local notation "P" => point N shared positive proper side cut
local notation "c" => core N shared positive proper side cut

theorem simple_cap : NativeSimpleCore.Simple (S) :=
  QuadrilateralFillingSimplicity.ordered_simple (R) (D) simple four ports boundaryPorts edges 0

set_option maxHeartbeats 1000000 in
-- The two cap carriers are nested retained subtypes of the same actual disk.
theorem strict_darts : Nat.card (S).D < Nat.card G.Dart := by
  have old := TwoTipHubCapAdmission.strict_darts N shared positive proper side cut
  have first := FourCycleOrderedFillings.darts N.rotation N.sphere (C) side cut 1
  have second := FourCycleOrderedFillings.darts N.rotation N.sphere (C) side cut 0
  change Nat.card (S).D = Nat.card (R).D + 2 at second
  change Nat.card (FourCycleOrderedFillings.filling N.rotation N.sphere (C) side cut 1).D =
    Nat.card (R).D + 2 at first
  change Nat.card (FourCycleOrderedFillings.filling N.rotation N.sphere (C) side cut 1).D <
    Nat.card G.Dart at old
  omega

theorem short_admitted (short : degree (R) (ports 0) ≤ 6)
    (small : degree (R) (ports 0) ≤ 4 ∨ degree (R) (ports 2) ≤ 4) :
    Geometry (S) ∧ (∀ v, 3 ≤ degree (S) v) ∧
    (∀ v, v ≠ c → degree (S) v ≤ 6) ∧
    (∀ v, v ≠ c → ¬ (rotationPrimalGraph (S)).Adj c v → 5 ≤ degree (S) v) ∧
    (NativeCoreParity.oddOutside (S) c).card ≤ 12 ∧
    (∃ v, (rotationPrimalGraph (S)).Adj c v ∧ degree (S) v ≤ 4) := by
  have hub : 4 ≤ degree (R) (ports 0) ∧ degree (R) (ports 0) ≤ 6 :=
    ⟨(TwoTipShoreHubDegrees.even_and_bounds N shared positive proper side cut).2.1,short⟩
  have first := TwoTipShoreTipDegrees.first_tip N shared positive proper side cut
  have extra := TwoTipRepeatedExtraDegrees.boundary_bounds N shared positive proper side cut
    2 (by decide)
  have second := TwoTipShoreTipDegrees.second_tip N shared positive proper side cut
  have inside := TwoTipHubCapAdmission.interior N shared positive proper side cut
  have profile := QuadrilateralTipCapFrame.profile (R) (D) simple four ports boundaryPorts edges
    hub first extra second inside
  exact ⟨QuadrilateralTipCapFrame.geometry (R) (D) simple four ports boundaryPorts,
    fun v => (profile v).1,fun v _ => (profile v).2,
    QuadrilateralTipCapFrame.remote (R) (D) simple four ports boundaryPorts edges inside,
    QuadrilateralTipCapFrame.odd_budget (R) (D) simple four ports boundaryPorts edges
      hub first extra second inside,
    QuadrilateralTipCapFrame.low (R) (D) simple four ports boundaryPorts edges first second small⟩

set_option maxHeartbeats 1000000 in
-- Match the complete cap, its degree fields and strict size to either induction.
theorem short_colourable (short : degree (R) (ports 0) ≤ 6)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (parentSize : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent)
    (sources : NativeSourceReturnFrontier.SourceSmaller parent) :
    (rotationPrimalGraph (S)).Colorable 4 := by
  have strict := (strict_darts N shared positive proper side cut).trans_le parentSize
  by_cases small : degree (R) (ports 0) ≤ 4 ∨ degree (R) (ports 2) ≤ 4
  · obtain ⟨geometry,minimum,upper,remote,odd,low⟩ :=
      short_admitted N shared positive proper side cut short small
    exact smaller (S) c geometry minimum upper remote odd low strict
  · have hubCases := TwoTipShoreHubDegrees.possibilities N shared positive proper side cut
    have extraBounds := TwoTipRepeatedExtraDegrees.boundary_bounds N shared positive proper
      side cut 2 (by decide)
    change 3 ≤ degree (R) (ports 2) ∧ degree (R) (ports 2) ≤ 5 at extraBounds
    have hub : degree (R) (ports 0) = 6 := by
      change degree (R) (ports 0) = 4 ∨ degree (R) (ports 0) = 6 ∨
        degree (R) (ports 0) = 8 at hubCases
      omega
    have extra : degree (R) (ports 2) = 5 := by omega
    have first := TwoTipShoreTipDegrees.first_tip N shared positive proper side cut
    have second := TwoTipShoreTipDegrees.second_tip N shared positive proper side cut
    have inside (v : NativeFaceSideRotation.Vertex N.rotation.toRotationSystem side)
        (off : ∀ i, ports i ≠ v) : degree (R) v = 5 ∨ degree (R) v = 6 := by
      have bounds := TwoTipHubCapAdmission.interior N shared positive proper side cut v off
      omega
    exact QuadrilateralSourceReturn.colourable (R) (D) simple four ports boundaryPorts edges
      hub first extra second inside parent strict sources

include cut in
theorem short_shore_with_tip_inequality
    (short : degree (R) (ports 0) ≤ 6)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (parentSize : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent)
    (sources : NativeSourceReturnFrontier.SourceSmaller parent) :
    ∃ colour : (G.induce
      (CycleFaceShores.left N.rotation (InducedFourCycleShores.walk (C)) side : Set V)).Coloring
        (Fin 4),
      colour (FourCycleOrderedFillings.point N.rotation (C) side 1) ≠
        colour (FourCycleOrderedFillings.point N.rotation (C) side 3) := by
  let colour := (short_colourable N shared positive proper side cut short parent parentSize
    smaller sources).some
  exact ⟨FourCycleOrderedFillings.colour N.rotation N.sphere (C) side cut 0 colour,
    FourCycleOrderedFillings.diagonal13 N.rotation N.sphere (C) side cut colour⟩

end
end FourColor.TwoTipTipCapContinuation
