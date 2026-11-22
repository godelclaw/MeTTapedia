import MettapediaFourColor.TwoTipShoreHubDegrees
import MettapediaFourColor.FourCycleOrderedFillings
import MettapediaFourColor.QuadrilateralHubCapFrame
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# Actual repeated-extra hub caps independently satisfy native admission

Both choices of facial side satisfy the same statement, including unequal
hub arcs. The spherical filling, complete native degree fields and strict
source dart inequality are constructed before invoking minimality. An
explicit parent induction hypothesis supplies a complete cap colouring and
therefore the complete source shore with the hub--extra inequality.
The second diagonal alternative and global continuation remain separate.
-/
namespace FourColor.TwoTipHubCapAdmission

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

abbrev cap := FourCycleOrderedFillings.filling N.rotation N.sphere (C) side cut 1
abbrev point := QuadrilateralFillingDegrees.point (R) (D) simple four ports boundaryPorts 1
abbrev core := point N shared positive proper side cut (ports 0)

local notation "S" => cap N shared positive proper side cut
local notation "P" => point N shared positive proper side cut
local notation "c" => core N shared positive proper side cut

theorem interior (v : NativeFaceSideRotation.Vertex N.rotation.toRotationSystem side)
    (off : ∀ i, ports i ≠ v) : 5 ≤ degree (R) v ∧ degree (R) v ≤ 6 := by
  have outside : v.val ∉ InducedFourCycleShores.vertices (C) := by
    intro member
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp member
    exact off i (Subtype.ext same)
  have away : v.val ≠ N.d.fst := by
    intro same
    exact off 0 (Subtype.ext same.symm)
  have count := FourCycleNativeDisk.interior_degree N.rotation N.sphere (C) side cut v outside
  rcases N.profile v.val away with five | six
  · have actual : G.degree v.val = 5 := (G.degree_instance_independent _ _ _).trans five
    rw [count,actual]
    decide +kernel
  · have actual : G.degree v.val = 6 := (G.degree_instance_independent _ _ _).trans six
    rw [count,actual]
    decide +kernel

theorem admitted : Geometry (S) ∧ (∀ v, 3 ≤ degree (S) v) ∧
    (∀ v, v ≠ c → degree (S) v ≤ 6) ∧
    (∀ v, v ≠ c → ¬ (rotationPrimalGraph (S)).Adj c v → 5 ≤ degree (S) v) ∧
    (NativeCoreParity.oddOutside (S) c).card ≤ 11 ∧
    (∃ v, (rotationPrimalGraph (S)).Adj c v ∧ degree (S) v ≤ 4) := by
  have hub := (TwoTipShoreHubDegrees.even_and_bounds N shared positive proper side cut).2
  have first := TwoTipShoreTipDegrees.first_tip N shared positive proper side cut
  have extra := TwoTipRepeatedExtraDegrees.boundary_bounds N shared positive proper side cut
    2 (by decide)
  have second := TwoTipShoreTipDegrees.second_tip N shared positive proper side cut
  have inside := interior N shared positive proper side cut
  refine ⟨QuadrilateralHubCapFrame.geometry (R) (D) simple four ports boundaryPorts,?_,
    QuadrilateralHubCapFrame.upper (R) (D) simple four ports boundaryPorts edges
      hub first extra second inside,
    QuadrilateralHubCapFrame.remote (R) (D) simple four ports boundaryPorts edges inside,
    QuadrilateralHubCapFrame.odd_budget (R) (D) simple four ports boundaryPorts edges
      hub first extra second inside,
    QuadrilateralHubCapFrame.low (R) (D) simple four ports boundaryPorts edges first second⟩
  intro v
  exact (by decide : 3 ≤ 4).trans
    (QuadrilateralHubCapFrame.minimum (R) (D) simple four ports boundaryPorts edges
      hub first extra second inside v)

set_option maxHeartbeats 1000000 in
-- The native filling unfolds nested retained vertex and dart carriers.
theorem strict_darts : Nat.card (S).D < Nat.card G.Dart := by
  have low (v : V) : 3 ≤ G.degree v := by
    by_cases atCore : v = N.d.fst
    · have actual : G.degree N.d.fst = 10 := (G.degree_instance_independent _ _ _).trans N.arity
      rw [atCore,actual]
      decide +kernel
    · rcases N.profile v atCore with five | six
      · have actual : G.degree v = 5 := (G.degree_instance_independent _ _ _).trans five
        omega
      · have actual : G.degree v = 6 := (G.degree_instance_independent _ _ _).trans six
        omega
  let d := FourCycleNativePorts.forward (C) 0
  have onCut := FourCycleNativePorts.forward_cut N.rotation (C) 0
  have both : Nonempty {f // side f} ∧ Nonempty {f // ¬ side f} := by
    rcases (cut d).mp onCut with ⟨inside,outside⟩ | ⟨inside,outside⟩
    · exact ⟨⟨⟨_,inside⟩⟩,⟨⟨_,outside⟩⟩⟩
    · exact ⟨⟨⟨_,inside⟩⟩,⟨⟨_,outside⟩⟩⟩
  exact FourCycleOrderedFillings.strict_darts N.rotation N.sphere (C) side cut
    low both.1 both.2 1

set_option maxHeartbeats 1000000 in
-- Align the actual cap carrier and all geometric fields with the parent induction.
theorem colourable {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (parentSize : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph (S)).Colorable 4 := by
  obtain ⟨geometry,minimum,upper,remote,odd,low⟩ := admitted N shared positive proper side cut
  exact smaller (S) c geometry minimum upper remote (odd.trans (by decide)) low
    ((strict_darts N shared positive proper side cut).trans_le parentSize)

include cut in
theorem shore_with_hub_inequality {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (parentSize : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    ∃ colour : (G.induce
      (CycleFaceShores.left N.rotation (InducedFourCycleShores.walk (C)) side : Set V)).Coloring
        (Fin 4),
      colour (FourCycleOrderedFillings.point N.rotation (C) side 0) ≠
        colour (FourCycleOrderedFillings.point N.rotation (C) side 2) := by
  let colour := (colourable N shared positive proper side cut parent parentSize smaller).some
  exact ⟨FourCycleOrderedFillings.colour N.rotation N.sphere (C) side cut 1 colour,
    FourCycleOrderedFillings.diagonal02 N.rotation N.sphere (C) side cut colour⟩

end
end FourColor.TwoTipHubCapAdmission
