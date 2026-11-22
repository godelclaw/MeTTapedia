import MettapediaFourColor.PentagonalSourceFanEar
import MettapediaFourColor.NativeSecondaryRemoteEarForm

/-!
# The actual source fan has a supplied strict admitted child

The final colouring consumer retains parent native induction.
Universal fan supply and original five/six ancestry remain open.
-/
namespace FourColor.PentagonalSourceFanEar

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere
noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
local instance (priority := 2000) admissionSourceAdj :
    DecidableRel PentagonalSourceAdmissionControl.graph.Adj :=
  fun a b => Classical.propDecidable (PentagonalSourceAdmissionControl.graph.Adj a b)
local notation "source" => PentagonalSourceAdmissionControl.source
local notation "sphere" => PentagonalSourceAdmissionControl.sourceSphere
local notation "C" => PentagonalSourceAdmissionControl.cycle
local notation "side" => PentagonalSourceAdmissionControl.side
local notation "cut" => PentagonalSourceAdmissionControl.cut
local notation "S" => FiveCycleNativeDisk.raw (source) (C) (side) (cut)
local notation "R" => PentagonalSourceFanAdmissionControl.map
local notation "p" => PentagonalSourceFanAdmissionControl.point
local instance : DecidableEq Vertex := Subtype.instDecidableEq
local instance : DecidableEq (FiveCycleFanFillings.Edge
    (source) (sphere) (C) (side) (cut) 2) := Subtype.instDecidableEq
local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

theorem different : p 0 ≠ (R).vertOf earDart := by
  rw [ear_source]
  intro same
  exact (by decide : (0 : Fin 5) ≠ 3) (point_injective same)

set_option maxHeartbeats 1000000 in
-- Compare actual retained source labels through the complete edge reflection.
theorem far : ¬ (rotationPrimalGraph (R)).Adj ((R).vertOf earDart) (p 0) := by
  rw [ear_source]
  intro adjacent
  rcases neighbours _ adjacent with same | same | same
  · exact (by decide : (0 : Fin 5) ≠ 2) (point_injective same)
  · exact (by decide : (0 : Fin 5) ≠ 4) (point_injective same)
  · have equal := congrArg Subtype.val
      (FiveCycleFanFillings.old_injective (source) (sphere) (C) (side) (cut) 2 same)
    exact (by decide : (0 : Fin 25) ≠ 2) equal

set_option maxHeartbeats 1000000 in
-- The low-port equation retains the actual nested source and fan vertex types.
theorem low_degree : degree (R) (p 1) = 3 := by
  have account := FiveCycleFanDegree.at_port (source) (sphere) (C) (side) (cut) 2 1
  rw [PentagonalSourceConeNormalization.low_degree] at account
  simp only [show (2 : Fin 5) + 1 = 3 by decide,
    show (2 : Fin 5) - 1 = 1 by decide,
    show (1 : Fin 5) ≠ 2 by decide,show (1 : Fin 5) ≠ 3 by decide,
    ite_false,ite_true] at account
  norm_num at account
  change degree (R) (p 1) + 1 = 4 at account
  omega

theorem low_near : (rotationPrimalGraph (R)).Adj (p 0) (p 1) :=
  FiveCycleFanFillings.preserved (source) (sphere) (C) (side) (cut) 2
    ((FiveCycleNativePorts.adjacency (source) (sphere) (C) (side) (cut) 0 1).mpr
      (by decide))

set_option maxHeartbeats 1000000 in
-- The boundary cases and interior degree account share the same actual fan.
theorem remote (v : Vertex) (away : v ≠ p 0)
    (awayEar : v ≠ (R).vertOf earDart)
    (separate : ¬ (rotationPrimalGraph (R)).Adj (p 0) v) : 5 ≤ degree (R) v := by
  rw [ear_source] at awayEar
  obtain ⟨w,rfl⟩ := FiveCycleFanFillings.old_surjective
    (source) (sphere) (C) (side) (cut) 2 v
  by_cases boundary : w.val ∈ InducedFiveCycleShores.vertices (C)
  · obtain ⟨j,_,value⟩ := Finset.mem_image.mp boundary
    have same : w = FiveCycleNativePorts.port (source) (C) (side) (cut) j :=
      Subtype.ext value.symm
    subst w
    fin_cases j
    · exact (away rfl).elim
    · exact (separate low_near).elim
    · change 5 ≤ degree (R) (p 2)
      have high := PentagonalSourceFanAdmissionControl.seven_at_secondary
      omega
    · exact (awayEar rfl).elim
    · change 5 ≤ degree (R) (p 4)
      have high := last_degree
      omega
  · rw [FiveCycleFanDegree.interior (source) (sphere) (C) (side) (cut) 2 w boundary]
    exact PentagonalSourceAdmissionControl.source_minimum w.val

def label (v : Vertex) : PentagonalSourceAdmissionControl.V :=
  match v.val.val with
  | Sum.inl w => w.val
  | Sum.inr _ => 0

theorem label_injective : Function.Injective label := by
  intro u v same
  obtain ⟨a,rfl⟩ := FiveCycleFanFillings.old_surjective
    (source) (sphere) (C) (side) (cut) 2 u
  obtain ⟨b,rfl⟩ := FiveCycleFanFillings.old_surjective
    (source) (sphere) (C) (side) (cut) 2 v
  exact congrArg (FiveCycleFanFillings.old (source) (sphere) (C) (side) (cut) 2)
    (Subtype.ext same)

theorem odd_bound : (NativeCoreParity.oddOutside (R) (p 0)).card ≤ 12 := by
  have paid : (NativeCoreParity.oddOutside (R) (p 0)).card ≤ oddLabels.card := by
    apply Finset.card_le_card_of_injOn label
    · intro v member
      obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
      obtain ⟨w,rfl⟩ := FiveCycleFanFillings.old_surjective
        (source) (sphere) (C) (side) (cut) 2 v
      change w.val ∈ oddLabels
      by_cases boundary : w.val ∈ InducedFiveCycleShores.vertices (C)
      · obtain ⟨j,_,value⟩ := Finset.mem_image.mp boundary
        have same : w = FiveCycleNativePorts.port (source) (C) (side) (cut) j :=
          Subtype.ext value.symm
        subst w
        fin_cases j
        · exact (away rfl).elim
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · change Odd (degree (R) (p 4)) at odd
          rw [last_degree] at odd
          exact ((by decide : ¬ Odd 6) odd).elim
      · have degreeEq : degree (R)
            (FiveCycleFanFillings.old (source) (sphere) (C) (side) (cut) 2 w) =
              (TwoTipDistinctControl.star w.val).length :=
          (FiveCycleFanDegree.interior (source) (sphere) (C) (side) (cut) 2 w boundary).trans
            ((PentagonalSourceAdmissionControl.graph.degree_instance_independent _ _ _).trans
              (PentagonalSourceAdmissionControl.source_degree w.val))
        rw [degreeEq] at odd
        obtain ⟨d,kept,atVertex⟩ := w.property
        change NativeFaceSideRotation.keep PentagonalSourceAdmissionControl.system (side) d
          at kept
        simp only [NativeFaceSideRotation.keep,PentagonalSourceAdmissionControl.side_at] at kept
        change d.fst = w.val at atVertex
        have checked := odd_labels_check d kept (atVertex.symm ▸ odd)
        change w.val ∈ oddLabels
        exact atVertex ▸ checked
    · intro u _ v _ same
      exact label_injective same
  rw [odd_labels_card] at paid
  omega

theorem upper (v : Vertex) (away : v ≠ p 0)
    (secondary : v ≠ NativeThreeStar.neighbour (R) earDart 0) : degree (R) v ≤ 6 := by
  rw [first_neighbour] at secondary
  exact PentagonalSourceFanAdmissionControl.upper_except v away secondary

def normalized : NativeTwoNormalization.Form (R) :=
  NativeSecondaryRemoteEar.form (R) earDart
    (FiveCycleFanFillings.spherical (source) (sphere) (C) (side) (cut) 2) three (p 0)
    different far profile PentagonalSourceFanAdmissionControl.minimum upper remote odd_bound
    ⟨p 1,low_near,by rw [low_degree]; decide⟩

theorem strict_source : Nat.card normalized.map.D <
    Nat.card PentagonalSourceAdmissionControl.system.D :=
  (NativeSecondaryRemoteEar.form_strict (R) earDart
    (FiveCycleFanFillings.spherical (source) (sphere) (C) (side) (cut) 2) three (p 0)
    different far profile PentagonalSourceFanAdmissionControl.minimum upper remote odd_bound
    ⟨p 1,low_near,by rw [low_degree]; decide⟩).trans
      PentagonalSourceFanAdmissionControl.strict_darts

theorem colourable {W F : Type} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] (parent : RotationSystem.{0, 0, 0} W F)
    (sourceSize : Nat.card PentagonalSourceAdmissionControl.system.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph (R)).Colorable 4 := by
  let next := normalized
  have colour := smaller next.map next.core next.geometry next.minimum next.upper next.remote
    next.odd next.low (strict_source.trans_le sourceSize)
  obtain ⟨whole,_⟩ := next.reconstruct colour.some
  exact ⟨whole⟩
end
end FourColor.PentagonalSourceFanEar
