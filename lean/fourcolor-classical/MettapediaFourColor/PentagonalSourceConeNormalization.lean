import MettapediaFourColor.PentagonalSourceAdmissionControl
import MettapediaFourColor.FiveCycleConeFoldContinuation

/-!
# The actual source-derived cone obstruction has a supplied normalization

The same face cut and generic cone that fail raw remote-degree admission
have a degree-four boundary port beside the degree-seven core. The uniform
boundary fold supplies a strict admitted child after cleanup. A parent
native induction hypothesis therefore colours the complete cone. Original
five/six-source ancestry and discharge of that hypothesis remain open.
-/
namespace FourColor.PentagonalSourceConeNormalization

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

theorem kept_core : (PentagonalSourceAdmissionControl.keptDarts 0).card = 6 := by
  decide +kernel

theorem kept_low : (PentagonalSourceAdmissionControl.keptDarts 20).card = 3 := by
  decide +kernel

attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype

local instance (priority := 2000) sourceAdj :
    DecidableRel PentagonalSourceAdmissionControl.graph.Adj :=
  fun a b => Classical.propDecidable (PentagonalSourceAdmissionControl.graph.Adj a b)

local notation "source" => PentagonalSourceAdmissionControl.source
local notation "sphere" => PentagonalSourceAdmissionControl.sourceSphere
local notation "C" => PentagonalSourceAdmissionControl.cycle
local notation "side" => PentagonalSourceAdmissionControl.side
local notation "cut" => PentagonalSourceAdmissionControl.cut
local notation "R" => PentagonalSourceAdmissionControl.system
local notation "S" => FiveCycleNativeDisk.raw (source) (C) (side) (cut)
local notation "H" => FiveCycleNativeCone.graph (source) (C) (side) (cut)
local notation "p" => FiveCycleNativeCone.port (source) (C) (side) (cut)

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

theorem port_degree (i : Fin 5) : (H).degree (p i) =
    (PentagonalSourceAdmissionControl.keptDarts (C i)).card + 1 := by
  rw [FiveCycleConeDegree.at_port (source) (sphere) (C) (side) (cut)]
  rw [EulerianDartDeletion.degree_eq]
  change (Finset.univ.filter (fun d : PentagonalSourceAdmissionControl.graph.Dart =>
    NativeFaceSideRotation.keep (R) (side) d ∧ d.fst = C i)).card + 1 = _
  have same : (Finset.univ.filter (fun d : PentagonalSourceAdmissionControl.graph.Dart =>
      NativeFaceSideRotation.keep (R) (side) d ∧ d.fst = C i)) =
      PentagonalSourceAdmissionControl.keptDarts (C i) := by
    apply Finset.ext
    intro d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,
      PentagonalSourceAdmissionControl.keptDarts,NativeFaceSideRotation.keep,
      PentagonalSourceAdmissionControl.side_at]
    rfl
  rw [same]

theorem core_degree : (H).degree (p 0) = 7 := by
  rw [port_degree]
  change (PentagonalSourceAdmissionControl.keptDarts 0).card + 1 = 7
  rw [kept_core]

theorem low_degree : (H).degree (p 1) = 4 := by
  rw [port_degree]
  change (PentagonalSourceAdmissionControl.keptDarts 20).card + 1 = 4
  rw [kept_low]

abbrev folded := FiveCycleConeFoldContinuation.folded (source) (sphere) (C) (side) (cut)
  low_degree PentagonalSourceAdmissionControl.source_minimum

local instance : DecidableEq
    (FiveCycleConeFoldContinuation.FoldVertex (source) (sphere) (C) (side) (cut)) :=
  Subtype.instDecidableEq
local instance : DecidableEq
    (FiveCycleConeFoldContinuation.FoldEdge (source) (sphere) (C) (side) (cut)) :=
  Subtype.instDecidableEq

theorem supplied : (H).Colorable 4 ∨ Nonempty (NativeTwoNormalization.Form folded) :=
  FiveCycleConeFoldContinuation.normalized (source) (sphere) (C) (side) (cut)
    low_degree PentagonalSourceAdmissionControl.source_minimum
    (fun v away => PentagonalSourceAdmissionControl.source_upper v away)
    (by rw [core_degree]; decide)

theorem strict_child (next : NativeTwoNormalization.Form folded) :
    Nat.card next.map.D < Nat.card (R).D :=
  (FiveCycleConeFoldContinuation.strict_normalized (source) (sphere) (C) (side) (cut)
    low_degree PentagonalSourceAdmissionControl.source_minimum next).trans
      PentagonalSourceAdmissionControl.strict_darts

theorem colourable {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F)
    (sourceSize : Nat.card (R).D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) : (H).Colorable 4 := by
  exact FiveCycleConeFoldContinuation.colourable (source) (sphere) (C) (side) (cut)
    low_degree PentagonalSourceAdmissionControl.source_minimum
    (fun v away => PentagonalSourceAdmissionControl.source_upper v away)
    (by rw [core_degree]; decide) parent
    (PentagonalSourceAdmissionControl.strict_darts.le.trans sourceSize) smaller

end
end FourColor.PentagonalSourceConeNormalization
