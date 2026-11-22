import MettapediaFourColor.FiveCycleCapAdmission
import MettapediaFourColor.TwoTipFourRecognition

/-!
# An admitted pentagonal cut supplies a two-tip continuation

The premise concerns an actual induced cycle, its face cut and ordered
degrees. The two cap sizes and all twelve complete fields follow from
that geometry and the parent native induction. No compatible colouring
or child admission in the original graph is assumed.
-/
namespace FourColor.TwoTipPentagonalContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

def HasCut : Prop :=
  ∃ C : cycleGraph 5 ↪g G, C 0 = N.d.fst ∧
  ∃ side : OrbitFace N.rotation.toRotationSystem → Prop,
  ∃ cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
      (FiveCycleNativeDisk.cut C),
    Nonempty {f // side f} ∧ Nonempty {f // ¬ side f} ∧
    (¬ ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) ∧
    FiveCycleCapAdmission.Guards (FiveCycleCapAdmission.degrees N.rotation C side cut) ∧
    FiveCycleCapAdmission.Guards (FiveCycleCapAdmission.degrees N.rotation C _
      (FiveCycleNativeDegreeSum.reverseCut N.rotation C side cut))

include N in
theorem lower (v : V) : 5 ≤ G.degree v := by
  by_cases same : v = N.d.fst
  · have ten : G.degree v = 10 :=
      (G.degree_instance_independent _ _ _).trans (same.symm ▸ N.arity)
    omega
  · have read : G.degree v = 5 ∨ G.degree v = 6 := by
      rw [G.degree_instance_independent v _ _]
      exact N.profile v same
    omega

private theorem upper (v : V) (away : v ≠ N.d.fst) : G.degree v ≤ 6 := by
  have read : G.degree v = 5 ∨ G.degree v = 6 := by
    rw [G.degree_instance_independent v _ _]
    exact N.profile v away
  omega

theorem colourable (hasCut : HasCut N)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F)
    (size : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) : G.Colorable 4 := by
  obtain ⟨C,atCore,side,cut,inside,outside,unfilled,left,right⟩ := hasCut
  let reverse := FiveCycleNativeDegreeSum.reverseCut N.rotation C side cut
  have inside' : Nonempty {f // ¬¬ side f} := by simpa only [not_not] using inside
  have strictA := FiveCycleNativeCone.strict_darts N.rotation N.sphere C side cut
    (lower N) unfilled inside outside
  have strictB := FiveCycleNativeCone.strict_darts N.rotation N.sphere C _ reverse
    (lower N) unfilled outside inside'
  exact FiveCycleCapAdmission.colourable N.rotation N.sphere C parent smaller
    (lower N) (fun v away => upper N v (atCore ▸ away)) side cut reverse
    (strictA.trans_le size) (strictB.trans_le size) left right

end
end FourColor.TwoTipPentagonalContinuation
