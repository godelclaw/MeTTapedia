import MettapediaFourColor.TwoTipShoreTipDegrees

/-!
# Actual hub arc degrees on repeated-extra four-cycle shores

The cut meets the ten-star at positions zero and three, five or seven.
The two constant facial-side arcs leave four, six or eight native hub
darts. This retains the unequal shores instead of assuming a balanced cut.
-/
namespace FourColor.TwoTipShoreHubDegrees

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

local notation "C" => TwoTipRepeatedExtraShores.cycle N shared positive proper
local notation "q" => TwoTipFourIndices.tip N.k N.bound

theorem cut_spokes (j : Fin 10) :
    N.rotation.toRotationSystem.edgeOf (GraphFaceSideSpokes.spoke N.rotation N.d j) ∈
      FourCycleNativeDisk.cut (C) ↔ j = 0 ∨ j = q := by
  rw [GraphFaceSideSpokes.four_cut N.rotation (GraphFaceSideSpokes.spoke N.rotation N.d j)
    (C) 0 (WheelNeighborhood.around_fst N.rotation N.d j.val)]
  have arity : G.degree N.d.fst = 10 :=
    (G.degree_instance_independent _ _ _).trans N.arity
  have injective := WheelNeighborhood.neighbor_injective N.rotation N.d N.sphere.cyclic
    arity (by decide)
  change ((GraphFaceSideSpokes.spoke N.rotation N.d j).snd =
      (GraphFaceSideSpokes.spoke N.rotation N.d q).snd ∨
    (GraphFaceSideSpokes.spoke N.rotation N.d j).snd =
      (GraphFaceSideSpokes.spoke N.rotation N.d (0 : Fin 10)).snd) ↔ _
  have positions (a b : Fin 10) :
      (GraphFaceSideSpokes.spoke N.rotation N.d a).snd =
        (GraphFaceSideSpokes.spoke N.rotation N.d b).snd ↔ a = b :=
    ⟨fun same => injective same,fun same => congrArg (fun i =>
      (GraphFaceSideSpokes.spoke N.rotation N.d i).snd) same⟩
  rw [positions,positions,or_comm]

variable (side : OrbitFace N.rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
    (FourCycleNativeDisk.cut (TwoTipRepeatedExtraShores.cycle N shared positive proper)))

theorem possibilities :
    let count := degree (FourCycleNativeDisk.raw N.rotation (C) side cut)
      (FourCycleNativePorts.port N.rotation (C) side cut 0)
    count = 4 ∨ count = 6 ∨ count = 8 := by
  have arity : G.degree N.d.fst = 10 :=
    (G.degree_instance_independent _ _ _).trans N.arity
  let flag := GraphFaceSideSpokes.flag N.rotation N.d side (n := 10)
  have next (j : Fin 10) : WheelNeighborhood.next (by decide : 0 < 10) j = j+1 := by
    fin_cases j <;> rfl
  have changes (j : Fin 10) :
      ((flag j ∧ ¬ flag (j+1)) ∨ (flag (j+1) ∧ ¬ flag j)) ↔ j = 0 ∨ j = q := by
    have actual := GraphFaceSideSpokes.change_iff N.rotation N.sphere.cyclic N.d arity
      (by decide) side (FourCycleNativeDisk.cut (C)) cut j
    simpa only [next] using actual.trans (cut_spokes N shared positive proper j)
  have places : q = 3 ∨ q = 5 ∨ q = 7 := by
    rcases (show N.k = 1 ∨ N.k = 2 ∨ N.k = 3 by omega) with one | two | three
    · exact Or.inl (Fin.ext (by change 2 * N.k + 1 = 3; omega))
    · exact Or.inr (Or.inl (Fin.ext (by change 2 * N.k + 1 = 5; omega)))
    · exact Or.inr (Or.inr (Fin.ext (by change 2 * N.k + 1 = 7; omega)))
  have count := GraphFaceSideSpokes.count N.rotation N.sphere.cyclic N.d arity
    (by decide) side (FourCycleNativeDisk.root N.rotation (C) side cut)
    (FourCycleNativePorts.port N.rotation (C) side cut 0) rfl
  dsimp only
  rw [count]
  exact TwoCutCyclicCount.ten_arcs flag q places changes

theorem even_and_bounds :
    let count := degree (FourCycleNativeDisk.raw N.rotation (C) side cut)
      (FourCycleNativePorts.port N.rotation (C) side cut 0)
    Even count ∧ 4 ≤ count ∧ count ≤ 8 := by
  rcases possibilities N shared positive proper side cut with four | six | eight
  · rw [four]
    decide +kernel
  · rw [six]
    decide +kernel
  · rw [eight]
    decide +kernel

end
end FourColor.TwoTipShoreHubDegrees
