import MettapediaFourColor.TwoCutCyclicCount

/-!
# An opposite pair of six-star cut spokes leaves degree four on each shore

The two cycle neighbours are read at actual positions one and four in
the source rotation. Injectivity excludes every other cut spoke. The
literal retained dart count then gives the shore degree, independently
of the choice of facial side.
-/
namespace FourColor.FourCycleOppositeSpokes

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (cyclic : rotation.IsVertexwiseCyclic)
  (C : cycleGraph 4 ↪g G) (d : G.Dart) (six : G.degree d.fst = 6)
  (i : Fin 4) (atPort : d.fst = C i)
  (ends : ((GraphFaceSideSpokes.spoke rotation d (1 : Fin 6)).snd = C (i - 1) ∧
      (GraphFaceSideSpokes.spoke rotation d (4 : Fin 6)).snd = C (i + 1)) ∨
    ((GraphFaceSideSpokes.spoke rotation d (1 : Fin 6)).snd = C (i + 1) ∧
      (GraphFaceSideSpokes.spoke rotation d (4 : Fin 6)).snd = C (i - 1)))

include cyclic six atPort ends in
theorem cut_spokes (j : Fin 6) :
    rotation.toRotationSystem.edgeOf (GraphFaceSideSpokes.spoke rotation d j) ∈
      FourCycleNativeDisk.cut C ↔ j = 1 ∨ j = 4 := by
  rw [GraphFaceSideSpokes.four_cut rotation (GraphFaceSideSpokes.spoke rotation d j) C i
    ((WheelNeighborhood.around_fst rotation d j.val).trans atPort)]
  have injective := WheelNeighborhood.neighbor_injective rotation d cyclic six (by decide)
  have positions (a b : Fin 6) :
      (GraphFaceSideSpokes.spoke rotation d a).snd =
        (GraphFaceSideSpokes.spoke rotation d b).snd ↔ a = b :=
    ⟨fun same => injective same,fun same => congrArg (fun j =>
      (GraphFaceSideSpokes.spoke rotation d j).snd) same⟩
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · rw [← first,← second,positions,positions]
  · rw [← first,← second,positions,positions,or_comm]

variable (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FourCycleNativeDisk.cut C))

include cyclic six atPort ends cut in
theorem degree_four : degree (FourCycleNativeDisk.raw rotation C side cut)
    (FourCycleNativePorts.port rotation C side cut i) = 4 := by
  let flag := GraphFaceSideSpokes.flag rotation d side (n := 6)
  have next (j : Fin 6) : WheelNeighborhood.next (by decide : 0 < 6) j = j+1 := by
    fin_cases j <;> rfl
  have changes (j : Fin 6) :
      ((flag j ∧ ¬ flag (j+1)) ∨ (flag (j+1) ∧ ¬ flag j)) ↔ j = 1 ∨ j = 4 := by
    have actual := GraphFaceSideSpokes.change_iff rotation cyclic d six (by decide)
      side (FourCycleNativeDisk.cut C) cut j
    simpa only [next] using actual.trans (cut_spokes rotation cyclic C d six i atPort ends j)
  calc
    _ = (Finset.univ.filter (fun j : Fin 6 => flag j ∨
        flag (WheelNeighborhood.next (by decide : 0 < 6) j))).card :=
      GraphFaceSideSpokes.count rotation cyclic d six (by decide) side
        (FourCycleNativeDisk.root rotation C side cut)
        (FourCycleNativePorts.port rotation C side cut i) atPort.symm
    _ = (Finset.univ.filter (fun j : Fin 6 => flag j ∨ flag (j+1))).card := rfl
    _ = 4 := TwoCutCyclicCount.six_four flag changes

end
end FourColor.FourCycleOppositeSpokes
