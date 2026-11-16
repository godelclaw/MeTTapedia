import MettapediaFourColor.NativeCubicMinimumShore
import Mettapedia.GraphTheory.FourColor.ThreeVertexCyclicCuts

/-!
# Geometric cyclic-five connectivity without a distinguished patch

The same finite inward-peeling argument applies to every graph-backed
cubic sphere with pentagonal/hexagonal faces and cyclic connectivity at
least three. Both minima refer to actual source edges and vertices.
-/
namespace FourColor.NativeCubicCyclicFive

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open NativeShoreGraphPatch

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)
  (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
  (lower : CyclicEdgeConnectivityAtLeast G 3)
  (periods : ∀ d, (data.toRotationSystem.faceOrbit d).card = 5 ∨
    (data.toRotationSystem.faceOrbit d).card = 6)

include data sphere lower periods

theorem no_small_cut (given : SmallCyclicEdgeCut G) : False := by
  obtain ⟨cut,minimum,shoreMinimum⟩ := NativeCyclicFive.minimum_width_shore given
  obtain ⟨left,right,leftPatch,rightPatch,leftLower,rightLower,leftCount,rightCount,budget⟩ :=
    NativeCubicMinimumShore.patches data sphere lower periods cut minimum
  by_cases leftShort : left.walk.length ≤ 2*cut.edgeCut.card
  · obtain ⟨smaller,edgeBudget,width,strictShore⟩ :=
      PlanePatchInwardCut.smaller_cut data {v | cut.side v} left leftPatch leftLower
        cut.houtside_cycle cut.edgeCut.card leftCount cut.card_le_four leftShort
    have sameWidth : smaller.edgeCut.card = cut.edgeCut.card :=
      Nat.le_antisymm width (minimum smaller)
    have lowerShore := shoreMinimum smaller sameWidth
    have sameCard : Nat.card ({v | cut.side v} : Set V) = Nat.card {v : V // cut.side v} :=
      Nat.card_congr (Equiv.refl _)
    omega
  · have rightShort : right.walk.length < 2*cut.edgeCut.card := by omega
    have opposite : HasCycleOnSide G (fun v => v ∉ ({v | ¬ cut.side v} : Set V)) :=
      HasCycleOnSide.mono (fun _ inside => not_not_intro inside) cut.hinside_cycle
    obtain ⟨smaller,edgeBudget,width,strictShore⟩ :=
      PlanePatchInwardCut.smaller_cut data {v | ¬ cut.side v} right rightPatch rightLower
        opposite cut.edgeCut.card rightCount cut.card_le_four rightShort.le
    have lowerWidth := minimum smaller
    omega

theorem cyclic_five : CyclicallyFiveEdgeConnected G := by
  intro cut
  exact (no_small_cut data sphere lower periods cut).elim

omit lower in
/-- Ordinary three-vertex connectivity is a sufficient geometric input;
neither colourability nor a distinguished tangle is required. -/
theorem of_three_connected
    (three : ∀ removed : Finset V, removed.card ≤ 2 →
      (G.induce {v | v ∉ removed}).Connected) : CyclicallyFiveEdgeConnected G :=
  cyclic_five data sphere (ThreeVertexCyclicCuts.cyclic_three three) periods

end
end FourColor.NativeCubicCyclicFive
