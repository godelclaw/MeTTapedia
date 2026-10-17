import Mettapedia.GraphTheory.FourColor.PlanePatchInwardCut

/-! # Native pentagonal and hexagonal sources have no small cyclic cut

The source's own three-connectivity, simple endpoints and facial periods
supply cyclic five-edge connectivity. A minimum edge boundary is then
chosen with minimum shore size. The two canonical shore boundaries obey
one joint face budget; peeling the short one either reduces edge width or
strictly reduces the selected shore. No noncolourability is assumed.

Cyclic five-edge connectivity is known for fullerene graphs; see the
introduction of Kutnar and Marušič, *On Cyclic Edge-Connectivity of
Fullerenes*, arXiv:math/0702511v1. Here it is proved from the literal native
source geometry and consumed by colouring reconstruction.
-/

namespace Mettapedia.GraphTheory.FourColor.NativeCyclicFive

open _root_.SimpleGraph
open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open L0ShoreBoundary L0SewnCircuitCount L0NativeMinimumFaceCycles
open PlanePatchCurvature NativeShoreGraphPatch
open GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Minimum

variable {W : Type} [Fintype W] [DecidableEq W]
    {G : _root_.SimpleGraph W} [DecidableRel G.Adj]

/-- Two finite minima are chosen independently of colouring: first edge
width, then the number of vertices on the chosen actual shore. -/
theorem minimum_width_shore (given : SmallCyclicEdgeCut G) :
    ∃ cut : SmallCyclicEdgeCut G,
      (∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card) ∧
      (∀ other : SmallCyclicEdgeCut G, other.edgeCut.card = cut.edgeCut.card →
        Nat.card {v : W // cut.side v} ≤ Nat.card {v : W // other.side v}) := by
  let widths (n : Nat) := ∃ cut : SmallCyclicEdgeCut G, cut.edgeCut.card = n
  have someWidth : ∃ n, widths n := ⟨given.edgeCut.card, given, rfl⟩
  obtain ⟨first, firstSize⟩ := Nat.find_spec someWidth
  have firstMin (other : SmallCyclicEdgeCut G) : first.edgeCut.card ≤ other.edgeCut.card := by
    rw [firstSize]
    exact Nat.find_min' someWidth ⟨other, rfl⟩
  let shores (n : Nat) := ∃ cut : SmallCyclicEdgeCut G,
    cut.edgeCut.card = first.edgeCut.card ∧ Nat.card {v : W // cut.side v} = n
  have someShore : ∃ n, shores n := ⟨Nat.card {v : W // first.side v}, first, rfl, rfl⟩
  obtain ⟨cut, width, size⟩ := Nat.find_spec someShore
  refine ⟨cut, fun other => width ▸ firstMin other, ?_⟩
  intro other sameWidth
  rw [size]
  exact Nat.find_min' someShore ⟨other, sameWidth.trans width, rfl⟩

end Minimum

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (O : OpenTangleData V I (Fin 6))

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

/-- In the independently admitted source geometry, no actual cut with
at most four edges has cycles on both sides. -/
theorem no_small_cut
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (periods : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (given : SmallCyclicEdgeCut (rotationPrimalGraph (source O))) : False := by
  obtain ⟨cut, minimum, shoreMinimum⟩ := minimum_width_shore given
  obtain ⟨_size, left, right, leftPatch, rightPatch, leftPeriods, rightPeriods,
      leftCount, rightCount, budget, _short⟩ :=
    native_minimum_graph_patches_of_minimum O three sphere simple periods cut minimum
  let data := sourceData O simple
  rw [graph_outer_length data _ left, graph_outer_length data _ right] at budget
  have leftLower (f) (inner : f ∈ innerFaces (patchData data _ left).toRotationSystem) :
      5 ≤ (orbitFaceDarts (patchData data _ left).toRotationSystem f).card := by
    rcases leftPeriods f inner with h | h
    · exact h.ge
    · exact (show 5 ≤ 6 by decide).trans h.ge
  have rightLower (f) (inner : f ∈ innerFaces (patchData data _ right).toRotationSystem) :
      5 ≤ (orbitFaceDarts (patchData data _ right).toRotationSystem f).card := by
    rcases rightPeriods f inner with h | h
    · exact h.ge
    · exact (show 5 ≤ 6 by decide).trans h.ge
  by_cases leftShort : left.walk.length ≤ 2 * cut.edgeCut.card
  · obtain ⟨smaller, _edgeBudget, width, strictShore⟩ :=
      PlanePatchInwardCut.smaller_cut data {v | cut.side v} left leftPatch leftLower
        cut.houtside_cycle cut.edgeCut.card leftCount cut.card_le_four leftShort
    have sameWidth : smaller.edgeCut.card = cut.edgeCut.card :=
      Nat.le_antisymm width (minimum smaller)
    have lower := shoreMinimum smaller sameWidth
    have sameShore : Nat.card ({v | cut.side v} : Set (V ⊕ Fin 4)) =
        Nat.card {v : V ⊕ Fin 4 // cut.side v} := Nat.card_congr (Equiv.refl _)
    omega
  · have rightStrict : right.walk.length < 2 * cut.edgeCut.card := by omega
    have opposite : HasCycleOnSide (rotationPrimalGraph (source O))
        (fun v => v ∉ ({v | ¬ cut.side v} : Set (V ⊕ Fin 4))) :=
      HasCycleOnSide.mono (fun _ inside => not_not_intro inside) cut.hinside_cycle
    obtain ⟨smaller, edgeBudget, _width, _strictShore⟩ :=
      PlanePatchInwardCut.smaller_cut data {v | ¬ cut.side v} right rightPatch rightLower
        opposite cut.edgeCut.card rightCount cut.card_le_four (Nat.le_of_lt rightStrict)
    have lower := minimum smaller
    omega

/-- The native cyclic-five guard follows from the original source's
geometry, without changing its graph or assuming it is noncolourable. -/
theorem cyclic_five
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (periods : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6) :
    CyclicallyFiveEdgeConnected (rotationPrimalGraph (source O)) := by
  intro cut
  exact (no_small_cut O three sphere simple periods cut).elim

end
end Mettapedia.GraphTheory.FourColor.NativeCyclicFive
