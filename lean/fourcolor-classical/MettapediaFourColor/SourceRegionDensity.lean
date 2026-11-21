import MettapediaFourColor.SourceRegionDualBoundary
import MettapediaFourColor.NativeFivePortSourceColouring
import Mettapedia.GraphTheory.FourColor.CyclicFiveBoundary

/-!
# A dense source region supplies an independently colourable cut

If both connected source shores have at least seven vertices, a region
with more than `3 |K| - 9` internal edges forces a nontrivial cyclic
five-edge cut in the original cubic dual. The established joint shore
construction colours that original source. Otherwise the density bound
holds. No hypothetical native graph or recursive colouring premise enters.
-/
namespace FourColor.SourceRegionDensity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "F" => SourceRegionEuler.faces rotation
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem colourable_or_bound (side : V → Prop)
    (inside : (G.induce {v | side v}).Connected)
    (outside : (G.induce {v | ¬ side v}).Connected)
    (large : 7 ≤ Nat.card {v // side v})
    (opposite : 7 ≤ Nat.card {v // ¬ side v}) :
    G.Colorable 4 ∨ Nat.card (G.induce {v | side v}).edgeSet + 9 ≤
      3*Nat.card {v // side v} := by
  by_cases sparse : Nat.card (G.induce {v | side v}).edgeSet + 9 ≤
      3*Nat.card {v // side v}
  · exact Or.inr sparse
  have rank := SourceRegionEuler.exact_rank rotation sphere side inside outside
  have boundary := SourceRegionDualBoundary.bound rotation sphere
    (NativeFiveSixDual.low degrees) side
  have width : (crossingEdgeFinset H (fun f => f ∈ F side)).card ≤ 5 := by omega
  have many : 7 ≤ (F side).card := by omega
  have upper := SourceRegionEuler.internal_edges_le
    (G := G) (fun v => by rcases degrees v with five | six <;> omega) side
  have vertices := Nat.card_congr (Equiv.sumCompl side)
  simp only [Nat.card_sum] at vertices
  have facePartition := Nat.card_congr
    (Equiv.sumCompl (fun f : OrbitFace R => f ∈ F side))
  simp only [Nat.card_sum] at facePartition
  have chosenCard : Nat.card {f : OrbitFace R // f ∈ F side} = (F side).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  have allFaces := SourceRegionEuler.total_faces rotation sphere
  rw [chosenCard] at facePartition
  have faceCard : Nat.card (OrbitFace R) = Fintype.card (OrbitFace R) :=
    Nat.card_eq_fintype_card
  rw [faceCard] at facePartition
  have otherMany : 6 ≤ Nat.card {f : OrbitFace R // f ∉ F side} := by omega
  let selected : OrbitFace R → Prop := fun f => f ∈ F side
  have chosenCount : Fintype.card {f // selected f} = (F side).card := by
    simp only [selected,Fintype.card_coe]
  have otherCount : Fintype.card {f // ¬ selected f} =
      Nat.card {f : OrbitFace R // f ∉ F side} := Nat.card_eq_fintype_card.symm
  have crossingCount := card_crossingEdgeFinset_eq_card_crossingSideDart
    (G := H) selected
  have crossingNat : Nat.card (CrossingSideDart H selected) =
      (crossingEdgeFinset H selected).card := by
    simpa only [← Nat.card_eq_fintype_card] using crossingCount.symm
  have regular : (H).IsRegularOfDegree 3 :=
    (data rotation sphere (NativeFiveSixDual.low degrees)).toRotationSystem_isCubic_iff.mp
      (graph_geometry rotation sphere (NativeFiveSixDual.low degrees)).spherical.cubic
  have leftCycle : HasCycleOnSide H selected :=
    CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v)) selected
      (Fintype.card_pos_iff.mp (by
        rw [← Nat.card_eq_fintype_card]
        change 0 < Nat.card {f // f ∈ F side}
        rw [chosenCard]
        omega))
      (by
        simp only [← Nat.card_eq_fintype_card]
        change Nat.card (CrossingSideDart H selected) < Nat.card {f // f ∈ F side} + 2
        rw [crossingNat,chosenCard]
        exact width.trans_lt (by omega))
  have lower := CyclicFiveBoundary.five_le_crossing_card
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v))
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) selected leftCycle
    (by simp only [← Nat.card_eq_fintype_card]; change 3 ≤ Nat.card {f // f ∉ F side}; omega)
  simp only [← Nat.card_eq_fintype_card] at lower
  have lowerWidth : 5 ≤ (crossingEdgeFinset H selected).card := by
    rw [← crossingNat]
    exact lower
  have exactWidth : (crossingEdgeFinset H selected).card = 5 :=
    Nat.le_antisymm width lowerWidth
  have oppositeCross := GoertzelV24CubicFourEdgeConnectedSides.crossingEdgeFinset_compl
    (G := H) selected
  have oppositeCount := card_crossingEdgeFinset_eq_card_crossingSideDart
    (G := H) (fun f => ¬ selected f)
  have oppositeNat : Nat.card (CrossingSideDart H (fun f => ¬ selected f)) =
      (crossingEdgeFinset H selected).card := by
    rw [← oppositeCross]
    simpa only [← Nat.card_eq_fintype_card] using oppositeCount.symm
  have rightCycle : HasCycleOnSide H (fun f => ¬ selected f) :=
    CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v)) _
      (Fintype.card_pos_iff.mp (by
        rw [← Nat.card_eq_fintype_card]
        change 0 < Nat.card {f : OrbitFace R // f ∉ F side}
        omega))
      (by
        simp only [← Nat.card_eq_fintype_card]
        change Nat.card (CrossingSideDart H (fun f => ¬ selected f)) <
          Nat.card {f : OrbitFace R // f ∉ F side} + 2
        rw [oppositeNat,exactWidth]
        omega)
  let cut : ExactSizedCyclicEdgeCut H 5 := {
    edgeCut := crossingEdgeFinset H selected, side := selected,
    hcut_eq := mem_crossingEdgeFinset_iff selected, hcard_eq := exactWidth,
    hinside_cycle := leftCycle, houtside_cycle := rightCycle }
  apply Or.inl
  exact NativeFivePortSourceColouring.colourable_of_cut rotation sphere degrees cut
    (by change 6 ≤ Nat.card {f // selected f}; rw [Nat.card_eq_fintype_card,chosenCount]; omega)
    otherMany

end
end FourColor.SourceRegionDensity

#check FourColor.SourceRegionDensity.colourable_or_bound
