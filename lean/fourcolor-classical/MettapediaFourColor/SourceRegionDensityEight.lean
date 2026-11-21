import MettapediaFourColor.SourceRegionLowerRank

/-!
# Eight units of edge deficit for five selected source vertices

A region of at least five vertices with connected exterior has induced
edge deficit at least eight. Otherwise its pure triangles expose a dual
cut of size at most four with a cyclic shore, violating the original
cyclic-five geometry. The selected region need not be connected.
-/
namespace FourColor.SourceRegionStrictDensity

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
local instance dualAdjEight : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem bound_eight (side : V → Prop)
    (outside : (G.induce {v | ¬ side v}).Connected)
    (many : 5 ≤ Nat.card {v // side v}) (opposite : 4 ≤ Nat.card {v // ¬ side v}) :
    Nat.card (G.induce {v | side v}).edgeSet + 8 ≤ 3*Nat.card {v // side v} := by
  by_contra absent
  have nonempty : Nonempty {v // side v} := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card]
    omega)
  have rank := SourceRegionEuler.rank_lower rotation sphere side outside nonempty
  have boundary := SourceRegionDualBoundary.bound rotation sphere
    (NativeFiveSixDual.low degrees) side
  let selected (f : OrbitFace R) := f ∈ SourceRegionEuler.faces rotation side
  have width : (crossingEdgeFinset H selected).card ≤ 4 := by
    change (crossingEdgeFinset H (fun f => f ∈ SourceRegionEuler.faces rotation side)).card ≤ 4
    omega
  have faces : 4 ≤ (SourceRegionEuler.faces rotation side).card := by omega
  have upper := SourceRegionEuler.internal_edges_le
    (G := G) (fun v => by rcases degrees v with five | six <;> omega) side
  have vertices := Nat.card_congr (Equiv.sumCompl side)
  simp only [Nat.card_sum] at vertices
  have facePartition := Nat.card_congr (Equiv.sumCompl selected)
  simp only [Nat.card_sum] at facePartition
  have chosenCard : Nat.card {f // selected f} =
      (SourceRegionEuler.faces rotation side).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe,selected]
  have allFaces := SourceRegionEuler.total_faces rotation sphere
  have faceCard : Nat.card (OrbitFace R) = Fintype.card (OrbitFace R) :=
    Nat.card_eq_fintype_card
  rw [faceCard,chosenCard] at facePartition
  have otherMany : 4 ≤ Nat.card {f // ¬ selected f} := by omega
  have regular : (H).IsRegularOfDegree 3 :=
    (data rotation sphere (NativeFiveSixDual.low degrees)).toRotationSystem_isCubic_iff.mp
      (graph_geometry rotation sphere (NativeFiveSixDual.low degrees)).spherical.cubic
  have crossingCount := card_crossingEdgeFinset_eq_card_crossingSideDart (G := H) selected
  have crossingNat : Nat.card (CrossingSideDart H selected) =
      (crossingEdgeFinset H selected).card := by
    simpa only [← Nat.card_eq_fintype_card] using crossingCount.symm
  have leftCycle : HasCycleOnSide H selected :=
    CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v)) selected
      (Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card,chosenCard]; omega))
      (by
        simp only [← Nat.card_eq_fintype_card]
        rw [crossingNat,chosenCard]
        omega)
  have lower := CyclicFiveBoundary.five_le_crossing_card
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v))
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) selected leftCycle
    (by simpa only [← Nat.card_eq_fintype_card] using (show 3 ≤ _ from by omega))
  simp only [← Nat.card_eq_fintype_card] at lower
  rw [crossingNat] at lower
  omega

end
end FourColor.SourceRegionStrictDensity
