import MettapediaFourColor.NativeFiveShoreFilling
import MettapediaFourColor.ExactCutFaceBudget

/-!
# Geometric data supplied by an unfilled original five-cycle

The original cycle supplies this same exact matching cut, connected
shores of at least seven vertices and five actual transition faces.
Each transition face has exactly two crossing occurrences; removing
those leaves a total at most twenty. Recognizing two simple ten-cycles
and the intervening hexagonal rings remains a separate geometric step.
-/
namespace FourColor.NativeFiveCutGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24DeletedRegionRotationSplice
open GoertzelV24ComplementaryRegionBoundaryOrder
open NativeTriangularDual
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem unfilled_geometry (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ cut : ExactSizedCyclicEdgeCut H 5,
      (∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
        (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
        (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) ∧
      7 ≤ Nat.card {f // cut.side f} ∧ 7 ≤ Nat.card {f // ¬ cut.side f} ∧
      ((H).induce {v | cut.side v}).Connected ∧ ((H).induce {f | ¬ cut.side f}).Connected ∧
      (ExactCutFaceBudget.faces D cut).card = 5 ∧
      (∀ f ∈ ExactCutFaceBudget.faces D cut,
        (orbitFaceSideTransitionDarts (D).toRotationSystem
          (deletedRegionKeep (exactCutVertexSide cut)) f).card = 2) ∧
      (∑ f ∈ ExactCutFaceBudget.faces D cut,
        ((orbitFaceDarts (D).toRotationSystem f).card-2)) ≤ 20 := by
  obtain ⟨cut,separates,left,right,inside,outside⟩ :=
    NativeFiveShoreFilling.unfilled_large_shores rotation sphere degrees C unfilled
  have geometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (D).toRotationSystem geometry.spherical geometry.primalConnected
    geometry.vertexRotationCyclic geometry.edgeBridgeFree
  have lengths (d : (H).Dart) : ((D).toRotationSystem.faceOrbit d).card ≤ 6 := by
    rcases NativeFiveSixDual.periods rotation sphere degrees d with five | six <;> omega
  have budget := ExactCutFaceBudget.perimeter_budget D geometry two lengths cut inside outside
  exact ⟨cut,separates,left,right,inside,outside,budget.1,
    fun f member => ExactCutFaceBudget.face_crossings D geometry two cut inside outside f member,
    budget.2.2⟩

end
end FourColor.NativeFiveCutGeometry
