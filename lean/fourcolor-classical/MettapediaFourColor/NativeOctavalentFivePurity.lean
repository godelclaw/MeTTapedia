import MettapediaFourColor.NativeOctavalentFivePeeling
import MettapediaFourColor.NativeDualFaceCycle
import MettapediaFourColor.FiveCyclePortExclusion

/-!
# Nonterminal exact five-cuts avoid the exceptional face and every pentagon

The actual one-octagon source supplies matching and independent cut ports
on both shores. A crossed pentagonal face would contradict those joint
conditions on its genuine five-cycle. Crossing the octagonal face would
also cross one of its adjacent pentagons. Neither colouring nor a selected
favourable exterior is assumed.
-/
namespace FourColor.NativeOctavalentFivePurity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24CyclicExactCutConnectedSides
open GoertzelV24RotationCutDartDecomposition GoertzelV24ComplementaryRegionBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24RotationVertexCutProfile
open NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (core : V)
  (eight : G.degree core = 8)
  (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
  (neighbours : ∀ v, G.Adj core v → G.degree v = 5)

local notation "low" => NativeOctavalentExactBudget.minimum core eight degrees
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (low)
local notation "S" => Data.toRotationSystem (graph rotation sphere)
  (data rotation sphere (NativeOctavalentExactBudget.minimum core eight degrees))
local notation "L" => NativeDualFaceVertices.faces rotation sphere (low)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere eight degrees neighbours in
theorem no_touched_pentagon (cut : ExactSizedCyclicEdgeCut (H) 5)
    (large : 6 ≤ Nat.card {v // cut.side v})
    (opposite : 6 ≤ Nat.card {v // ¬ cut.side v})
    (f : OrbitFace (S)) (touched : f ∈ ExactCutFaceBudget.faces (D) cut)
    (five : (orbitFaceDarts (S) f).card = 5) : False := by
  obtain ⟨d,member⟩ := (mem_cutSideTransitionFaces_iff (S) _ f).mp touched
  obtain ⟨onFace,transition⟩ := (mem_orbitFaceSideTransitionDarts_iff (S) _ f d).mp member
  have period : ((S).faceOrbit d).card = 5 := by
    rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,onFace,five]
  let C := NativeDualFaceCycle.vertex rotation sphere (low) d period
  have first : C 0 = (S).vertOf d := by
    simp [C,NativeDualFaceCycle.vertex,NativeDualFaceCycle.dartAt,
      GoertzelV24HexFaceRungType.faceCycleDart]
  have second : C 1 = (S).vertOf ((S).phi d) := by
    simp [C,NativeDualFaceCycle.vertex,NativeDualFaceCycle.dartAt,
      GoertzelV24HexFaceRungType.faceCycleDart]
  have kept : deletedRegionKeep (exactCutVertexSide cut) = (fun v => ¬ cut.side v) := by
    funext v
    apply propext
    simp [deletedRegionKeep]
  rw [kept] at transition
  have different : cut.side (C 0) ≠ cut.side (C 1) := by
    rw [first,second]
    intro same
    exact transition (congrArg Not same)
  have cyclic := NativeOctavalentCutBalance.cyclic_five
    rotation sphere core eight degrees neighbours
  have matched := BalancedFiveShore.matching (D) (graph_geometry rotation sphere (low)) cyclic cut
  apply FiveCyclePortExclusion.no_crossing (D) cut matched C
    (NativeDualFaceCycle.injective rotation sphere (low) d period)
    (NativeDualFaceCycle.adjacent rotation sphere (low) d period) _ _ different
  · exact NativeOctavalentFivePeeling.nonadjacent rotation sphere core eight degrees neighbours
      cut large opposite
  · exact NativeOctavalentFivePeeling.nonadjacent rotation sphere core eight degrees neighbours
      cut.compl opposite (by simpa only [ExactSizedCyclicEdgeCut.compl,not_not] using large)

include sphere eight degrees neighbours in
theorem core_not_touched (cut : ExactSizedCyclicEdgeCut (H) 5)
    (large : 6 ≤ Nat.card {v // cut.side v})
    (opposite : 6 ≤ Nat.card {v // ¬ cut.side v}) :
    (L).symm core ∉ ExactCutFaceBudget.faces (D) cut := by
  intro touched
  obtain ⟨d,member⟩ := (mem_cutSideTransitionFaces_iff (S) _ _).mp touched
  have onFace := ((mem_orbitFaceSideTransitionDarts_iff (S) _ _ d).mp member).1
  have oppositeTouched := NativeOctavalentExactBudget.opposite_touched
    rotation sphere core eight degrees cut _ d member
  have adjacent := NativeDualFaceVertices.adjacent rotation sphere (low) d
  rw [onFace,(L).apply_symm_apply] at adjacent
  have five : (orbitFaceDarts (S) (dartOrbitFace (S) ((S).alpha d))).card = 5 :=
    (NativeDualFaceVertices.length rotation sphere (low) _).trans (neighbours _ adjacent)
  exact no_touched_pentagon rotation sphere core eight degrees neighbours cut large opposite
    _ oppositeTouched five

end
end FourColor.NativeOctavalentFivePurity
