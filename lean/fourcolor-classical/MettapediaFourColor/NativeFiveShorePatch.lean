import MettapediaFourColor.NativeFiveCutBoundaries
import Mettapedia.GraphTheory.FourColor.NativeShoreGraphPatch

/-!
# The original five-cut supplies actual induced shore patches

The induced source cycle supplies distinct port bases. The exact five
cut edges give five degree-two patch vertices. The native facial return
preserves every inner pentagonal/hexagonal face, so the patch inputs are
derived from the original sphere rather than postulated on a new map.
-/
namespace FourColor.NativeFiveShorePatch

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationCutDartDecomposition
open GoertzelV24DeletedRegionRotationSplice GoertzelV24RotationVertexCutProfile
open L0NativeMinimumPerimeter NativeShoreGraphPatch PlanePatchCurvature
open NativeTriangularDual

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
theorem port_unique_of_matching (cut : ExactSizedCyclicEdgeCut H 5)
    (matched : ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : OrbitFace R,
      v ∈ e.val → v ∈ f.val → e = f) :
    Function.Injective (fun p : BoundaryDart (D).toRotationSystem cut.side => p.val.val.fst) := by
  intro p q based
  change p.val.val.fst = q.val.val.fst at based
  have inCut (b : BoundaryDart (D).toRotationSystem cut.side) :
      (⟨b.val.val.edge,b.val.val.edge_mem⟩ : (H).edgeSet) ∈ cut.edgeCut := by
    apply (cut.hcut_eq _).mpr
    exact ⟨b.val.val.fst,b.val.val.snd,by simp [SimpleGraph.Dart.edge],
      by simp [SimpleGraph.Dart.edge],b.val.property,b.property⟩
  have edges := matched _ (inCut p) _ (inCut q) p.val.val.fst
    (Sym2.mem_mk_left _ _) (by
      change p.val.val.fst ∈ q.val.val.edge
      rw [based]
      exact Sym2.mem_mk_left _ _)
  have same : p.val.val.edge = q.val.val.edge := congrArg Subtype.val edges
  rcases (SimpleGraph.dart_edge_eq_iff _ _).mp same with forward | reverse
  · exact Subtype.ext (Subtype.ext forward)
  · have swapped : p.val.val.fst = q.val.val.snd :=
      congrArg (fun d : (H).Dart => d.fst) reverse
    have forbidden : cut.side q.val.val.snd := by
      rw [← swapped]
      exact p.val.property
    exact (q.property forbidden).elim

include sphere degrees in
theorem port_unique (C : cycleGraph 5 ↪g G) (cut : ExactSizedCyclicEdgeCut H 5)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
      (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
      (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) :
    Function.Injective (fun p : BoundaryDart (D).toRotationSystem cut.side => p.val.val.fst) :=
  port_unique_of_matching rotation sphere degrees cut
    (NativeFiveCutBoundaries.matching rotation sphere degrees C cut separates)

theorem port_count (cut : ExactSizedCyclicEdgeCut H 5) :
    Nat.card (BoundaryDart (D).toRotationSystem cut.side) = 5 := by
  have count := GraphShoreIncidenceCount.edgeBoundary_card D {f | cut.side f}
  have edges : GraphShoreIncidenceCount.edgeBoundary D {f | cut.side f} = cut.edgeCut := by
    ext e
    exact (GraphShoreIncidenceCount.mem_edgeBoundary D _ e).trans (cut.hcut_eq e).symm
  rw [edges,cut.hcard_eq] at count
  have same : Nat.card (BoundaryDart (D).toRotationSystem {f | cut.side f}) =
      Nat.card (BoundaryDart (D).toRotationSystem cut.side) := Nat.card_congr (Equiv.refl _)
  simp only [← Nat.card_eq_fintype_card] at count
  omega

include sphere degrees in
theorem patch_geometry_of_unique (cut : ExactSizedCyclicEdgeCut H 5)
    (unique : Function.Injective
      (fun p : BoundaryDart (D).toRotationSystem cut.side => p.val.val.fst))
    (boundary : BoundaryCycle D {f | cut.side f}) :
    Patch (patchData D _ boundary).toRotationSystem ∧
      (∀ f ∈ innerFaces (patchData D _ boundary).toRotationSystem,
        (orbitFaceDarts (patchData D _ boundary).toRotationSystem f).card = 5 ∨
        (orbitFaceDarts (patchData D _ boundary).toRotationSystem f).card = 6) ∧
      (degreeTwo (patchData D _ boundary).toRotationSystem).card = 5 := by
  have geometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)
  have shores := induce_both_sides_connected_of_exactSized
    (NativeTriangularDual.connected rotation sphere)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) cut
  have noIsolated := InducedShoreRotation.no_isolated_of_connected_cycle
    {f | cut.side f} shores.1 cut.hinside_cycle
  have literal := NativeShorePlanePatch.patch D _ boundary geometry shores.1 unique
  have count := NativeShorePlanePatch.degreeTwo_card D _ boundary geometry unique
  have graphCount := graph_degree_two_card D _ boundary noIsolated
  have fivePorts := port_count rotation sphere degrees cut
  have portPositive : 0 < Fintype.card (BoundaryDart (D).toRotationSystem cut.side) := by
    rw [← Nat.card_eq_fintype_card,fivePorts]
    decide
  obtain ⟨reference⟩ := Fintype.card_pos_iff.mp portPositive
  have periods := ShoreInnerFaceTransport.inner_pentahex_of_source D _ boundary reference
    (NativeFiveSixDual.periods rotation sphere degrees)
  have graphResult := graph_patch D _ boundary noIsolated literal
  have periodResult := graph_inner_periods D _ boundary periods
  have shoreFintype :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun f : OrbitFace R => f ∈ ({f | cut.side f} : Set _)) =
      (inferInstance : Fintype ({f | cut.side f} : Set (OrbitFace R))) := Subsingleton.elim _ _
  rw [shoreFintype] at graphResult
  rw [shoreFintype] at periodResult
  try rw [shoreFintype] at graphCount
  refine ⟨graphResult,periodResult,?_⟩
  simp only [← Nat.card_eq_fintype_card] at count
  have same : Nat.card (BoundaryDart (D).toRotationSystem {f | cut.side f}) =
      Nat.card (BoundaryDart (D).toRotationSystem cut.side) := Nat.card_congr (Equiv.refl _)
  omega

include sphere degrees in
theorem patch_geometry (C : cycleGraph 5 ↪g G) (cut : ExactSizedCyclicEdgeCut H 5)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
      (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
      (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d)))
    (boundary : BoundaryCycle D {f | cut.side f}) :
    Patch (patchData D _ boundary).toRotationSystem ∧
      (∀ f ∈ innerFaces (patchData D _ boundary).toRotationSystem,
        (orbitFaceDarts (patchData D _ boundary).toRotationSystem f).card = 5 ∨
        (orbitFaceDarts (patchData D _ boundary).toRotationSystem f).card = 6) ∧
      (degreeTwo (patchData D _ boundary).toRotationSystem).card = 5 :=
  patch_geometry_of_unique rotation sphere degrees cut
    (port_unique rotation sphere degrees C cut separates) boundary

end
end FourColor.NativeFiveShorePatch
