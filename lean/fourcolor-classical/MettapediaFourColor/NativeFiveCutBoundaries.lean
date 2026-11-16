import MettapediaFourColor.MatchingFiveShoreBridge
import MettapediaFourColor.NativeFiveCutGeometry
import Mettapedia.GraphTheory.FourColor.L0NativeMinimumPerimeter

/-!
# Actual simple shore boundaries from an induced source five-cycle

The matching is supplied by the original induced cycle. Cubic tree
counting and cyclic-five connectivity exclude bridges on both shores.
The native facial return then supplies two complete simple boundary
cycles, retaining actual ports, edge support and the original rotations.
Their lengths and the classification of their attachments are not assumed.
-/
namespace FourColor.NativeFiveCutBoundaries

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
open GoertzelV24RotationCutDartDecomposition NativeTriangularDual
open GoertzelV24DeletedRegionRotationSplice GoertzelV24CutTransitionFaceCount
open GoertzelV24ComplementaryRegionBoundaryOrder
open L0NativeMinimumPerimeter
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem dart_at_edge {U : Type} (J : SimpleGraph U) (e : J.edgeSet)
    (v : U) (member : v ∈ e.val) :
    ∃ d : J.Dart, (⟨d.edge,d.edge_mem⟩ : J.edgeSet) = e ∧ d.fst = v := by
  rcases e with ⟨e,adjacent⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases Sym2.mem_iff.mp member with first | second
    · exact ⟨⟨(a,b),adjacent⟩,rfl,first.symm⟩
    · refine ⟨⟨(b,a),adjacent.symm⟩,?_,second.symm⟩
      apply Subtype.ext
      exact Sym2.eq_swap

variable (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem matching (C : cycleGraph 5 ↪g G) (cut : ExactSizedCyclicEdgeCut H 5)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
      (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
      (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) :
    ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : OrbitFace R,
      v ∈ e.val → v ∈ f.val → e = f := by
  intro e he f hf v hv hw
  obtain ⟨a,edgeA,atA⟩ := dart_at_edge H e v hv
  obtain ⟨b,edgeB,atB⟩ := dart_at_edge H f v hw
  have same : a.fst = b.fst := atA.trans atB.symm
  have ca := (NativeSphericalCycleCut.crosses_dart rotation sphere cut.side a).mp
    ((cut.hcut_eq _).mp (edgeA.symm ▸ he))
  have cb := (NativeSphericalCycleCut.crosses_dart rotation sphere cut.side b).mp
    ((cut.hcut_eq _).mp (edgeB.symm ▸ hf))
  rw [← edgeA,← edgeB]
  by_cases inside : cut.side a.fst
  · have hd : cut.side a.fst ∧ ¬ cut.side a.snd := by tauto
    have hb : cut.side b.fst := same ▸ inside
    have he : cut.side b.fst ∧ ¬ cut.side b.snd := by tauto
    exact NativeInducedFiveCut.crossing_matching rotation sphere
      (NativeFiveSixDual.low degrees) C cut.side separates a b hd he same
  · have hd : ¬ cut.side a.fst ∧ ¬¬ cut.side a.snd := by tauto
    have hb : ¬ cut.side b.fst := same ▸ inside
    have he : ¬ cut.side b.fst ∧ ¬¬ cut.side b.snd := by tauto
    have opposite (d : G.Dart) : ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
        (¬ cut.side (dartOrbitFace R d) ∧ ¬¬ cut.side (dartOrbitFace R d.symm)) ∨
        (¬ cut.side (dartOrbitFace R d.symm) ∧ ¬¬ cut.side (dartOrbitFace R d)) := by
      rw [separates]
      tauto
    exact NativeInducedFiveCut.crossing_matching rotation sphere
      (NativeFiveSixDual.low degrees) C (fun f => ¬ cut.side f) opposite a b hd he same

private theorem port (Jdata : Data G) (cut : ExactSizedCyclicEdgeCut G 5) :
    Nonempty (BoundaryDart Jdata.toRotationSystem cut.side) := by
  obtain ⟨e,member⟩ := Finset.card_pos.mp (show 0 < cut.edgeCut.card by rw [cut.hcard_eq]; decide)
  obtain ⟨u,v,hu,hv,inside,outside⟩ := (cut.hcut_eq e).mp member
  have different : u ≠ v := fun same => outside (same ▸ inside)
  have ends : e.val = s(u,v) := sym2_eq_mk_of_mem_of_mem_of_ne hu hv different
  have adjacent : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp (ends ▸ e.property)
  exact ⟨⟨⟨⟨(u,v),adjacent⟩,inside⟩,outside⟩⟩

include sphere degrees in
theorem boundaries_of_matching (cut : ExactSizedCyclicEdgeCut H 5)
    (matched : ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : OrbitFace R,
      v ∈ e.val → v ∈ f.val → e = f) :
    Nonempty (BoundaryCycle D {f | cut.side f}) ∧
      Nonempty (BoundaryCycle D {f | ¬ cut.side f}) := by
  have geometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)
  have cyclic := NativeFiveSixDual.cyclic_five rotation sphere degrees
  have regular : (H).IsRegularOfDegree 3 :=
    (D).toRotationSystem_isCubic_iff.mp geometry.spherical.cubic
  have shores := induce_both_sides_connected_of_exactSized
    (NativeTriangularDual.connected rotation sphere) cyclic cut
  have rightPaths := MatchingFiveShoreBridge.bridge_free regular cyclic cut matched
  have leftPaths := MatchingFiveShoreBridge.bridge_free regular cyclic cut.compl matched
  have equal : {f : OrbitFace R | ¬ cut.compl.side f} = {f | cut.side f} := by
    ext f
    simp [ExactSizedCyclicEdgeCut.compl]
  unfold ExactCutComponent.retainedCutGraph at leftPaths rightPaths
  rw [equal] at leftPaths
  obtain ⟨leftPort⟩ := port D cut
  obtain ⟨rightPort⟩ := port D cut.compl
  have rightComplement : ((H).induce {f | f ∉ ({f | ¬ cut.side f} : Set _)}).Connected := by
    have same : {f : OrbitFace R | f ∉ ({f | ¬ cut.side f} : Set _)} = {f | cut.side f} := by
      ext f
      simp
    rw [same]
    exact shores.1
  exact ⟨boundary_exists D {f | cut.side f} geometry shores.1 shores.2
      cut.hinside_cycle leftPaths leftPort,
    boundary_exists D {f | ¬ cut.side f} geometry shores.2 rightComplement
      cut.houtside_cycle rightPaths rightPort⟩

include sphere degrees in
theorem boundaries (C : cycleGraph 5 ↪g G) (cut : ExactSizedCyclicEdgeCut H 5)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
      (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
      (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) :
    Nonempty (BoundaryCycle D {f | cut.side f}) ∧
      Nonempty (BoundaryCycle D {f | ¬ cut.side f}) :=
  boundaries_of_matching rotation sphere degrees cut
    (matching rotation sphere degrees C cut separates)

include sphere degrees in
theorem port_budget (cut : ExactSizedCyclicEdgeCut H 5)
    (left : BoundaryDart (D).toRotationSystem cut.side)
    (right : BoundaryDart (D).toRotationSystem (fun f => ¬ cut.side f)) :
    Fintype.card (CappedPortFaceIncidence.PortFaceInternal (D).toRotationSystem cut.side left) +
      Fintype.card (CappedPortFaceIncidence.PortFaceInternal (D).toRotationSystem
        (fun f => ¬ cut.side f) right) ≤
      ∑ f ∈ ExactCutFaceBudget.faces D cut,
        ((orbitFaceDarts (D).toRotationSystem f).card-2) := by
  have geometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (D).toRotationSystem geometry.spherical geometry.primalConnected
    geometry.vertexRotationCyclic geometry.edgeBridgeFree
  have shores := induce_both_sides_connected_of_exactSized
    (NativeTriangularDual.connected rotation sphere)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) cut
  have kept : deletedRegionKeep (exactCutVertexSide cut) = (fun f => ¬ cut.side f) := by
    funext f
    apply propext
    simp [deletedRegionKeep]
  have touched : CappedPortFaceIncidence.touchedFaces (D).toRotationSystem cut.side =
      ExactCutFaceBudget.faces D cut := by
    unfold ExactCutFaceBudget.faces cutSideTransitionFaces
    rw [kept]
    exact (CappedPortFaceIncidence.touched_compl (D).toRotationSystem cut.side).symm
  have comparison := CappedPortFaceIncidence.two_port_faces_bound
    (D).toRotationSystem cut.side left right
  rw [touched] at comparison
  simp only [← Nat.card_eq_fintype_card] at comparison ⊢
  refine comparison.trans_eq ?_
  apply Finset.sum_congr rfl
  intro f member
  have count := ExactCutFaceBudget.face_crossings D geometry two cut shores.1 shores.2 f member
  rw [kept,CappedPortFaceIncidence.transition_compl] at count
  rw [count]

include sphere degrees in
theorem bounded_boundaries_of_matching (cut : ExactSizedCyclicEdgeCut H 5)
    (matched : ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : OrbitFace R,
      v ∈ e.val → v ∈ f.val → e = f) :
    ∃ left : BoundaryCycle D {f | cut.side f},
      ∃ right : BoundaryCycle D {f | ¬ cut.side f}, left.walk.length+right.walk.length ≤ 20 := by
  obtain ⟨⟨left⟩,⟨right⟩⟩ := boundaries_of_matching rotation sphere degrees cut matched
  obtain ⟨leftPort⟩ := port D cut
  obtain ⟨rightPort⟩ := port D cut.compl
  have comparison := port_budget rotation sphere degrees cut leftPort rightPort
  have geometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (D).toRotationSystem geometry.spherical geometry.primalConnected
    geometry.vertexRotationCyclic geometry.edgeBridgeFree
  have shores := induce_both_sides_connected_of_exactSized
    (NativeTriangularDual.connected rotation sphere)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) cut
  have lengths (d : (H).Dart) : ((D).toRotationSystem.faceOrbit d).card ≤ 6 := by
    rcases NativeFiveSixDual.periods rotation sphere degrees d with five | six <;> omega
  have budget := ExactCutFaceBudget.perimeter_budget D geometry two lengths cut shores.1 shores.2
  have leftRaw := left.length_eq D _ leftPort
  have rightRaw := right.length_eq D _ rightPort
  simp only [← Nat.card_eq_fintype_card] at leftRaw rightRaw
  have leftLength : left.walk.length = Nat.card
      (CappedPortFaceIncidence.PortFaceInternal (D).toRotationSystem cut.side leftPort) :=
    leftRaw.trans (Nat.card_congr (Equiv.refl _))
  have rightLength : right.walk.length = Nat.card
      (CappedPortFaceIncidence.PortFaceInternal (D).toRotationSystem (fun f => ¬ cut.side f) rightPort) :=
    rightRaw.trans (Nat.card_congr (Equiv.refl _))
  refine ⟨left,right,?_⟩
  rw [leftLength,rightLength]
  simpa only [← Nat.card_eq_fintype_card] using comparison.trans budget.2.2

include sphere degrees in
theorem bounded_boundaries (C : cycleGraph 5 ↪g G) (cut : ExactSizedCyclicEdgeCut H 5)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
      (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
      (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) :
    ∃ left : BoundaryCycle D {f | cut.side f},
      ∃ right : BoundaryCycle D {f | ¬ cut.side f}, left.walk.length+right.walk.length ≤ 20 :=
  bounded_boundaries_of_matching rotation sphere degrees cut
    (matching rotation sphere degrees C cut separates)

end
end FourColor.NativeFiveCutBoundaries
