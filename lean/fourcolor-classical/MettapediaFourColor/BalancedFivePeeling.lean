import MettapediaFourColor.BalancedFiveShore

/-!
# Strict five-cut peeling from a joint curvature budget

The actual two shore boundaries have length ten. Inward restriction
retains a cyclic five-cut and removes ten original vertices. Thus every
shore with a nonterminal complement has size five modulo ten. Pointwise
facial upper bounds are replaced by the explicit joint touched-face bound.
-/
namespace FourColor.BalancedFivePeeling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CyclicExactCutConnectedSides
open GoertzelV24DeletedRegionRotationSplice GoertzelV24ComplementaryRegionBoundaryOrder
open GoertzelV24RotationCutDartDecomposition GoertzelV24RotationVertexCutProfile
open L0NativeMinimumPerimeter NativeShorePlanePatch NativeShoreGraphPatch
open InducedShoreRotation PlanePatchCurvature
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

def Budget : Prop := ∀ cut : ExactSizedCyclicEdgeCut G 5,
  (∑ f ∈ ExactCutFaceBudget.faces data cut,
    ((orbitFaceDarts data.toRotationSystem f).card - 2)) ≤ 20

variable (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
  (cyclic : CyclicallyFiveEdgeConnected G)

include sphere cyclic in
theorem port_budget (cut : ExactSizedCyclicEdgeCut G 5)
    (left : BoundaryDart data.toRotationSystem cut.side)
    (right : BoundaryDart data.toRotationSystem (fun v => ¬ cut.side v)) :
    Fintype.card (CappedPortFaceIncidence.PortFaceInternal data.toRotationSystem cut.side left) +
      Fintype.card (CappedPortFaceIncidence.PortFaceInternal data.toRotationSystem
        (fun v => ¬ cut.side v) right) ≤
      ∑ f ∈ ExactCutFaceBudget.faces data cut,
        ((orbitFaceDarts data.toRotationSystem f).card - 2) := by
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    data.toRotationSystem sphere.spherical sphere.primalConnected sphere.vertexRotationCyclic
    sphere.edgeBridgeFree
  have shores := induce_both_sides_connected_of_exactSized
    (NativeCubicMinimumShore.connected data sphere) cyclic cut
  have kept : deletedRegionKeep (exactCutVertexSide cut) = (fun v => ¬ cut.side v) := by
    funext v
    apply propext
    simp [deletedRegionKeep]
  have touched : CappedPortFaceIncidence.touchedFaces data.toRotationSystem cut.side =
      ExactCutFaceBudget.faces data cut := by
    unfold ExactCutFaceBudget.faces cutSideTransitionFaces
    rw [kept]
    exact (CappedPortFaceIncidence.touched_compl data.toRotationSystem cut.side).symm
  have comparison := CappedPortFaceIncidence.two_port_faces_bound
    data.toRotationSystem cut.side left right
  rw [touched] at comparison
  simp only [← Nat.card_eq_fintype_card] at comparison ⊢
  refine comparison.trans_eq ?_
  apply Finset.sum_congr rfl
  intro f member
  have count := ExactCutFaceBudget.face_crossings data sphere two cut shores.1 shores.2 f member
  rw [kept,CappedPortFaceIncidence.transition_compl] at count
  rw [count]

variable (periods : ∀ d, 5 ≤ (data.toRotationSystem.faceOrbit d).card)
  (budget : Budget data)

include sphere cyclic periods budget in
theorem ten_geometry (cut : ExactSizedCyclicEdgeCut G 5)
    (large : 6 ≤ Nat.card {v // cut.side v})
    (opposite : 6 ≤ Nat.card {v // ¬ cut.side v}) :
    ∃ left : BoundaryCycle data {v | cut.side v},
      ∃ right : BoundaryCycle data {v | ¬ cut.side v},
        left.walk.length = 10 ∧ right.walk.length = 10 := by
  obtain ⟨⟨left⟩,⟨right⟩⟩ := BalancedFiveShore.boundaries data sphere cyclic cut
  obtain ⟨leftPort⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (BoundaryDart data.toRotationSystem cut.side) by
      rw [← Nat.card_eq_fintype_card,BalancedFiveShore.port_count data cut]
      decide)
  obtain ⟨rightPort⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (BoundaryDart data.toRotationSystem cut.compl.side) by
      rw [← Nat.card_eq_fintype_card,BalancedFiveShore.port_count data cut.compl]
      decide)
  have comparison := (port_budget data sphere cyclic cut leftPort rightPort).trans (budget cut)
  have leftRaw := left.length_eq data _ leftPort
  have rightRaw := right.length_eq data _ rightPort
  simp only [← Nat.card_eq_fintype_card] at leftRaw rightRaw comparison
  have leftLength : left.walk.length = Nat.card
      (CappedPortFaceIncidence.PortFaceInternal data.toRotationSystem cut.side leftPort) :=
    leftRaw.trans (Nat.card_congr (Equiv.refl _))
  have rightLength : right.walk.length = Nat.card
      (CappedPortFaceIncidence.PortFaceInternal data.toRotationSystem (fun v => ¬ cut.side v)
        rightPort) :=
    rightRaw.trans (Nat.card_congr (Equiv.refl _))
  rw [← leftLength,← rightLength] at comparison
  have lowerLeft := BalancedFiveShore.boundary_lower data sphere cyclic periods cut left large
  have lowerRight := BalancedFiveShore.boundary_lower data sphere cyclic periods
    cut.compl right opposite
  exact ⟨left,right,by omega,by omega⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem shore_fintype (cut : ExactSizedCyclicEdgeCut G 5) :
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
      (fun v : V => v ∈ ({v | cut.side v} : Set V)) =
      (inferInstance : Fintype ({v | cut.side v} : Set V)) := Subsingleton.elim _ _

include sphere cyclic periods in
theorem interior_count (cut : ExactSizedCyclicEdgeCut G 5)
    (boundary : BoundaryCycle data {v | cut.side v}) :
    Nat.card {v // PlanePatchInwardCut.interiorSide data _ boundary v} + boundary.walk.length =
      Nat.card {v // cut.side v} := by
  obtain ⟨patch,_,_⟩ := BalancedFiveShore.patch_geometry data sphere cyclic periods cut boundary
  have partition := PatchInteriorDensity.vertex_partition (patchData data _ boundary)
  have outer := graph_outer_length data _ boundary
  rw [shore_fintype cut] at outer
  have perimeter : (boundaryVertices (patchData data _ boundary).toRotationSystem).card =
      boundary.walk.length := (patch.boundary_partition.trans patch.outer_length.symm).trans outer
  have innerEq : PlanePatchInwardCut.interiorSide data {v | cut.side v} boundary =
      fun v => ∃ inside : v ∈ ({v | cut.side v} : Set V),
        (⟨v,inside⟩ : {v | cut.side v}) ∉
          boundaryVertices (patchData data _ boundary).toRotationSystem := by
    unfold PlanePatchInwardCut.interiorSide
    rw [shore_fintype cut]
  let equivalence : {v // PlanePatchInwardCut.interiorSide data _ boundary v} ≃
      {v : {v | cut.side v} //
        v ∉ boundaryVertices (patchData data _ boundary).toRotationSystem} := {
    toFun := fun v => by
      have inner := (congrFun innerEq v.val).mp v.property
      exact ⟨⟨v.val,inner.choose⟩,inner.choose_spec⟩
    invFun := fun v => ⟨v.val.val,(congrFun innerEq v.val.val).mpr ⟨v.val.property,v.property⟩⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have count := Nat.card_congr equivalence
  simp only [← Nat.card_eq_fintype_card] at partition
  rw [perimeter] at partition
  have same : Nat.card ({v | cut.side v} : Set V) = Nat.card {v // cut.side v} :=
    Nat.card_congr (Equiv.refl _)
  omega

include sphere cyclic periods in
theorem inward (cut : ExactSizedCyclicEdgeCut G 5)
    (boundary : BoundaryCycle data {v | cut.side v})
    (large : 6 ≤ Nat.card {v // cut.side v}) (ten : boundary.walk.length = 10) :
    ∃ next : ExactSizedCyclicEdgeCut G 5,
      next.side = PlanePatchInwardCut.interiorSide data _ boundary ∧
      Nat.card {v // next.side v} + 10 = Nat.card {v // cut.side v} ∧
      Nat.card {v // next.side v} < Nat.card {v // cut.side v} := by
  obtain ⟨patch,_,ports⟩ := BalancedFiveShore.patch_geometry data sphere cyclic periods cut boundary
  have budgetLemma := PlanePatchInwardCut.boundary_card_bound data _ boundary
  rw [shore_fintype cut] at budgetLemma
  have bound := budgetLemma patch
  rw [ports,ten] at bound
  let inner := PlanePatchInwardCut.interiorSide data _ boundary
  have inside := BalancedFiveShore.interior_cycle data sphere cyclic periods cut boundary large
  have outside : HasCycleOnSide G (fun v => ¬ inner v) :=
    cut.houtside_cycle.mono (fun _ notInside inside => notInside inside.choose)
  have lower := MatchingFiveShoreBridge.boundary_lower cyclic inner inside outside
  have edges : GraphShoreIncidenceCount.edgeBoundary data {v | inner v} =
      crossingEdgeFinset G inner := by
    ext e
    exact (GraphShoreIncidenceCount.mem_edgeBoundary data _ e).trans
      (mem_crossingEdgeFinset_iff inner e).symm
  rw [edges] at bound
  let next : ExactSizedCyclicEdgeCut G 5 := {
    edgeCut := crossingEdgeFinset G inner
    side := inner
    hcut_eq := mem_crossingEdgeFinset_iff inner
    hcard_eq := by omega
    hinside_cycle := inside
    houtside_cycle := outside }
  have count := interior_count data sphere cyclic periods cut boundary
  rw [ten] at count
  change Nat.card {v // inner v} + 10 = Nat.card {v // cut.side v} at count
  exact ⟨next,rfl,count,by change Nat.card {v // inner v} < _; omega⟩

include sphere cyclic periods budget in
theorem size_mod_ten (cut : ExactSizedCyclicEdgeCut G 5)
    (outside : 6 ≤ Nat.card {v // ¬ cut.side v}) :
    ∃ n : ℕ, Nat.card {v // cut.side v} = 5 + 10*n := by
  have prove : ∀ size : ℕ, ∀ current : ExactSizedCyclicEdgeCut G 5,
      Nat.card {v // current.side v} = size → 6 ≤ Nat.card {v // ¬ current.side v} →
      ∃ n : ℕ, size = 5+10*n := by
    intro size
    induction size using Nat.strong_induction_on with
    | _ size induction =>
      intro current count complement
      have lower := BalancedFiveShore.shore_lower data sphere cyclic current
      by_cases small : Nat.card {v // current.side v} = 5
      · exact ⟨0,by omega⟩
      have large : 6 ≤ Nat.card {v // current.side v} := by omega
      obtain ⟨boundary,_,ten,_⟩ :=
        ten_geometry data sphere cyclic periods budget current large complement
      obtain ⟨next,inside,loss,strict⟩ :=
        inward data sphere cyclic periods current boundary large ten
      let inclusion : {v // ¬ current.side v} → {v // ¬ next.side v} :=
        fun v => ⟨v.val,fun kept => v.property ((congrFun inside v.val).mp kept).choose⟩
      have injective : Function.Injective inclusion := by
        intro v w same
        exact Subtype.ext (congrArg (fun v : {v // ¬ next.side v} => v.val) same)
      have monotone := Fintype.card_le_of_injective inclusion injective
      simp only [← Nat.card_eq_fintype_card] at monotone
      have nextOutside : 6 ≤ Nat.card {v // ¬ next.side v} := by omega
      obtain ⟨n,measure⟩ := induction (Nat.card {v // next.side v}) (by omega) next rfl nextOutside
      exact ⟨n+1,by omega⟩
  exact prove _ cut rfl outside

end
end FourColor.BalancedFivePeeling
