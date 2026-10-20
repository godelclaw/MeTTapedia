import MettapediaFourColor.InducedFiveCycleCrossings
import Mettapedia.GraphTheory.FourColor.CubicDualInternalSixConnectivity
import Mettapedia.GraphTheory.FourColor.GoertzelV24FramedDualCycleExactBoundary
import Mettapedia.GraphTheory.FourColor.GoertzelV24PlanarBondSpliceEuler
import Mettapedia.GraphTheory.FourColor.CyclicFiveBoundary
import Mettapedia.GraphTheory.FourColor.GoertzelV24DualCycleCrossingInjective

/-!
# The native shore and pure face of an induced dual five-cycle

The actual five crossed edges form a matching. Each connected shore has at
least five vertices and hence contains a cycle. Birkhoff's native five-cut
theorem supplies a shore of exactly five vertices. Cubic degree counting
and the spherical connected-side Euler theorem then supply exactly one
ambient face wholly on that shore.
-/

namespace FourColor.InducedFiveCycleShore

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SimpleGraph
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24MinimalFaceIntersections GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationVertexCutProfile
open GoertzelV24DualPathTransversal GoertzelV24PlanarBondBoundaryOrder
open GoertzelV24DeletedRegionRotationSplice GoertzelV24MinimalFaceSize
open GoertzelV24CubicFourEdgeConnectedSides
open MinimalExceptionalEmbedding (graph rotation)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

private def model : (cycleGraph 5).Walk 0 0 :=
  .cons (show (cycleGraph 5).Adj 0 1 by decide +kernel)
    (.cons (show (cycleGraph 5).Adj 1 2 by decide +kernel)
      (.cons (show (cycleGraph 5).Adj 2 3 by decide +kernel)
        (.cons (show (cycleGraph 5).Adj 3 4 by decide +kernel)
          (.cons (show (cycleGraph 5).Adj 4 0 by decide +kernel) .nil))))

private theorem model_cycle : model.IsCycle := by
  simp [model, SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  (C : cycleGraph 5 ↪g graph original minimal)

local instance graphEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def hom : cycleGraph 5 →g
    interiorDualGraph (orbitFaceBoundary original.toRotationSystem) Finset.univ where
  toFun i := ⟨C i, Finset.mem_univ _⟩
  map_rel' edge := (ActualDualRotation.dual_adj_iff _ _).mp (C.map_adj_iff.mpr edge)

def walk := model.map (hom original minimal C)

theorem walk_cycle : (walk original minimal C).IsCycle :=
  model_cycle.map (fun _ _ eq => C.injective (congrArg Subtype.val eq))

theorem walk_length : (walk original minimal C).length = 5 := rfl

theorem crossing_eq (i : Fin 5) :
    InducedFiveCycleCrossings.crossing original minimal C i =
      dualWalkCrossingEdge (orbitFaceBoundary original.toRotationSystem) Finset.univ
        (pairwiseUniqueSharedInteriorEdges original minimal) (walk original minimal C) i := by
  fin_cases i <;> rfl

def removed : Finset G.edgeSet :=
  dualWalkCrossingEdges (orbitFaceBoundary original.toRotationSystem) Finset.univ
    (pairwiseUniqueSharedInteriorEdges original minimal) (walk original minimal C)

theorem crossing_mem (i : Fin 5) :
    InducedFiveCycleCrossings.crossing original minimal C i ∈ removed original minimal C := by
  apply (mem_dualWalkCrossingEdges_iff _ _ _ _ _).mpr
  exact ⟨i, (crossing_eq original minimal C i).symm⟩

theorem removed_card : (removed original minimal C).card = 5 := by
  exact (card_dualWalkCrossingEdges_eq_length_of_isCycle_core _ _
    (orbitFace_incidence_le_two original.toRotationSystem) _ _
    (walk_cycle original minimal C)).trans (walk_length original minimal C)

theorem removed_matching (e f : G.edgeSet)
    (he : e ∈ removed original minimal C) (hf : f ∈ removed original minimal C)
    (v : V) (hv : v ∈ e.val) (hw : v ∈ f.val) : e = f := by
  obtain ⟨i, rfl⟩ := (mem_dualWalkCrossingEdges_iff _ _ _ _ e).mp he
  obtain ⟨j, rfl⟩ := (mem_dualWalkCrossingEdges_iff _ _ _ _ f).mp hf
  change Fin 5 at i j
  rw [← crossing_eq original minimal C i] at hv
  rw [← crossing_eq original minimal C j] at hw
  rw [← crossing_eq original minimal C i, ← crossing_eq original minimal C j]
  apply InducedFiveCycleCrossings.crossing_eq_of_incident original minimal C i j v
  · exact (mem_simpleGraphRotationSystem_endpoints_iff original _ _).mpr hv
  · exact (mem_simpleGraphRotationSystem_endpoints_iff original _ _).mpr hw

/-- All five cut darts have distinct vertices on either chosen shore. -/
theorem five_le_side (side : V → Prop)
    (boundary : crossingEdgeFinset G side = removed original minimal C) :
    5 ≤ Nat.card {v // side v} := by
  classical
  let vertex : CrossingSideDart G side → {v // side v} := fun d => ⟨d.val.fst, d.property.1⟩
  have injective : Function.Injective vertex := by
    intro d e eq
    have same : d.val.fst = e.val.fst := congrArg Subtype.val eq
    apply crossingSideDart_edge_injective side
    apply removed_matching original minimal C (v := d.val.fst)
    · rw [← boundary, mem_crossingEdgeFinset_iff]
      exact ⟨d.val.fst, d.val.snd, by simp [SimpleGraph.Dart.edge],
        by simp [SimpleGraph.Dart.edge], d.property.1, d.property.2⟩
    · rw [← boundary, mem_crossingEdgeFinset_iff]
      exact ⟨e.val.fst, e.val.snd, by simp [SimpleGraph.Dart.edge],
        by simp [SimpleGraph.Dart.edge], e.property.1, e.property.2⟩
    · exact Sym2.mem_mk_left _ _
    · rw [same]
      exact Sym2.mem_mk_left _ _
  have bound := Fintype.card_le_of_injective vertex injective
  have count : Fintype.card (CrossingSideDart G side) = 5 := by
    rw [← card_crossingEdgeFinset_eq_card_crossingSideDart, boundary, removed_card]
  simpa only [Nat.card_eq_fintype_card, count] using bound

/-- No choice of a favourable shore is assumed. The actual cycle separates,
its matching forces cycles on both shores, and native minimality chooses a
five-vertex one. -/
theorem exists_small_shore :
    ∃ cut : ExactSizedCyclicEdgeCut G 5,
      cut.edgeCut = removed original minimal C ∧
      (G.induce {v | cut.side v}).Connected ∧
      (G.induce {v | ¬ cut.side v}).Connected ∧ Nat.card {v // cut.side v} = 5 := by
  classical
  have regular : G.IsRegularOfDegree 3 :=
    fun v => (degree_instance_independent v _ _).trans
      ((original.toRotationSystem_isCubic_iff.mp minimal.spherical.cubic) v)
  have connected : G.Connected := by
    simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
      using minimal.primalConnected
  obtain ⟨component, exactBoundary, inside, outside⟩ :=
    GoertzelV24FramedDualCycleExactBoundary.exists_component_exactBoundary_connectedSides_of_dualCycle
      original minimal.facesTwoSided
      (orbitFaceInteriorDual_connected original.toRotationSystem minimal.spherical.cubic
        minimal.primalConnected minimal.vertexRotationCyclic)
      connected minimal.spherical.euler (pairwiseUniqueSharedInteriorEdges original minimal)
      (walk original minimal C) (walk_cycle original minimal C)
  let side : V → Prop := fun v => v ∈ component.supp
  have boundary : crossingEdgeFinset G side = removed original minimal C := by
    unfold removed
    rw [← exactBoundary]
    ext e
    exact (mem_crossingEdgeFinset_iff side e).trans
      (GoertzelV24FiniteDeletionCyclicCut.mem_componentCrossingEdges_iff _ _ e).symm
  have opposite : crossingEdgeFinset G (fun v => ¬ side v) = removed original minimal C := by
    rw [crossingEdgeFinset_compl, boundary]
  have lower := five_le_side original minimal C side boundary
  have lowerOpp := five_le_side original minimal C (fun v => ¬ side v) opposite
  have cycles (s : V → Prop) (h : crossingEdgeFinset G s = removed original minimal C)
      (lower : 5 ≤ Nat.card {v // s v}) : HasCycleOnSide G s := by
    have size : Nat.card (CrossingSideDart G s) = 5 := by
      rw [Nat.card_eq_fintype_card,
        ← card_crossingEdgeFinset_eq_card_crossingSideDart, h, removed_card]
    apply CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
      (fun v => (degree_instance_independent v _ _).trans (regular v)) s
    · apply Fintype.card_pos_iff.mp
      rw [← Nat.card_eq_fintype_card]
      omega
    · simpa only [← Nat.card_eq_fintype_card] using
        (show Nat.card (CrossingSideDart G s) < Nat.card {v // s v} + 2 by omega)
  let cut : ExactSizedCyclicEdgeCut G 5 :=
    { edgeCut := removed original minimal C
      side := side
      hcut_eq := fun e => by rw [← boundary, mem_crossingEdgeFinset_iff]
      hcard_eq := removed_card original minimal C
      hinside_cycle := cycles side boundary lower
      houtside_cycle := cycles (fun v => ¬ side v) opposite lowerOpp }
  have size_eq (k : ExactSizedCyclicEdgeCut G 5) :
      (exactCutVertexSide k).card = Nat.card {v // k.side v} := by
    simp [exactCutVertexSide, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases exactCyclicFiveEdgeCut_has_five_vertex_shore_of_vertexMinimalTaitCounterexample
      original minimal cut with small | small
  · exact ⟨cut, rfl, inside, outside, (size_eq cut).symm.trans small⟩
  · refine ⟨cut.compl, rfl, outside, ?_, (size_eq cut.compl).symm.trans small⟩
    change (G.induce {v | ¬¬ side v}).Connected
    have sets : {v : V | ¬¬ side v} = {v : V | side v} := by
      ext v
      exact not_not
    rw [sets]
    exact inside

include minimal in
/-- Cubic counting and connected-side Euler supply one whole ambient face
on the actual five-vertex shore. The face is not supplied as a hypothesis. -/
theorem pure_face_count (cut : ExactSizedCyclicEdgeCut G 5)
    (inside : (G.induce {v | cut.side v}).Connected)
    (outside : (G.induce {v | ¬ cut.side v}).Connected)
    (small : Nat.card {v // cut.side v} = 5) :
    (orbitFacesAllOnSide original.toRotationSystem cut.side).card = 1 := by
  classical
  have regular : G.IsRegularOfDegree 3 :=
    fun v => (degree_instance_independent v _ _).trans
      ((original.toRotationSystem_isCubic_iff.mp minimal.spherical.cubic) v)
  have connected : G.Connected := by
    simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
      using minimal.primalConnected
  have boundary : crossingEdgeFinset G cut.side = cut.edgeCut := by
    ext e
    exact (mem_crossingEdgeFinset_iff cut.side e).trans (cut.hcut_eq e).symm
  have balance := card_crossing_add_twice_internal_eq_three_mul
    (fun v => (degree_instance_independent v _ _).trans (regular v)) cut.side
  rw [boundary, cut.hcard_eq, small] at balance
  have edges : Nat.card (G.induce {v | cut.side v}).edgeSet = 5 := by omega
  have edges' : (graphEdgesAllOnSide G cut.side).card = 5 := by
    rw [card_graphEdgesAllOnSide_eq_card_inducedEdgeSet]
    simpa only [Nat.card_eq_fintype_card] using edges
  let deleted := Finset.univ.filter (fun v => ¬ cut.side v)
  have keep_eq : deletedRegionKeep deleted = cut.side := by
    funext v
    apply propext
    simp [deletedRegionKeep, deleted]
  have ranks := GoertzelV24PlanarBondSpliceEuler.planarBond_exact_sideRanks_and_transitionCount
    original deleted minimal.spherical minimal.facesTwoSided connected
    minimal.vertexRotationCyclic (keep_eq ▸ inside) (keep_eq ▸ outside)
  have rank := ranks.1
  have vertices : sideVertexCount cut.side = 5 := by
    rw [sideVertexCount_eq_card_sideVertex, ← Nat.card_eq_fintype_card]
    exact small
  rw [keep_eq, vertices, edges'] at rank
  omega

end
end FourColor.InducedFiveCycleShore
