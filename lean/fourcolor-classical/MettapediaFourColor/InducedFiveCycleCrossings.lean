import MettapediaFourColor.MinimalExceptionalEmbedding
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# An induced dual five-cycle crosses a primal matching

At a cubic primal vertex the three actual incident faces form a dual
triangle. An induced five-cycle cannot contain all three. Consequently two
of its crossed primal edges cannot meet there: their face pairs would be
the same remaining pair, contrary to uniqueness of shared primal edges.

The statement concerns actual crossed edges. It supplies the matching
needed to apply the native cyclic-five-cut theorem; it is not itself the
pentagonal-shore or the induced-five-cycle filling theorem.
-/

namespace FourColor.InducedFiveCycleCrossings

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SimpleGraph
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24MinimalFaceIntersections GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationVertexCutProfile
open MinimalExceptionalEmbedding (graph rotation)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

private theorem step_edge : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) := by decide +kernel

private theorem no_triangle : ∀ i j k : Fin 5,
    (cycleGraph 5).Adj i j → (cycleGraph 5).Adj j k →
      (cycleGraph 5).Adj k i → False := by decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  (C : cycleGraph 5 ↪g graph original minimal)

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

def faces : Finset (OrbitFace original.toRotationSystem) := Finset.univ.image C

theorem face_mem (i : Fin 5) : C i ∈ faces original minimal C :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

def crossing (i : Fin 5) : G.edgeSet :=
  sharedInteriorEdgeOfAdjOfPairwiseUnique (orbitFaceBoundary original.toRotationSystem)
    Finset.univ (pairwiseUniqueSharedInteriorEdges original minimal)
    ((ActualDualRotation.dual_adj_iff _ _).mp (C.map_adj_iff.mpr (step_edge i)))

theorem crossing_left (i : Fin 5) : crossing original minimal C i ∈
    orbitFaceBoundary original.toRotationSystem (C i) :=
  sharedInteriorEdgeOfAdjOfPairwiseUnique_mem_faceBoundary_left _ _ _ _

theorem crossing_right (i : Fin 5) : crossing original minimal C i ∈
    orbitFaceBoundary original.toRotationSystem (C (i + 1)) :=
  sharedInteriorEdgeOfAdjOfPairwiseUnique_mem_faceBoundary_right _ _ _ _

/-- At every actual primal vertex, at least one of its three cyclic face
readings is absent from the induced five-cycle. -/
theorem missing_at_vertex (d : G.Dart) :
    ∃ f ∈ ({dartOrbitFace original.toRotationSystem d,
      dartOrbitFace original.toRotationSystem (original.toRotationSystem.rho d),
      dartOrbitFace original.toRotationSystem
        (original.toRotationSystem.rho (original.toRotationSystem.rho d))} :
          Finset (OrbitFace original.toRotationSystem)), f ∉ faces original minimal C := by
  classical
  let RS := original.toRotationSystem
  let a := dartOrbitFace RS d
  let b := dartOrbitFace RS (RS.rho d)
  let c := dartOrbitFace RS (RS.rho (RS.rho d))
  have corner := ActualDualRotation.corner_at_vertex RS minimal.facesTwoSided
    (pairwiseUniqueSharedInteriorEdges original minimal) minimal.spherical.cubic
    minimal.vertexRotationCyclic d
  have ab : (graph original minimal).Adj a b := corner.2.1
  have bc : (graph original minimal).Adj b c :=
    (ExceptionalCoreOrientation.Corner.rotate (rotation original minimal)
      (MinimalExceptionalEmbedding.triangular original minimal) corner).1.symm
  have ca : (graph original minimal).Adj c a := corner.1.symm
  by_contra! all
  have ha := all a (by simp [a, RS])
  have hb := all b (by simp [b, RS])
  have hc := all c (by simp [c, RS])
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc
  apply no_triangle i j k
  · exact C.map_adj_iff.mp (by simpa only [hi, hj] using ab)
  · exact C.map_adj_iff.mp (by simpa only [hj, hk] using bc)
  · exact C.map_adj_iff.mp (by simpa only [hk, hi] using ca)

/-- The crossed edges form a matching in the original primal graph.
Endpoint incidence is retained, not inferred from an abstract dual picture. -/
theorem crossing_eq_of_incident (i j : Fin 5) (v : V)
    (hi : v ∈ original.toRotationSystem.endpoints (crossing original minimal C i))
    (hj : v ∈ original.toRotationSystem.endpoints (crossing original minimal C j)) :
    crossing original minimal C i = crossing original minimal C j := by
  classical
  let RS := original.toRotationSystem
  obtain ⟨d, _, hd⟩ := RS.mem_endpoints_iff.mp hi
  let T : Finset (OrbitFace RS) :=
    {dartOrbitFace RS d, dartOrbitFace RS (RS.rho d),
      dartOrbitFace RS (RS.rho (RS.rho d))}
  let selected := T.filter (· ∈ faces original minimal C)
  obtain ⟨missing, hm, hn⟩ := missing_at_vertex original minimal C d
  have proper : selected ⊂ T := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro eq
    have member : missing ∈ selected := eq.symm ▸ hm
    exact hn (Finset.mem_filter.mp member).2
  have Tle : T.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le (dartOrbitFace RS (RS.rho d))
        ({dartOrbitFace RS (RS.rho (RS.rho d))} : Finset (OrbitFace RS))
      simpa using Nat.add_le_add_right this 1)
  have selectedLe : selected.card ≤ 2 := by have := Finset.card_lt_card proper; omega
  have local_mem {edge : G.edgeSet} {f : OrbitFace RS}
      (incident : v ∈ RS.endpoints edge) (on_face : edge ∈ orbitFaceBoundary RS f)
      (chosen : f ∈ faces original minimal C) : f ∈ selected := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, chosen⟩
    exact ActualDualRotation.face_mem_vertex_triangle RS
      (PhysicalForkCodeFaces.cubic3_of RS minimal.spherical.cubic minimal.vertexRotationCyclic)
      d (hd.symm ▸ incident) on_face
  have pair : ({C i, C (i + 1)} : Finset (OrbitFace RS)) ⊆ selected := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact local_mem hi (crossing_left original minimal C i) (face_mem original minimal C i)
    · rw [Finset.mem_singleton] at hf
      subst f
      exact local_mem hi (crossing_right original minimal C i) (face_mem original minimal C (i + 1))
  have distinct : C i ≠ C (i + 1) := (C.map_adj_iff.mpr (step_edge i)).ne
  have selected_eq : selected = {C i, C (i + 1)} := by
    symm
    apply Finset.eq_of_subset_of_card_le pair
    simpa only [Finset.card_pair distinct] using selectedLe
  have first := local_mem hj (crossing_left original minimal C j) (face_mem original minimal C j)
  have second := local_mem hj (crossing_right original minimal C j)
    (face_mem original minimal C (j + 1))
  rw [selected_eq, Finset.mem_insert, Finset.mem_singleton] at first second
  have different : C j ≠ C (j + 1) := (C.map_adj_iff.mpr (step_edge j)).ne
  rcases first with first | first <;> rcases second with second | second
  · exact (different (first.trans second.symm)).elim
  · apply edge_eq_of_mem_distinct_orbitFace_pair original minimal distinct
      (crossing_left original minimal C i) (crossing_right original minimal C i)
    · simpa only [first] using crossing_left original minimal C j
    · simpa only [second] using crossing_right original minimal C j
  · apply edge_eq_of_mem_distinct_orbitFace_pair original minimal distinct
      (crossing_left original minimal C i) (crossing_right original minimal C i)
    · simpa only [second] using crossing_right original minimal C j
    · simpa only [first] using crossing_left original minimal C j
  · exact (different (first.trans second.symm)).elim

end
end FourColor.InducedFiveCycleCrossings
