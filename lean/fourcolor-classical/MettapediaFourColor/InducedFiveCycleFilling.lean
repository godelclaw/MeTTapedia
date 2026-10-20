import MettapediaFourColor.InducedFiveCycleShore

/-!
# Native filling of an induced dual five-cycle

The five crossed primal edges form a matching, the native five-cut theorem
supplies a five-vertex shore, and connected-side Euler supplies a whole face
there. Facial simplicity and minimum length five make that face pentagonal
and incident with every vertex on the shore. Its actual dual vertex has
degree five and meets every vertex of the original induced five-cycle.

This uses Birkhoff's short-cut mathematics and the faithful dual rotation;
it does not use configuration reducibility or the complete theorem.
-/

namespace FourColor.InducedFiveCycleFilling

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SimpleGraph
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24MinimalFaceIntersections GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationVertexCutProfile
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24MinimalFaceSize
open GoertzelV24OrbitFaceWalk
open GoertzelV24OrbitFaceTwoSided
open MinimalExceptionalEmbedding (graph rotation)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)

local instance graphEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

include minimal in
/-- A pure face on a five-vertex shore is pentagonal and visits every
vertex of that shore. The witnessing darts belong to this same face. -/
theorem pure_face_geometry (side : V → Prop) (small : Nat.card {v // side v} = 5)
    (f : OrbitFace original.toRotationSystem)
    (pure : OrbitFaceAllOnSide original.toRotationSystem side f) :
    (orbitFaceDarts original.toRotationSystem f).card = 5 ∧
      ∀ v, side v → ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace original.toRotationSystem d = f := by
  classical
  obtain ⟨root, rfl⟩ := exists_dartOrbitFace_eq original.toRotationSystem f
  obtain ⟨cycle, simple, darts, _⟩ := exists_rootedFaceCycle original
    minimal.spherical.cubic minimal.facesTwoSided root
  have nodup : ((faceOrbitDarts original root).map (fun d : G.Dart => d.fst)).Nodup := by
    rw [← darts, SimpleGraph.Walk.map_fst_darts]
    exact simple.nodup_dropLast_support
  let vertex : ↑(orbitFaceDarts original.toRotationSystem
      (dartOrbitFace original.toRotationSystem root)) → {v // side v} :=
    fun d => ⟨d.val.fst, pure d.val d.property⟩
  have injective : Function.Injective vertex := by
    intro d e eq
    apply Subtype.ext
    apply List.inj_on_of_nodup_map nodup
    · exact (mem_faceOrbitDarts_iff original root d.val).mpr
        ((mem_orbitFaceDarts_iff _ _ _).mp d.property)
    · exact (mem_faceOrbitDarts_iff original root e.val).mpr
        ((mem_orbitFaceDarts_iff _ _ _).mp e.property)
    · exact congrArg Subtype.val eq
  have upper := Fintype.card_le_of_injective vertex injective
  have count : Fintype.card {v // side v} = 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact small
  have lower := orbitFaceMinimumFive_of_vertexMinimalTaitCounterexample original minimal
    (dartOrbitFace original.toRotationSystem root)
  rw [orbitFaceBoundarySimple_of_twoSided original.toRotationSystem minimal.facesTwoSided
    (dartOrbitFace original.toRotationSystem root)] at lower
  have face_count : (orbitFaceDarts original.toRotationSystem
      (dartOrbitFace original.toRotationSystem root)).card = 5 := by
    simp only [Fintype.card_coe, count] at upper
    exact Nat.le_antisymm upper lower
  have card_eq : Fintype.card ↑(orbitFaceDarts original.toRotationSystem
      (dartOrbitFace original.toRotationSystem root)) = Fintype.card {v // side v} := by
    simp only [Fintype.card_coe, face_count, count]
  have surjective : Function.Surjective vertex :=
    ((Fintype.bijective_iff_injective_and_card vertex).mpr ⟨injective, card_eq⟩).2
  refine ⟨face_count, fun v hv => ?_⟩
  obtain ⟨d, hd⟩ := surjective ⟨v, hv⟩
  exact ⟨d.val, congrArg Subtype.val hd, (mem_orbitFaceDarts_iff _ _ _).mp d.property⟩

/-- Both endpoints of an edge of a pure face lie on its chosen shore. -/
theorem pure_edge_endpoints (side : V → Prop) (f : OrbitFace original.toRotationSystem)
    (pure : OrbitFaceAllOnSide original.toRotationSystem side f)
    (e : G.edgeSet) (on_face : e ∈ orbitFaceBoundary original.toRotationSystem f) :
    ∀ v ∈ e.val, side v := by
  obtain ⟨d, member, edge⟩ := (mem_orbitFaceBoundary_iff original.toRotationSystem f e).mp on_face
  have first : side d.fst := pure d member
  have next : original.toRotationSystem.phi d ∈ orbitFaceDarts original.toRotationSystem f := by
    rw [mem_orbitFaceDarts_iff, dartOrbitFace_phi_eq]
    exact (mem_orbitFaceDarts_iff _ _ _).mp member
  have second : side d.snd := by
    have h := pure (original.toRotationSystem.phi d) next
    have base := original.toRotationSystem.vert_phi_eq_vert_alpha d
    change (original.toRotationSystem.phi d).fst = d.snd at base
    change side (original.toRotationSystem.phi d).fst at h
    exact base ▸ h
  intro v hv
  have value := congrArg Subtype.val edge
  change d.edge = e.val at value
  rw [← value] at hv
  rcases (Sym2.mem_iff.mp hv) with rfl | rfl
  · exact first
  · exact second

/-- The actual dart equivalence identifies dual degree with the whole
original face length, including every incidence. -/
theorem dual_degree (f : OrbitFace original.toRotationSystem) :
    (graph original minimal).degree f = (orbitFaceDarts original.toRotationSystem f).card := by
  classical
  let E := ActualDualRotation.darts original.toRotationSystem minimal.facesTwoSided
    (pairwiseUniqueSharedInteriorEdges original minimal)
  let restrict : ↑(orbitFaceDarts original.toRotationSystem f) ≃
      {d : (graph original minimal).Dart // d.fst = f} :=
    E.subtypeEquiv (fun d => by
      exact mem_orbitFaceDarts_iff original.toRotationSystem f d)
  have same := Fintype.card_congr restrict
  have target : Fintype.card {d : (graph original minimal).Dart // d.fst = f} =
      (graph original minimal).degree f := by
    rw [Fintype.card_subtype]
    exact ((graph original minimal).dart_fst_fiber_card_eq_degree f).trans
      (SimpleGraph.degree_instance_independent f _ _).symm
  simpa only [Fintype.card_coe, target] using same.symm

/-- **Native induced-five-cycle filling.** The five-cycle itself supplies
a common degree-five neighbour; no such neighbour is assumed. -/
theorem common_neighbor (C : cycleGraph 5 ↪g graph original minimal) :
    ∃ f : OrbitFace original.toRotationSystem,
      (graph original minimal).degree f = 5 ∧ ∀ i, (graph original minimal).Adj f (C i) := by
  classical
  obtain ⟨cut, boundary, inside, outside, small⟩ :=
    InducedFiveCycleShore.exists_small_shore original minimal C
  have count := InducedFiveCycleShore.pure_face_count original minimal cut inside outside small
  obtain ⟨f, member⟩ := Finset.card_pos.mp (show 0 <
    (orbitFacesAllOnSide original.toRotationSystem cut.side).card by omega)
  have pure := (mem_orbitFacesAllOnSide_iff _ _ _).mp member
  obtain ⟨length, covers⟩ := pure_face_geometry original minimal cut.side small f pure
  have crosses (i : Fin 5) : EdgeCrossesVertexSide G cut.side
      (InducedFiveCycleCrossings.crossing original minimal C i) := by
    apply (cut.hcut_eq _).mp
    rw [boundary]
    exact InducedFiveCycleShore.crossing_mem original minimal C i
  have different (i : Fin 5) : f ≠ C i := by
    intro eq
    have on_face := InducedFiveCycleCrossings.crossing_left original minimal C i
    rw [← eq] at on_face
    have all := pure_edge_endpoints original cut.side f pure _ on_face
    obtain ⟨v, w, hv, hw, _, outside⟩ := crosses i
    exact outside (all w hw)
  refine ⟨f, (dual_degree original minimal f).trans length, fun i => ?_⟩
  let e := InducedFiveCycleCrossings.crossing original minimal C i
  obtain ⟨v, w, hv, _hw, chosen, _not_chosen⟩ := crosses i
  obtain ⟨d, based, on_face⟩ := covers v chosen
  have incident : original.toRotationSystem.vertOf d ∈ original.toRotationSystem.endpoints e := by
    change d.fst ∈ original.toRotationSystem.endpoints e
    rw [based]
    exact (mem_simpleGraphRotationSystem_endpoints_iff original e v).mpr hv
  let cubic := PhysicalForkCodeFaces.cubic3_of original.toRotationSystem
    minimal.spherical.cubic minimal.vertexRotationCyclic
  have left := ActualDualRotation.face_mem_vertex_triangle original.toRotationSystem
    cubic d incident
    (InducedFiveCycleCrossings.crossing_left original minimal C i)
  have right := ActualDualRotation.face_mem_vertex_triangle original.toRotationSystem
    cubic d incident
    (InducedFiveCycleCrossings.crossing_right original minimal C i)
  have corners := ActualDualRotation.corner_of_three_members (rotation original minimal)
    (MinimalExceptionalEmbedding.triangular original minimal)
    (ActualDualRotation.corner_at_vertex original.toRotationSystem minimal.facesTwoSided
      (pairwiseUniqueSharedInteriorEdges original minimal) minimal.spherical.cubic
      minimal.vertexRotationCyclic d)
    (a := f) (b := C i) (c := C (i + 1))
    (by rw [← on_face]; simp)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at left ⊢
      exact left.imp_right Or.symm)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at right ⊢
      exact right.imp_right Or.symm)
    (different i) ((C.map_adj_iff.mpr (by
      have step : ∀ j : Fin 5, (cycleGraph 5).Adj j (j + 1) := by decide +kernel
      exact step i)).ne) (different (i + 1)).symm
  rcases corners with corner | corner
  · exact corner.1
  · exact corner.2.1

end
end FourColor.InducedFiveCycleFilling
