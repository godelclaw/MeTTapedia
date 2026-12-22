import Mettapedia.GraphTheory.FourColor.PatchInteriorDensity

/-!
# Five-port patches have a cyclic strict interior above five vertices

Euler and minimum inner facial length give at least as many strict
interior edges as interior vertices. At five ports equality is possible,
so nonemptiness and the strict finite-forest bound are essential.
No connectedness of the strict interior or forest census is assumed.
-/
namespace FourColor.FivePortInteriorDensity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open PlanePatchCurvature GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceWalk

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)

theorem acyclic_edges_lt_vertices (acyclic : G.IsAcyclic) (inhabited : Nonempty V) :
    Nat.card G.edgeSet < Nat.card V := by
  letI := inhabited
  obtain ⟨tree,contains,_,isTree⟩ :=
    (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
      (show G ≤ ⊤ from le_top) acyclic
  letI : DecidableRel tree.Adj := Classical.decRel _
  letI : Fintype tree.edgeSet := tree.fintypeEdgeSet
  let map : G.edgeSet → tree.edgeSet := fun e => ⟨e.val,SimpleGraph.edgeSet_mono contains e.property⟩
  have injective : Function.Injective map := by
    intro e f equal
    exact Subtype.ext (congrArg (fun e : tree.edgeSet => e.val) equal)
  have bound := Fintype.card_le_of_injective map injective
  have count := isTree.card_edgeFinset
  rw [SimpleGraph.edgeFinset_card] at count
  simp only [← Nat.card_eq_fintype_card] at bound count
  have positive : 0 < Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr inhabited
  omega

theorem interior_nonempty (patch : Patch data.toRotationSystem)
    (faceLower : ∀ f ∈ innerFaces data.toRotationSystem,
      5 ≤ (orbitFaceDarts data.toRotationSystem f).card)
    (ports : (degreeTwo data.toRotationSystem).card ≤ 5) (large : 6 ≤ Nat.card V) :
    Nonempty {v : V // v ∉ boundaryVertices data.toRotationSystem} := by
  have lower := PatchInteriorDensity.interior_vertices_lower data patch faceLower
  have split := PatchInteriorDensity.vertex_partition data
  apply Fintype.card_pos_iff.mp
  simp only [← Nat.card_eq_fintype_card] at lower split ⊢
  omega

theorem interior_edges_ge_vertices (patch : Patch data.toRotationSystem)
    (faceLower : ∀ f ∈ innerFaces data.toRotationSystem,
      5 ≤ (orbitFaceDarts data.toRotationSystem f).card)
    (ports : (degreeTwo data.toRotationSystem).card ≤ 5)
    (p : G.Walk data.outer.fst data.outer.fst) (cycle : p.IsCycle)
    (darts : p.darts = faceOrbitDarts data data.outer) :
    Nat.card {v : V // v ∉ boundaryVertices data.toRotationSystem} ≤
      Nat.card (G.induce {v | v ∉ boundaryVertices data.toRotationSystem}).edgeSet := by
  have lower := PatchInteriorDensity.interior_vertices_lower data patch faceLower
  have outerEdges := PatchInteriorDensity.boundary_edges_lower data p cycle darts
  have length := congrArg List.length darts
  rw [SimpleGraph.Walk.length_darts,length_faceOrbitDarts] at length
  have perimeter : p.length = (boundaryVertices data.toRotationSystem).card := by
    have facial : p.length = (outerDarts data.toRotationSystem).card := by
      change p.length = (orbitFaceDarts data.toRotationSystem
        (dartOrbitFace data.toRotationSystem data.toRotationSystem.outer)).card
      rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
      exact length
    exact facial.trans (patch.outer_length.trans patch.boundary_partition.symm)
  have conservation := GraphShoreIncidenceCount.degree_conservation data
    (boundaryVertices data.toRotationSystem : Set V)
  have inside := PatchInteriorDensity.interior_retained_card data patch
  have boundary := PatchInteriorDensity.boundary_retained_balance data patch
  simp only [← Nat.card_eq_fintype_card] at conservation inside boundary lower outerEdges
  have samePorts : Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
      data.toRotationSystem (· ∈ (boundaryVertices data.toRotationSystem : Set V))) =
      Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
        data.toRotationSystem (fun v => v ∈ boundaryVertices data.toRotationSystem)) :=
    Nat.card_congr (Equiv.refl _)
  have sameEdges : Nat.card (G.induce {v | v ∉ (boundaryVertices data.toRotationSystem : Set V)}).edgeSet =
      Nat.card (G.induce {v | v ∉ boundaryVertices data.toRotationSystem}).edgeSet :=
    Nat.card_congr (Equiv.refl _)
  have sameInterior : Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
      data.toRotationSystem (fun v => v ∉ (boundaryVertices data.toRotationSystem : Set V))) =
      Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
        data.toRotationSystem (fun v => v ∉ boundaryVertices data.toRotationSystem)) :=
    Nat.card_congr (Equiv.refl _)
  omega

theorem has_cycle_interior (patch : Patch data.toRotationSystem)
    (faceLower : ∀ f ∈ innerFaces data.toRotationSystem,
      5 ≤ (orbitFaceDarts data.toRotationSystem f).card)
    (ports : (degreeTwo data.toRotationSystem).card ≤ 5) (large : 6 ≤ Nat.card V)
    (p : G.Walk data.outer.fst data.outer.fst) (cycle : p.IsCycle)
    (darts : p.darts = faceOrbitDarts data data.outer) :
    HasCycleOnSide G (fun v => v ∉ boundaryVertices data.toRotationSystem) := by
  have dense := interior_edges_ge_vertices data patch faceLower ports p cycle darts
  have inhabited := interior_nonempty data patch faceLower ports large
  have existsCycle : ∃ root : {v : V // v ∉ boundaryVertices data.toRotationSystem},
      ∃ q : (G.induce {v | v ∉ boundaryVertices data.toRotationSystem}).Walk root root,
        q.IsCycle := by
    by_contra absent
    have acyclic : (G.induce {v | v ∉ boundaryVertices data.toRotationSystem}).IsAcyclic := by
      intro root q isCycle
      exact absent ⟨root,q,isCycle⟩
    have strict := acyclic_edges_lt_vertices acyclic inhabited
    have same : Nat.card ({v | v ∉ boundaryVertices data.toRotationSystem} : Set V) =
        Nat.card {v : V // v ∉ boundaryVertices data.toRotationSystem} :=
      Nat.card_congr (Equiv.refl _)
    omega
  obtain ⟨root,q,isCycle⟩ := existsCycle
  let inclusion := (SimpleGraph.Embedding.induce
    (G := G) {v | v ∉ boundaryVertices data.toRotationSystem}).toHom
  refine ⟨root.val,root.property,q.map inclusion,
    isCycle.map (fun _ _ same => Subtype.ext same),?_⟩
  intro v member
  have mapped : v ∈ q.support.map inclusion := q.support_map inclusion ▸ member
  obtain ⟨w,_,equal⟩ := List.mem_map.mp mapped
  rw [← equal]
  exact w.property

end
end FourColor.FivePortInteriorDensity
