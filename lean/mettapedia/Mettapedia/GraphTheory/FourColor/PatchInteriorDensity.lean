import Mettapedia.GraphTheory.FourColor.NativeShoreGraphPatch
import Mettapedia.GraphTheory.FourColor.GraphShoreIncidenceCount

/-! # Actual interior density of a plane patch with few ports

The Euler and degree equations below refer to the original graph-backed
patch. Inner facial length at least five constrains its actual number of
interior vertices. No forest-component census is supplied as a premise.
-/

namespace Mettapedia.GraphTheory.FourColor.PatchInteriorDensity

open _root_.SimpleGraph SimpleGraphDartRotation PlanePatchCurvature
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness GoertzelV24OrbitFaceWalk
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (data : Data G)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

theorem vertex_partition : Fintype.card V =
    (boundaryVertices data.toRotationSystem).card +
      Fintype.card {v : V // v ∉ boundaryVertices data.toRotationSystem} := by
  have count := Fintype.card_subtype_compl (fun v => v ∈ boundaryVertices data.toRotationSystem)
  have inside : Fintype.card {v : V // v ∈ boundaryVertices data.toRotationSystem} =
      (boundaryVertices data.toRotationSystem).card := Fintype.card_coe _
  have bound := Finset.card_le_univ (boundaryVertices data.toRotationSystem)
  rw [inside] at count
  omega

/-- Source Euler and the actual inner-face lower bound force interior
vertices even when the port boundary is short. -/
theorem interior_vertices_lower (patch : Patch data.toRotationSystem)
    (faceLower : ∀ f ∈ innerFaces data.toRotationSystem,
      5 ≤ (orbitFaceDarts data.toRotationSystem f).card) :
    (boundaryVertices data.toRotationSystem).card + 10 ≤
      Fintype.card {v : V // v ∉ boundaryVertices data.toRotationSystem} +
        3 * (degreeTwo data.toRotationSystem).card := by
  letI : DecidableEq (OrbitFace data.toRotationSystem) := orbitFaceDecidableEq _
  have lower : 5 * (innerFaces data.toRotationSystem).card ≤
      ∑ f ∈ innerFaces data.toRotationSystem, (orbitFaceDarts data.toRotationSystem f).card := by
    calc
      _ = ∑ _f ∈ innerFaces data.toRotationSystem, 5 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum faceLower
  have split := Finset.sum_erase_add (Finset.univ : Finset (OrbitFace data.toRotationSystem))
    (fun f => (orbitFaceDarts data.toRotationSystem f).card)
    (Finset.mem_univ (outerFace data.toRotationSystem))
  have allFaces := sum_card_orbitFaceDarts_eq_card_darts data.toRotationSystem
  have faceCount := Finset.card_erase_add_one
    (s := (Finset.univ : Finset (OrbitFace data.toRotationSystem)))
    (Finset.mem_univ (outerFace data.toRotationSystem))
  change (innerFaces data.toRotationSystem).card + 1 =
    Fintype.card (OrbitFace data.toRotationSystem) at faceCount
  change (∑ f ∈ innerFaces data.toRotationSystem,
      (orbitFaceDarts data.toRotationSystem f).card) + (outerDarts data.toRotationSystem).card = _ at split
  rw [allFaces] at split
  have perimeter := patch.outer_length.trans patch.boundary_partition.symm
  have vertices := vertex_partition data
  have degree := patch.degree_sum
  have darts := data.toRotationSystem.card_darts_eq_twice_card_edges
  have euler := patch.euler
  omega

/-- The literal outer cycle supplies at least one distinct boundary edge
per outer dart. Both endpoints are proved to lie on the actual boundary. -/
theorem boundary_edges_lower
    (p : G.Walk data.outer.fst data.outer.fst) (cycle : p.IsCycle)
    (darts : p.darts = faceOrbitDarts data data.outer) :
    p.length ≤ Fintype.card (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet := by
  have endpoints (d : G.Dart) (member : d ∈ p.darts) :
      d.fst ∈ boundaryVertices data.toRotationSystem ∧
        d.snd ∈ boundaryVertices data.toRotationSystem := by
    have onOuter : d ∈ outerDarts data.toRotationSystem := by
      apply (mem_orbitFaceDarts_iff data.toRotationSystem _ d).mpr
      apply (mem_faceOrbitDarts_iff data data.outer d).mp
      rw [← darts]
      exact member
    refine ⟨Finset.mem_image.mpr ⟨d, onOuter, rfl⟩, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨data.toRotationSystem.phi d,
      (outer_phi_iff (RS := data.toRotationSystem) d).mpr onOuter,
        data.toRotationSystem.vert_phi_eq_vert_alpha d⟩
  let map : {d : G.Dart // d ∈ p.darts} →
      (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet := fun d =>
    ⟨s(⟨d.val.fst, (endpoints d.val d.property).1⟩,
       ⟨d.val.snd, (endpoints d.val d.property).2⟩), d.val.adj⟩
  have edgeNodup := cycle.isTrail.edges_nodup
  change (p.darts.map SimpleGraph.Dart.edge).Nodup at edgeNodup
  have injective : Function.Injective map := by
    intro a b equal
    apply Subtype.ext
    apply List.inj_on_of_nodup_map edgeNodup a.property b.property
    exact congrArg
      (fun e : (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet =>
        Sym2.map Subtype.val e.val) equal
  have dartNodup : p.darts.Nodup := List.Nodup.of_map _ edgeNodup
  let e : {d : G.Dart // d ∈ p.darts} ≃ {d : G.Dart // d ∈ p.darts.toFinset} :=
    { toFun := fun d => ⟨d.val, List.mem_toFinset.mpr d.property⟩
      invFun := fun d => ⟨d.val, List.mem_toFinset.mp d.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have count : Fintype.card {d : G.Dart // d ∈ p.darts} = p.length := by
    calc
      _ = Fintype.card {d : G.Dart // d ∈ p.darts.toFinset} := Fintype.card_congr e
      _ = p.darts.toFinset.card := Fintype.card_coe _
      _ = p.darts.length := List.toFinset_card_of_nodup dartNodup
      _ = p.length := p.length_darts
  rw [← count]
  exact Fintype.card_le_of_injective map injective

theorem interior_retained_card (patch : Patch data.toRotationSystem) :
    Fintype.card (GoertzelV24RotationCutDartDecomposition.RetainedDart data.toRotationSystem
      (fun v => v ∉ boundaryVertices data.toRotationSystem)) =
        3 * Fintype.card {v : V // v ∉ boundaryVertices data.toRotationSystem} := by
  rw [GraphShoreIncidenceCount.retained_degree_sum]
  calc
    _ = ∑ _v ∈ Finset.univ.filter (fun v => v ∉ boundaryVertices data.toRotationSystem), 3 := by
      apply Finset.sum_congr (by ext v; simp)
      intro v member
      exact patch.interior_degree v (Finset.mem_filter.mp member).2
    _ = 3 * (Finset.univ.filter (fun v => v ∉ boundaryVertices data.toRotationSystem)).card := by
      simp [Nat.mul_comm]
    _ = _ := congrArg (fun n => 3 * n) (Fintype.card_subtype _).symm

theorem boundary_retained_balance (patch : Patch data.toRotationSystem) :
    Fintype.card (GoertzelV24RotationCutDartDecomposition.RetainedDart data.toRotationSystem
      (fun v => v ∈ boundaryVertices data.toRotationSystem)) +
        (degreeTwo data.toRotationSystem).card = 3 * (boundaryVertices data.toRotationSystem).card := by
  have total := GraphShoreIncidenceCount.retained_complement_card
    data.toRotationSystem (fun v => v ∈ boundaryVertices data.toRotationSystem)
  have inside := interior_retained_card data patch
  have vertices := vertex_partition data
  have degrees := patch.degree_sum
  omega

/-- With at most four degree-two ports, actual Euler and degree
conservation force more interior edges than interior vertices. The
argument uses the supplied literal outer cycle, not a guessed edge set. -/
theorem interior_edges_gt_vertices
    (patch : Patch data.toRotationSystem)
    (faceLower : ∀ f ∈ innerFaces data.toRotationSystem,
      5 ≤ (orbitFaceDarts data.toRotationSystem f).card)
    (small : (degreeTwo data.toRotationSystem).card ≤ 4)
    (p : G.Walk data.outer.fst data.outer.fst) (cycle : p.IsCycle)
    (darts : p.darts = faceOrbitDarts data data.outer) :
    Fintype.card {v : V // v ∉ boundaryVertices data.toRotationSystem} <
      Fintype.card (G.induce {v | v ∉ boundaryVertices data.toRotationSystem}).edgeSet := by
  have lower := interior_vertices_lower data patch faceLower
  have outerEdges := boundary_edges_lower data p cycle darts
  have length := congrArg List.length darts
  rw [SimpleGraph.Walk.length_darts, length_faceOrbitDarts] at length
  have perimeter : p.length = (boundaryVertices data.toRotationSystem).card := by
    have facial : p.length = (outerDarts data.toRotationSystem).card := by
      change p.length = (orbitFaceDarts data.toRotationSystem
        (dartOrbitFace data.toRotationSystem data.toRotationSystem.outer)).card
      rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
      exact length
    exact facial.trans (patch.outer_length.trans patch.boundary_partition.symm)
  have conservation := GraphShoreIncidenceCount.degree_conservation data
    (boundaryVertices data.toRotationSystem : Set V)
  have inside := interior_retained_card data patch
  have boundary := boundary_retained_balance data patch
  by_contra tooFew
  simp only [← Nat.card_eq_fintype_card] at conservation inside boundary lower outerEdges tooFew ⊢
  have samePorts : Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
      data.toRotationSystem (fun v => v ∈ (boundaryVertices data.toRotationSystem : Set V))) =
      Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
        data.toRotationSystem (fun v => v ∈ boundaryVertices data.toRotationSystem)) :=
    Nat.card_congr (Equiv.refl _)
  have sameEdges : Nat.card (G.induce {v | v ∉ (boundaryVertices data.toRotationSystem : Set V)}).edgeSet =
      Nat.card (G.induce {v | v ∉ boundaryVertices data.toRotationSystem}).edgeSet :=
    Nat.card_congr (Equiv.refl _)
  have sameInteriorDarts : Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
      data.toRotationSystem (fun v => v ∉ (boundaryVertices data.toRotationSystem : Set V))) =
      Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
        data.toRotationSystem (fun v => v ∉ boundaryVertices data.toRotationSystem)) :=
    Nat.card_congr (Equiv.refl _)
  omega

/-- An actual cycle survives in the graph induced after deleting all
boundary vertices. Empty and disconnected interior candidates are covered. -/
theorem exists_interior_cycle
    (patch : Patch data.toRotationSystem)
    (faceLower : ∀ f ∈ innerFaces data.toRotationSystem,
      5 ≤ (orbitFaceDarts data.toRotationSystem f).card)
    (small : (degreeTwo data.toRotationSystem).card ≤ 4)
    (p : G.Walk data.outer.fst data.outer.fst) (cycle : p.IsCycle)
    (darts : p.darts = faceOrbitDarts data data.outer) :
    ∃ root : {v : V // v ∉ boundaryVertices data.toRotationSystem},
      ∃ q : (G.induce {v | v ∉ boundaryVertices data.toRotationSystem}).Walk root root,
        q.IsCycle := by
  have dense := interior_edges_gt_vertices data patch faceLower small p cycle darts
  by_contra absent
  have acyclic : (G.induce {v | v ∉ boundaryVertices data.toRotationSystem}).IsAcyclic := by
    intro root q isCycle
    exact absent ⟨root, q, isCycle⟩
  have bound := GraphShoreIncidenceCount.acyclic_edges_le_vertices acyclic
  simp only [← Nat.card_eq_fintype_card] at dense bound
  have sameVertices : Nat.card ({v | v ∉ boundaryVertices data.toRotationSystem} : Set V) =
      Nat.card {v : V // v ∉ boundaryVertices data.toRotationSystem} :=
    Nat.card_congr (Equiv.refl _)
  omega

/-- The interior cycle is retained in the original graph, with every
vertex still outside the literal boundary. -/
theorem has_cycle_interior
    (patch : Patch data.toRotationSystem)
    (faceLower : ∀ f ∈ innerFaces data.toRotationSystem,
      5 ≤ (orbitFaceDarts data.toRotationSystem f).card)
    (small : (degreeTwo data.toRotationSystem).card ≤ 4)
    (p : G.Walk data.outer.fst data.outer.fst) (cycle : p.IsCycle)
    (darts : p.darts = faceOrbitDarts data data.outer) :
    HasCycleOnSide G (fun v => v ∉ boundaryVertices data.toRotationSystem) := by
  obtain ⟨root, q, isCycle⟩ := exists_interior_cycle data patch faceLower small p cycle darts
  let inclusion := (SimpleGraph.Embedding.induce
    (G := G) {v | v ∉ boundaryVertices data.toRotationSystem}).toHom
  refine ⟨root.val, root.property, q.map inclusion,
    isCycle.map (fun _ _ equal => Subtype.ext equal), ?_⟩
  intro v member
  have mapped : v ∈ q.support.map inclusion := q.support_map inclusion ▸ member
  obtain ⟨w, _onCycle, equal⟩ := List.mem_map.mp mapped
  rw [← equal]
  exact w.property

/-- Removing the actual outer cycle exposes at most its length minus
the existing degree-two ports. All incidences are counted jointly. -/
theorem interior_port_bound
    (patch : Patch data.toRotationSystem)
    (p : G.Walk data.outer.fst data.outer.fst) (cycle : p.IsCycle)
    (darts : p.darts = faceOrbitDarts data data.outer) :
    Fintype.card (GoertzelV24RotationCutDartDecomposition.BoundaryDart data.toRotationSystem
      (fun v => v ∉ boundaryVertices data.toRotationSystem)) +
        (degreeTwo data.toRotationSystem).card ≤ (boundaryVertices data.toRotationSystem).card := by
  have balance := boundary_retained_balance data patch
  have partition := Fintype.card_congr
    (GoertzelV24RotationCutDartDecomposition.retainedDartEquivInternalSumBoundary
      data.toRotationSystem (fun v => v ∈ (boundaryVertices data.toRotationSystem : Set V)))
  rw [Fintype.card_sum, GraphShoreIncidenceCount.internal_card data] at partition
  have opposite := Fintype.card_congr
    (GraphShoreIncidenceCount.oppositeBoundary data (boundaryVertices data.toRotationSystem : Set V))
  have outerEdges := boundary_edges_lower data p cycle darts
  have length := congrArg List.length darts
  rw [SimpleGraph.Walk.length_darts, length_faceOrbitDarts] at length
  have perimeter : p.length = (boundaryVertices data.toRotationSystem).card := by
    have facial : p.length = (outerDarts data.toRotationSystem).card := by
      change p.length = (orbitFaceDarts data.toRotationSystem
        (dartOrbitFace data.toRotationSystem data.toRotationSystem.outer)).card
      rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
      exact length
    exact facial.trans (patch.outer_length.trans patch.boundary_partition.symm)
  simp only [← Nat.card_eq_fintype_card] at partition opposite balance outerEdges ⊢
  have retainedEq : Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
      data.toRotationSystem (fun v => v ∈ (boundaryVertices data.toRotationSystem : Set V))) =
      Nat.card (GoertzelV24RotationCutDartDecomposition.RetainedDart
        data.toRotationSystem (fun v => v ∈ boundaryVertices data.toRotationSystem)) :=
    Nat.card_congr (Equiv.refl _)
  have boundaryEq : Nat.card (GoertzelV24RotationCutDartDecomposition.BoundaryDart
      data.toRotationSystem (fun v => v ∉ (boundaryVertices data.toRotationSystem : Set V))) =
      Nat.card (GoertzelV24RotationCutDartDecomposition.BoundaryDart
        data.toRotationSystem (fun v => v ∉ boundaryVertices data.toRotationSystem)) :=
    Nat.card_congr (Equiv.refl _)
  omega

end
end Mettapedia.GraphTheory.FourColor.PatchInteriorDensity
