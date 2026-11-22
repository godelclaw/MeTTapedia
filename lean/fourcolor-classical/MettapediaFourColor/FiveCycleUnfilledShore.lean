import MettapediaFourColor.InducedFiveCycleShores

/-!
# An unfilled pentagon leaves two actual vertices outside either shore

At minimum degree five, a single omitted vertex would have precisely the
five cycle vertices as all its neighbours. It would be the forbidden
pentagonal filling. Thus coning one shore can add a fresh vertex while
remaining strictly smaller than the whole original source.
-/
namespace FourColor.FiveCycleUnfilledShore

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (separates : ∀ d : G.Dart, d.edge ∈ (InducedFiveCycleShores.walk C).edges ↔
    (side (dartOrbitFace rotation.toRotationSystem d) ∧
      ¬ side (dartOrbitFace rotation.toRotationSystem d.symm)) ∨
    (side (dartOrbitFace rotation.toRotationSystem d.symm) ∧
      ¬ side (dartOrbitFace rotation.toRotationSystem d)))

local notation "left" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side
local notation "right" => CycleFaceShores.right rotation (InducedFiveCycleShores.walk C) side

include sphere separates in
theorem two_missing (low : ∀ v, 5 ≤ G.degree v)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i))
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f}) :
    2 ≤ (Finset.univ \ left).card := by
  let missing : Finset V := Finset.univ \ left
  have budget := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ left)
  rw [Finset.card_univ] at budget
  have proper := (InducedFiveCycleShores.proper rotation sphere C side separates selected other).1
  by_contra small
  have one : missing.card = 1 := by dsimp [missing]; omega
  obtain ⟨v,single⟩ := Finset.card_eq_one.mp one
  have absent : v ∉ left := by
    have member : v ∈ missing := single.symm ▸ Finset.mem_singleton_self v
    exact (Finset.mem_sdiff.mp member).2
  have atRight : v ∈ right := by
    have cover : v ∈ left ∪ right := by
      rw [CycleFaceShores.cover rotation sphere _ side]
      exact Finset.mem_univ v
    exact (Finset.mem_union.mp cover).resolve_left absent
  have subset : G.neighborFinset v ⊆ InducedFiveCycleShores.vertices C := by
    intro w member
    have edge := (G.mem_neighborFinset v w).mp member
    by_cases onLeft : w ∈ left
    · have onRight : w ∈ right := by
        by_contra away
        exact CycleFaceShores.no_cross rotation sphere _ side separates
          onLeft away atRight absent edge.symm
      have both := Finset.mem_inter.mpr ⟨onLeft,onRight⟩
      rw [CycleFaceShores.intersection rotation sphere _ side separates,
        InducedFiveCycleShores.rim] at both
      exact both
    · have rejected : w ∈ missing := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,onLeft⟩
      rw [single,Finset.mem_singleton] at rejected
      exact (edge.ne rejected.symm).elim
  have five : (InducedFiveCycleShores.vertices C).card = 5 := by
    rw [InducedFiveCycleShores.vertices,Finset.card_image_of_injective _ C.injective,
      Finset.card_univ]
    rfl
  have equality : G.neighborFinset v = InducedFiveCycleShores.vertices C := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [five,SimpleGraph.card_neighborFinset_eq_degree]
    exact low v
  apply unfilled
  refine ⟨v,?_,?_⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree,equality,five]
  · intro i
    apply (G.mem_neighborFinset v (C i)).mp
    rw [equality]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

include sphere separates in
theorem strict_cone_vertices (low : ∀ v, 5 ≤ G.degree v)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i))
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f}) :
    (left).card + 1 < Fintype.card V := by
  have missing := two_missing rotation sphere C side separates low unfilled selected other
  have count := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ left)
  rw [Finset.card_univ] at count
  omega

end
end FourColor.FiveCycleUnfilledShore
