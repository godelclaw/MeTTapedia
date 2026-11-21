import MettapediaFourColor.SourceQuotientCounts
import MettapediaFourColor.EulerianSimpleColouring

/-!
# Exact incidence when an interior has no exterior neighbours

For nested vertex regions, the interior degree sum is taken in the whole
original graph. Its neighbours remain in the larger region. The two
induced edge counts and the complementary boundary edge count therefore
satisfy one exact identity, including disconnected interiors.
-/
namespace FourColor.NestedRegionIncidence

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (region inside : V → Prop) (subset : ∀ v, inside v → region v)
  (closed : ∀ v, inside v → ∀ w, G.Adj v w → region w)
  (edge : ∃ u v, region u ∧ region v ∧ G.Adj u v)

omit [DecidableEq V] in
include subset closed edge in
theorem count : Nat.card (G.induce {v | inside v}).edgeSet +
    Nat.card (G.induce {v | region v}).edgeSet =
      Nat.card (G.induce {v | region v ∧ ¬ inside v}).edgeSet +
        ∑ v ∈ Finset.univ.filter inside, G.degree v := by
  classical
  let H := G.induce {v | region v}
  obtain ⟨u,v,hu,hv,adjacent⟩ := edge
  -- Incidence alone is independent of the chosen vertex permutations.
  let data : Data H := {
    vertexRotation := 1
    vertexRotation_fst := fun _ => rfl
    outer := ⟨(⟨u,hu⟩,⟨v,hv⟩),adjacent⟩ }
  let keep : Set {v | region v} := {v | inside v.val}
  let left : (H.induce keep) ≃g G.induce {v | inside v} := {
    toEquiv := {
      toFun := fun v => ⟨v.val.val,v.property⟩
      invFun := fun v => ⟨⟨v.val,subset v.val v.property⟩,v.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
    map_rel_iff' := by intros; rfl }
  let right : (H.induce {v | v ∉ keep}) ≃g
      G.induce {v | region v ∧ ¬ inside v} := {
    toEquiv := {
      toFun := fun v => ⟨v.val.val,v.val.property,v.property⟩
      invFun := fun v => ⟨⟨v.val,v.property.1⟩,v.property.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
    map_rel_iff' := by intros; rfl }
  have leftCount := left.card_edgeFinset_eq
  have rightCount := right.card_edgeFinset_eq
  rw [SimpleGraph.edgeFinset_card,SimpleGraph.edgeFinset_card] at leftCount rightCount
  simp only [← Nat.card_eq_fintype_card] at leftCount rightCount
  have degrees (v : {v | region v}) (member : inside v.val) : H.degree v = G.degree v.val := by
    let equivalence : H.neighborSet v ≃ G.neighborSet v.val := {
      toFun := fun w => ⟨w.val.val,w.property⟩
      invFun := fun w => ⟨⟨w.val,closed v.val member w.val w.property⟩,w.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
    have count := Fintype.card_congr equivalence
    simpa only [card_neighborSet_eq_degree] using count
  have sum : (∑ v ∈ Finset.univ.filter (fun v : {v | region v} => inside v.val),
      H.degree v) = ∑ v ∈ Finset.univ.filter inside, G.degree v := by
    apply Finset.sum_bij (fun v _ => v.val)
    · intro v member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp member).2⟩
    · intro v _ w _ same
      exact Subtype.ext same
    · intro v member
      have inside := (Finset.mem_filter.mp member).2
      exact ⟨⟨v,subset v inside⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩,rfl⟩
    · intro v member
      exact degrees v (Finset.mem_filter.mp member).2
  have incidence := SourceQuotientCounts.region_degrees H data keep
  rw [leftCount,rightCount] at incidence
  have retained := GraphShoreIncidenceCount.retained_degree_sum data.toRotationSystem
    (fun v => v ∈ keep)
  have atVertex (v : {v | region v}) : (data.toRotationSystem.dartsAt v).card = H.degree v :=
    EulerianSimpleColouring.degree H data v
  simp_rw [atVertex] at retained
  change Fintype.card (RetainedDart data.toRotationSystem keep) =
    ∑ v ∈ Finset.univ.filter (fun v : {v | region v} => inside v.val), H.degree v at retained
  rw [sum] at retained
  simp only [← Nat.card_eq_fintype_card] at retained
  rw [retained] at incidence
  exact incidence

end
end FourColor.NestedRegionIncidence
