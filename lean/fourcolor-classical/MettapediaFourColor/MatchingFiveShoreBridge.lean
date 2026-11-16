import MettapediaFourColor.ExactCutComponent

/-!
# Matching exact five-cuts have bridge-free shores

A deletion component behind a hypothetical shore bridge must contain
a cycle: a cubic tree needs two more outgoing edges than vertices,
while a matching cut supplies at most one per vertex plus the bridge.
Cyclic-five connectivity would then require four original cut ports on
each of two disjoint components, exceeding the actual five ports.
-/
namespace FourColor.MatchingFiveShoreBridge

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24ThreeEdgeCutMinimality
open GoertzelV24RotationVertexCutProfile ExactCutComponent

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}

theorem deletion_component_cycle (regular : G.IsRegularOfDegree 3)
    (cut : ExactSizedCyclicEdgeCut G n)
    (matching : ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : V,
      v ∈ e.val → v ∈ f.val → e = f)
    (removed : (retainedCutGraph G cut).Dart)
    (component : ((retainedCutGraph G cut).deleteEdges {removed.edge}).ConnectedComponent) :
    HasCycleOnSide G (retainedDeleteComponentSide cut removed component) := by
  let side := retainedDeleteComponentSide cut removed component
  let special := retainedDartAmbientEdge cut removed
  by_contra noCycle
  have count := GoertzelV24FourEdgeCutRetainedBridge.card_crossingSideDart_eq_card_add_two_of_cubic_of_noCycle
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (regular v)) side
    (retainedDeleteComponentSide_connected cut removed component) noCycle
  let encode : CrossingSideDart G side → Option {v : V // side v} := fun d =>
    if (⟨d.val.edge,d.val.edge_mem⟩ : G.edgeSet) = special then none else some ⟨d.val.fst,d.property.1⟩
  have injective : Function.Injective encode := by
    intro left right same
    let leftEdge : G.edgeSet := ⟨left.val.edge,left.val.edge_mem⟩
    let rightEdge : G.edgeSet := ⟨right.val.edge,right.val.edge_mem⟩
    by_cases a : leftEdge = special
    · by_cases b : rightEdge = special
      · apply crossingSideDart_edge_injective side
        exact a.trans b.symm
      · simp [encode,leftEdge,rightEdge,a,b] at same
    · by_cases b : rightEdge = special
      · simp [encode,leftEdge,rightEdge,a,b] at same
      · have vertices : left.val.fst = right.val.fst := by
          have equal : (⟨left.val.fst,left.property.1⟩ : {v // side v}) =
              ⟨right.val.fst,right.property.1⟩ := by
            simpa [encode,leftEdge,rightEdge,a,b] using same
          exact congrArg Subtype.val equal
        have leftCut : leftEdge ∈ cut.edgeCut :=
          (retainedDeleteComponentSide_crossingEdge cut removed component left).resolve_left a
        have rightCut : rightEdge ∈ cut.edgeCut :=
          (retainedDeleteComponentSide_crossingEdge cut removed component right).resolve_left b
        apply crossingSideDart_edge_injective side
        exact matching leftEdge leftCut rightEdge rightCut left.val.fst
          (Sym2.mem_mk_left _ _) (vertices.symm ▸ Sym2.mem_mk_left _ _)
  have bound := Fintype.card_le_of_injective encode injective
  have option : Fintype.card (Option {v : V // side v}) = Nat.card {v // side v}+1 := by
    rw [Fintype.card_option,Nat.card_eq_fintype_card]
  rw [option] at bound
  simp only [← Nat.card_eq_fintype_card] at count bound
  omega

theorem boundary_lower (cyclic : CyclicallyFiveEdgeConnected G) (side : V → Prop)
    (inside : HasCycleOnSide G side) (outside : HasCycleOnSide G (fun v => ¬ side v)) :
    5 ≤ (crossingEdgeFinset G side).card := by
  by_cases small : (crossingEdgeFinset G side).card ≤ 4
  · exact cyclic {
      edgeCut := crossingEdgeFinset G side
      side := side
      hcut_eq := mem_crossingEdgeFinset_iff side
      hcard_le_four := small
      hinside_cycle := inside
      houtside_cycle := outside }
  · omega

theorem bridge_free (regular : G.IsRegularOfDegree 3)
    (cyclic : CyclicallyFiveEdgeConnected G) (cut : ExactSizedCyclicEdgeCut G 5)
    (matching : ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : V,
      v ∈ e.val → v ∈ f.val → e = f) :
    ∀ removed : (retainedCutGraph G cut).Dart,
      ((retainedCutGraph G cut).deleteEdges {removed.edge}).Reachable removed.fst removed.snd := by
  intro removed
  by_contra noPath
  let deleted := (retainedCutGraph G cut).deleteEdges {removed.edge}
  let left := deleted.connectedComponentMk removed.fst
  let right := deleted.connectedComponentMk removed.snd
  have different : left ≠ right := fun same => noPath (ConnectedComponent.exact same)
  let leftSide := retainedDeleteComponentSide cut removed left
  let rightSide := retainedDeleteComponentSide cut removed right
  have leftRoot : leftSide removed.fst.val := ⟨removed.fst.property,
    ConnectedComponent.connectedComponentMk_mem⟩
  have rightRoot : rightSide removed.snd.val := ⟨removed.snd.property,
    ConnectedComponent.connectedComponentMk_mem⟩
  have rightNotLeft : ¬ leftSide removed.snd.val := by
    rintro ⟨_,member⟩
    exact different (ConnectedComponent.eq_of_common_vertex member
      ConnectedComponent.connectedComponentMk_mem)
  have leftNotRight : ¬ rightSide removed.fst.val := by
    rintro ⟨_,member⟩
    exact different (ConnectedComponent.eq_of_common_vertex
      ConnectedComponent.connectedComponentMk_mem member)
  have disjoint : ∀ v, rightSide v → ¬ leftSide v := by
    rintro v ⟨_,rightMember⟩ ⟨_,leftMember⟩
    exact different (ConnectedComponent.eq_of_common_vertex leftMember rightMember)
  have disjoint' : ∀ v, leftSide v → ¬ rightSide v := fun v hl hr => disjoint v hr hl
  have leftCycle := deletion_component_cycle regular cut matching removed left
  have rightCycle := deletion_component_cycle regular cut matching removed right
  let special := retainedDartAmbientEdge cut removed
  let leftBoundary := retainedDeleteComponentEdgeCut cut removed left
  let rightBoundary := retainedDeleteComponentEdgeCut cut removed right
  have specialLeft : special ∈ leftBoundary := by
    apply (mem_retainedDeleteComponentEdgeCut_iff cut removed left special).mpr
    exact ⟨removed.fst.val,removed.snd.val,by simp [special,retainedDartAmbientEdge],
      by simp [special,retainedDartAmbientEdge],leftRoot,rightNotLeft⟩
  have specialRight : special ∈ rightBoundary := by
    apply (mem_retainedDeleteComponentEdgeCut_iff cut removed right special).mpr
    exact ⟨removed.snd.val,removed.fst.val,by simp [special,retainedDartAmbientEdge],
      by simp [special,retainedDartAmbientEdge],rightRoot,leftNotRight⟩
  have leftEqual : leftBoundary = crossingEdgeFinset G leftSide := by
    ext e
    exact (mem_retainedDeleteComponentEdgeCut_iff cut removed left e).trans
      (mem_crossingEdgeFinset_iff leftSide e).symm
  have rightEqual : rightBoundary = crossingEdgeFinset G rightSide := by
    ext e
    exact (mem_retainedDeleteComponentEdgeCut_iff cut removed right e).trans
      (mem_crossingEdgeFinset_iff rightSide e).symm
  have leftLower : 5 ≤ leftBoundary.card := by
    rw [leftEqual]
    exact boundary_lower cyclic leftSide leftCycle (HasCycleOnSide.mono disjoint rightCycle)
  have rightLower : 5 ≤ rightBoundary.card := by
    rw [rightEqual]
    exact boundary_lower cyclic rightSide rightCycle (HasCycleOnSide.mono disjoint' leftCycle)
  let leftPorts := leftBoundary.erase special
  let rightPorts := rightBoundary.erase special
  have leftSubset : leftPorts ⊆ cut.edgeCut := by
    intro e member
    exact (retainedDeleteComponentSide_crossingEdge_mem cut removed left e
      ((mem_retainedDeleteComponentEdgeCut_iff cut removed left e).mp
        (Finset.mem_erase.mp member).2)).resolve_left (Finset.mem_erase.mp member).1
  have rightSubset : rightPorts ⊆ cut.edgeCut := by
    intro e member
    exact (retainedDeleteComponentSide_crossingEdge_mem cut removed right e
      ((mem_retainedDeleteComponentEdgeCut_iff cut removed right e).mp
        (Finset.mem_erase.mp member).2)).resolve_left (Finset.mem_erase.mp member).1
  have portsApart : Disjoint leftPorts rightPorts := by
    rw [Finset.disjoint_left]
    intro e hl hr
    exact not_crosses_distinct_retainedDeleteComponents cut removed different e
      (leftSubset hl)
      ((mem_retainedDeleteComponentEdgeCut_iff cut removed left e).mp (Finset.mem_erase.mp hl).2)
      ((mem_retainedDeleteComponentEdgeCut_iff cut removed right e).mp (Finset.mem_erase.mp hr).2)
  have sum := Finset.card_le_card (Finset.union_subset leftSubset rightSubset)
  rw [Finset.card_union_of_disjoint portsApart,cut.hcard_eq] at sum
  have l := Finset.card_erase_of_mem specialLeft
  have r := Finset.card_erase_of_mem specialRight
  change leftPorts.card = leftBoundary.card-1 at l
  change rightPorts.card = rightBoundary.card-1 at r
  omega

end
end FourColor.MatchingFiveShoreBridge
