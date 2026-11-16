import MettapediaFourColor.InducedComponentRotation

/-!
# An induced component as an actual set of original vertices

The retained component is selected by ordinary graph reachability.
Its graph is exactly the induced graph on those original vertices,
and its connectedness and closure are derived.
-/
namespace FourColor.InducedComponentRegion
open SimpleGraph Mettapedia.GraphTheory.FourColor

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (s : Finset V) (root : ↥s)

def region : Finset V := s.filter fun v =>
  ∃ member : v ∈ s, (G.induce (s : Set V)).Reachable ⟨v,member⟩ root

theorem member_iff (v : V) : v ∈ region G s root ↔
    ∃ member : v ∈ s, (G.induce (s : Set V)).Reachable ⟨v,member⟩ root := by
  simp only [region,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨h.choose,h⟩⟩

theorem subset : region G s root ⊆ s := Finset.filter_subset _ _

theorem root_member : root.val ∈ region G s root :=
  (member_iff G s root root.val).mpr ⟨root.property,.refl root⟩

theorem closed (v : V) (member : v ∈ region G s root) (w : V) (inside : w ∈ s)
    (edge : G.Adj v w) : w ∈ region G s root := by
  obtain ⟨first,path⟩ := (member_iff G s root v).mp member
  exact (member_iff G s root w).mpr
    ⟨inside,(show (G.induce (s : Set V)).Adj ⟨w,inside⟩ ⟨v,first⟩ from edge.symm).reachable.trans path⟩

def componentIso : (G.induce (region G s root : Set V)) ≃g
    ((G.induce (s : Set V)).connectedComponentMk root).toSimpleGraph where
  toFun v := ⟨⟨v.val,subset G s root v.property⟩,by
    obtain ⟨member,path⟩ := (member_iff G s root v.val).mp v.property
    exact ConnectedComponent.sound path⟩
  invFun v := by
    refine ⟨v.val.val,(member_iff G s root v.val.val).mpr ⟨v.val.property,?_⟩⟩
    exact ConnectedComponent.exact v.property
  left_inv v := Subtype.ext rfl
  right_inv v := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := Iff.rfl

theorem connected : (G.induce (region G s root : Set V)).Connected :=
  (componentIso G s root).connected_iff.mpr
    (((G.induce (s : Set V)).connectedComponentMk root).connected_toSimpleGraph)

theorem degree (v : ↥(region G s root)) :
    (G.induce (region G s root : Set V)).degree v =
      (G.induce (s : Set V)).degree ⟨v.val,subset G s root v.property⟩ := by
  let e := componentIso G s root
  let C := (G.induce (s : Set V)).connectedComponentMk root
  have all : (G.induce (s : Set V)).neighborSet (e v).val ⊆ C.supp := by
    intro w edge
    exact C.mem_supp_of_adj_mem_supp (e v).property edge
  have original := (G.induce (s : Set V)).degree_induce_of_neighborSet_subset
    (v := e v) all
  exact (e.degree_eq v).symm.trans original

theorem include_injective : Function.Injective
    (InducedComponentRotation.includeDart G s (region G s root) (subset G s root)) := by
  intro a b same
  exact Dart.ext _ _ (Prod.ext
    (Subtype.ext (congrArg (fun d => d.fst.val) same))
    (Subtype.ext (congrArg (fun d => d.snd.val) same)))

end
end FourColor.InducedComponentRegion
