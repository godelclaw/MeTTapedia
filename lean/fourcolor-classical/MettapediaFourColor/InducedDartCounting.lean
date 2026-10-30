import MettapediaFourColor.CliqueShoreGeometry

/-!
# Exact dart accounting across an induced clique separator

Every ambient dart lies in a shore. A dart lies in both precisely when
both endpoints lie on the shared clique. A triangle therefore contributes
six duplicated darts and three duplicated vertices.
-/

namespace FourColor.InducedDartCounting

open CliqueSeparatorColouring InducedSphericalRotation

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def darts (s : Finset V) : Finset G.Dart :=
  Finset.univ.filter fun d => d.fst ∈ s ∧ d.snd ∈ s

def dartEquiv (s : Finset V) : (G.induce (s : Set V)).Dart ≃ ↥(darts G s) where
  toFun d := ⟨dartEmbedding G s d,by simp [darts,dartEmbedding,d.fst.2,d.snd.2]⟩
  invFun d := by
    have h : d.val.fst ∈ s ∧ d.val.snd ∈ s := (Finset.mem_filter.mp d.2).2
    exact ⟨(⟨d.val.fst,h.1⟩,⟨d.val.snd,h.2⟩),d.val.adj⟩
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl

theorem card_darts (s : Finset V) :
    Fintype.card (G.induce (s : Set V)).Dart = (darts G s).card :=
  (Fintype.card_congr (dartEquiv G s)).trans (Fintype.card_coe _)

theorem inter (left right : Finset V) :
    darts G left ∩ darts G right = darts G (left ∩ right) := by
  ext d
  simp only [darts,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem union {left right : Finset V} (split : Split G Finset.univ left right) :
    darts G left ∪ darts G right = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro d
  have covered (v : V) : v ∈ left ∨ v ∈ right := by
    rw [← Finset.mem_union,split.cover]
    exact Finset.mem_univ v
  simp only [Finset.mem_union,darts,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases ul : d.fst ∈ left
  · by_cases vl : d.snd ∈ left
    · exact Or.inl ⟨ul,vl⟩
    · have vr := (covered d.snd).resolve_left vl
      have ur : d.fst ∈ right := by
        by_contra outside
        exact split.edges ul outside vr vl d.adj
      exact Or.inr ⟨ur,vr⟩
  · have ur := (covered d.fst).resolve_left ul
    have vr : d.snd ∈ right := by
      by_contra outside
      exact split.edges ((covered d.snd).resolve_right outside) outside ur ul d.adj.symm
    exact Or.inr ⟨ur,vr⟩

theorem split_count {left right : Finset V} (split : Split G Finset.univ left right) :
    Fintype.card (G.induce (left : Set V)).Dart +
      Fintype.card (G.induce (right : Set V)).Dart =
        Fintype.card G.Dart + Fintype.card (G.induce ((left ∩ right : Finset V) : Set V)).Dart := by
  rw [card_darts,card_darts,card_darts]
  have count := Finset.card_union_add_card_inter (darts G left) (darts G right)
  rw [union G split,inter G left right,Finset.card_univ] at count
  exact count.symm

theorem clique_darts {s : Finset V} (clique : G.IsClique (s : Set V)) :
    Fintype.card (G.induce (s : Set V)).Dart = s.card * (s.card - 1) := by
  let e : (G.induce (s : Set V)).Dart ≃ (SimpleGraph.completeGraph ↥s).Dart := {
    toFun := fun d => ⟨d.toProd,d.fst_ne_snd⟩
    invFun := fun d => ⟨d.toProd,clique d.fst.2 d.snd.2
      (fun eq => d.fst_ne_snd (Subtype.ext eq))⟩
    left_inv := fun _ => SimpleGraph.Dart.ext _ _ rfl
    right_inv := fun _ => SimpleGraph.Dart.ext _ _ rfl }
  rw [Fintype.card_congr e]
  have count := (SimpleGraph.completeGraph ↥s).dart_card_eq_sum_degrees
  simpa only [SimpleGraph.complete_graph_degree,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,smul_eq_mul] using count

theorem triangle_count {left right : Finset V} (split : Split G Finset.univ left right)
    (triangle : (left ∩ right).card = 3) :
    Fintype.card (G.induce (left : Set V)).Dart +
      Fintype.card (G.induce (right : Set V)).Dart = Fintype.card G.Dart + 6 := by
  rw [split_count G split,clique_darts G split.clique,triangle]

theorem vertex_count {left right : Finset V} (split : Split G Finset.univ left right)
    (triangle : (left ∩ right).card = 3) :
    Fintype.card ↥left + Fintype.card ↥right = Fintype.card V + 3 := by
  simp only [Fintype.card_coe]
  have count := Finset.card_union_add_card_inter left right
  rw [split.cover,Finset.card_univ,triangle] at count
  exact count.symm

end
end FourColor.InducedDartCounting
