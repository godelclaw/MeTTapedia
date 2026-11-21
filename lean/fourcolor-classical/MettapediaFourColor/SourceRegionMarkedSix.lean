import MettapediaFourColor.SourceQuotientCounts
import MettapediaFourColor.SourceRegionComponentSlack

/-!
# Removing a marked six-valent original vertex from a region

The actual induced graph supplies exact vertex and edge counts. An edge
from the marker to the region exterior preserves connectedness of the
new exterior. If every neighbour of the marker is originally six-valent,
its induced neighbours are disjoint from the region's pentagons.
-/
namespace FourColor.SourceRegionMarkedSix

open SimpleGraph Mettapedia.GraphTheory.FourColor

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (side : V → Prop) (root : V) (within : side root)

abbrev regionGraph := G.induce (side : Set V)
abbrev marker : {v | side v} := ⟨root,within⟩

local notation "H" => regionGraph G side
local notation "c" => marker side root within
local notation "rest" => fun v => side v ∧ v ≠ root

def punctureIso : ((H).induce {v | v ≠ c}) ≃g G.induce {v | rest v} where
  toFun v := ⟨v.val.val,v.val.property,fun same => v.property (Subtype.ext same)⟩
  invFun v := ⟨⟨v.val,v.property.1⟩,fun same => v.property.2 (congrArg Subtype.val same)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include within in
theorem vertex_count [Finite V] : Nat.card {v // rest v} + 1 = Nat.card {v // side v} := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let S := Finset.univ.filter side
  have atRoot : root ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,within⟩
  have partition := Finset.card_erase_add_one atRoot
  have equal : S.erase root = Finset.univ.filter rest := by
    ext v
    simp only [S,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [equal] at partition
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,S] using partition

omit [DecidableEq V] in
theorem edge_count : Nat.card (G.induce {v | rest v}).edgeSet + (H).degree c =
    Nat.card (H).edgeSet := by
  classical
  have original := SourceQuotientCounts.puncture_edges H c
  have count := Nat.card_congr (punctureIso G side root within).mapEdgeSet
  have remainder : Nat.card ((H).induce {v | v ≠ c}).edgeSet + (H).degree c =
      Nat.card (H).edgeSet := by
    convert original using 1
    congr 1
  exact ((congrArg (fun n => n + (H).degree c) count).symm).trans remainder

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem exterior_connected
    (outside : (G.induce {v | ¬ side v}).Connected)
    (w : V) (edge : G.Adj root w) (away : ¬ side w) :
    (G.induce {v | ¬ rest v}).Connected := by
  have singleton : (G.induce ({root} : Set V)).Preconnected := by
    intro u v
    have same : u = v := Subtype.ext
      ((Set.mem_singleton_iff.mp u.property).trans (Set.mem_singleton_iff.mp v.property).symm)
    subst v
    exact .rfl
  have joined := SimpleGraph.connected_induce_union outside.preconnected singleton away
    (Set.mem_singleton root) edge.symm
  exact (RootedCutSaturation.induce_connected_congr (G := G)
    (first := fun v => ¬ rest v) (second := fun v => ¬ side v ∨ v = root)
    (fun _ => by tauto)).mpr joined

omit [DecidableEq V] in
theorem degree_pentagon_budget (six : G.degree root = 6)
    (neighbors : ∀ v, G.Adj root v → G.degree v = 6) :
    (H).degree c + (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card + 1 ≤
      Nat.card {v // side v} := by
  classical
  let pentagons : Finset {v | side v} := Finset.univ.filter (fun v => G.degree v.val = 5)
  let near := (H).neighborFinset c
  have disjoint : Disjoint near pentagons := by
    apply Finset.disjoint_left.mpr
    intro v adjacent member
    have edge : G.Adj root v.val := ((H).mem_neighborFinset c v).mp adjacent
    have five := (Finset.mem_filter.mp member).2
    have also := neighbors v.val edge
    omega
  have rootOff : c ∉ near ∪ pentagons := by
    intro member
    rcases Finset.mem_union.mp member with adjacent | pentagon
    · exact (((H).mem_neighborFinset c c).mp adjacent).ne rfl
    · have five := (Finset.mem_filter.mp pentagon).2
      change G.degree root = 5 at five
      omega
  have bound := Finset.card_le_univ (insert c (near ∪ pentagons))
  rw [Finset.card_insert_of_notMem rootOff,Finset.card_union_of_disjoint disjoint] at bound
  have same : pentagons.card =
      (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card := by
    let e : {v : {v | side v} // G.degree v.val = 5} ≃
        {v // side v ∧ G.degree v = 5} := {
      toFun := fun v => ⟨v.val.val,v.val.property,v.property⟩
      invFun := fun v => ⟨⟨v.val,v.property.1⟩,v.property.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,pentagons] using Nat.card_congr e
  change ((H).neighborFinset c).card + pentagons.card + 1 ≤ Fintype.card {v | side v} at bound
  rw [(H).card_neighborFinset_eq_degree,same] at bound
  have count : Fintype.card ({v | side v} : Set V) = Nat.card {v // side v} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.refl _)
  rwa [count] at bound

end
end FourColor.SourceRegionMarkedSix
