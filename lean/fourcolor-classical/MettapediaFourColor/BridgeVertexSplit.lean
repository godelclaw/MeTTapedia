import MettapediaFourColor.SourceTightRegionComponent

/-!
# The two actual vertex shores of a bridge

Deleting one bridge in a connected graph leaves exactly the components
of its two endpoints. Both induced shores are connected, and the bridge
is their unique crossing edge. Exact vertex and edge partitions retain
the one crossing edge rather than discarding its contribution.
-/
namespace FourColor.BridgeVertexSplit

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24PlanarBondBoundaryOrder

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} (H : SimpleGraph V) (u v : V)

abbrev cutGraph := H.deleteEdges {s(u, v)}
def left (x : V) : Prop := (cutGraph H u v).Reachable u x

local notation "K" => cutGraph H u v
local notation "L" => left H u v

theorem at_left : L u := .rfl

theorem at_right (bridge : H.IsBridge s(u, v)) : ¬ L v := bridge

theorem classify (connected : H.Connected) (x : V) :
    L x ∨ (K).Reachable v x := by
  have along {a b : V} (path : H.Walk a b) :
      (L a ∨ (K).Reachable v a) → (L b ∨ (K).Reachable v b) := by
    induction path with
    | nil => exact id
    | @cons a b c edge tail ih =>
      intro old
      apply ih
      by_cases same : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inr .rfl
        · exact Or.inl .rfl
      · have kept : (K).Adj a b := by
          exact SimpleGraph.deleteEdges_adj.mpr
            ⟨edge,by simpa only [Set.mem_singleton_iff] using same⟩
        exact old.elim (fun first => Or.inl (first.trans kept.reachable))
          (fun second => Or.inr (second.trans kept.reachable))
  obtain ⟨path⟩ := connected u x
  exact along path (Or.inl .rfl)

theorem right_iff (connected : H.Connected) (bridge : H.IsBridge s(u, v)) (x : V) :
    ¬ L x ↔ (K).Reachable v x := by
  constructor
  · intro absent
    exact (classify H u v connected x).resolve_left absent
  · intro last first
    exact bridge (first.trans last.symm)

theorem unique_crossing (bridge : H.IsBridge s(u, v))
    (a b : V) (first : L a) (last : ¬ L b) (edge : H.Adj a b) : a = u ∧ b = v := by
  by_cases same : s(a, b) = s(u, v)
  · rcases Sym2.eq_iff.mp same with correct | ⟨rfl,rfl⟩
    · exact correct
    · exact (bridge first).elim
  · have kept : (K).Adj a b := by
      exact SimpleGraph.deleteEdges_adj.mpr ⟨edge,by simpa only [Set.mem_singleton_iff] using same⟩
    exact (last (first.trans kept.reachable)).elim

private theorem reachable_connected (G : SimpleGraph V) (root : V) :
    (G.induce {x | G.Reachable root x}).Connected := by
  let C := G.connectedComponentMk root
  let iso : G.induce {x | G.Reachable root x} ≃g C.toSimpleGraph := {
    toFun := fun x => ⟨x.val,(ConnectedComponent.sound x.property).symm⟩
    invFun := fun x => ⟨x.val,(ConnectedComponent.exact x.property).symm⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mpr C.connected_toSimpleGraph

theorem left_connected : (H.induce {x | L x}).Connected := by
  have small := reachable_connected K u
  apply SimpleGraph.Connected.mono (G := (K).induce {x | L x}) (G' := H.induce {x | L x}) ?_ small
  intro a b edge
  exact (SimpleGraph.deleteEdges_adj.mp edge).1

theorem right_connected (connected : H.Connected) (bridge : H.IsBridge s(u, v)) :
    (H.induce {x | ¬ L x}).Connected := by
  have small := reachable_connected K v
  have inH : (H.induce {x | (K).Reachable v x}).Connected :=
    SimpleGraph.Connected.mono
      (G := (K).induce {x | (K).Reachable v x})
      (G' := H.induce {x | (K).Reachable v x})
      (fun _ _ edge => (SimpleGraph.deleteEdges_adj.mp edge).1) small
  exact (RootedCutSaturation.induce_connected_congr (G := H)
    (first := fun x => ¬ L x) (second := fun x => (K).Reachable v x)
    (right_iff H u v connected bridge)).mpr inH

variable [Fintype V] [DecidableEq V] [DecidableRel H.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem vertex_count [Finite V] : Nat.card {x // L x} + Nat.card {x // ¬ L x} = Nat.card V := by
  have count := Nat.card_congr (Equiv.sumCompl L)
  simpa only [Nat.card_sum] using count

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem edge_count [Finite V] (adjacent : H.Adj u v) (bridge : H.IsBridge s(u, v)) :
    Nat.card (H.induce {x | L x}).edgeSet + Nat.card (H.induce {x | ¬ L x}).edgeSet + 1 =
      Nat.card H.edgeSet := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have pair (p : V → Prop) (a b : V) :
      s(a, b) ∈ graphEdgesAllOnSide H p ↔ H.Adj a b ∧ p a ∧ p b := by
    rw [mem_graphEdgesAllOnSide_iff]
    simp only [SimpleGraph.mem_edgeSet,Sym2.mem_iff]
    constructor
    · rintro ⟨edge,ends⟩
      exact ⟨edge,ends a (Or.inl rfl),ends b (Or.inr rfl)⟩
    · rintro ⟨edge,first,last⟩
      exact ⟨edge,fun w member => member.elim (fun same => same ▸ first)
        (fun same => same ▸ last)⟩
  let A := graphEdgesAllOnSide H L
  let B := graphEdgesAllOnSide H (fun x => ¬ L x)
  have partition : H.edgeFinset = insert s(u, v) (A ∪ B) := by
    ext e
    refine Sym2.inductionOn e ?_
    intro a b
    simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Finset.mem_insert,
      Finset.mem_union]
    change H.Adj a b ↔ s(a, b) = s(u, v) ∨
      s(a, b) ∈ graphEdgesAllOnSide H L ∨ s(a, b) ∈ graphEdgesAllOnSide H (fun x => ¬ L x)
    rw [pair,pair]
    constructor
    · intro edge
      by_cases first : L a <;> by_cases last : L b
      · exact Or.inr (Or.inl ⟨edge,first,last⟩)
      · obtain ⟨rfl,rfl⟩ := unique_crossing H u v bridge a b first last edge
        exact Or.inl rfl
      · obtain ⟨rfl,rfl⟩ := unique_crossing H u v bridge b a last first edge.symm
        exact Or.inl (Sym2.eq_swap)
      · exact Or.inr (Or.inr ⟨edge,first,last⟩)
    · rintro (same | ⟨edge,_,_⟩ | ⟨edge,_,_⟩)
      · have member : s(u, v) ∈ H.edgeSet := adjacent
        rw [← same] at member
        exact member
      · exact edge
      · exact edge
  have disjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e first last
    revert first last
    refine Sym2.inductionOn e ?_
    intro a b first last
    exact ((pair (fun x => ¬ L x) a b).mp last).2.1 ((pair L a b).mp first).2.1
  have off : s(u, v) ∉ A ∪ B := by
    intro member
    rcases Finset.mem_union.mp member with first | last
    · exact bridge ((pair L u v).mp first).2.2
    · exact ((pair (fun x => ¬ L x) u v).mp last).2.1 .rfl
  have count := congrArg Finset.card partition
  rw [Finset.card_insert_of_notMem off,Finset.card_union_of_disjoint disjoint] at count
  simpa only [A,B,card_graphEdgesAllOnSide_eq_card_inducedEdgeSet,
    SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card] using count.symm

end
end FourColor.BridgeVertexSplit
