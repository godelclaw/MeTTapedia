import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# A connected terminal set has a tree with bounded branching

Choose a smallest connected induced vertex region containing the specified
terminals, then take a spanning tree of that region. Every leaf is a terminal:
otherwise deleting it leaves a smaller connected region. The degree sum
bounds branching vertices by the number of terminals minus two.

Edges of the supplied tree are literal ambient edges. This does not bound
the width of its neighbourhood or remove additional ambient edges between
its vertices.
-/
namespace FourColor.TerminalTreeSupply
open SimpleGraph
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def Eligible (terminals S : Finset V) : Prop :=
  terminals ⊆ S ∧ (G.induce (S : Set V)).Connected

theorem minimum_exists (connected : G.Connected) (terminals : Finset V) :
    ∃ S : Finset V, Eligible G terminals S ∧
      ∀ U : Finset V, Eligible G terminals U → S.card ≤ U.card := by
  let choices := Finset.univ.filter (Eligible G terminals)
  have available : choices.Nonempty := by
    refine ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
    · exact Finset.subset_univ _
    · let lift : G →g G.induce ((Finset.univ : Finset V) : Set V) := {
        toFun := fun v => ⟨v,by simp⟩
        map_rel' := fun h => h }
      exact connected.map lift (fun v => ⟨v.val,Subtype.ext rfl⟩)
  obtain ⟨S,member,least⟩ := choices.exists_min_image Finset.card available
  exact ⟨S,(Finset.mem_filter.mp member).2,fun U h => least U (by simp [choices,h])⟩

/-- The actual tree, together with its attachment to the original graph. -/
structure Supplied (terminals : Finset V) where
  vertices : Finset V
  contains : terminals ⊆ vertices
  graph : SimpleGraph ↥vertices
  included : graph ≤ G.induce (vertices : Set V)
  tree : graph.IsTree
  leaves : ∀ v, graph.degree v = 1 → v.val ∈ terminals
  minimal : ∀ U : Finset V, Eligible G terminals U → vertices.card ≤ U.card

/-- Deleting a leaf of a spanning tree deletes no prescribed terminal. -/
theorem supplied (connected : G.Connected) (terminals : Finset V) :
    Nonempty (Supplied G terminals) := by
  obtain ⟨S,eligible,least⟩ := minimum_exists G connected terminals
  obtain ⟨T,included,tree⟩ := eligible.2.exists_isTree_le
  refine ⟨⟨S,eligible.1,T,included,tree,?_,least⟩⟩
  intro v degree
  by_contra notTerminal
  have reduced := tree.connected.induce_compl_singleton_of_degree_eq_one degree
  let projection : T.induce {v}ᶜ →g G.induce ((S.erase v.val : Finset V) : Set V) := {
    toFun := fun x => ⟨x.val.val,by
      apply Finset.mem_erase.mpr
      refine ⟨?_,x.val.property⟩
      intro same
      exact x.property (Subtype.ext same)⟩
    map_rel' := fun h => included h }
  have onto : Function.Surjective projection := by
    intro x
    have member := Finset.mem_erase.mp x.property
    let y : ↥S := ⟨x.val,member.2⟩
    have different : y ∈ ({v} : Set ↥S)ᶜ := by
      intro same
      exact member.1 (congrArg Subtype.val same)
    exact ⟨⟨y,different⟩,Subtype.ext rfl⟩
  have bound := least (S.erase v.val) ⟨?_,reduced.map projection onto⟩
  · have count := Finset.card_erase_add_one v.property
    omega
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun same => notTerminal (same ▸ hx),eligible.1 hx⟩

variable {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W)

def leaves : Finset W := Finset.univ.filter fun v => T.degree v = 1
def branches : Finset W := Finset.univ.filter fun v => 3 ≤ T.degree v

/-- Degree two contributes no excess; every branching vertex uses at
least one of the leaf count's two-unit surplus. -/
theorem branching_bound (tree : T.IsTree) (nontrivial : 2 ≤ Fintype.card W) :
    (branches T).card + 2 ≤ (leaves T).card := by
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have positive (v : W) : 1 ≤ T.degree v := by
    have h := tree.preconnected.minDegree_pos_of_nontrivial
    exact h.trans_le (T.minDegree_le_degree v)
  have point (v : W) : 2 + (if 3 ≤ T.degree v then 1 else 0) ≤
      T.degree v + (if T.degree v = 1 then 1 else 0) := by
    have h := positive v
    split_ifs <;> omega
  have total := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset W)) => point v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  rw [T.sum_degrees_eq_twice_card_edges] at total
  have leafCount : (∑ v : W, if T.degree v = 1 then 1 else 0) = (leaves T).card := by
    simp [leaves]
  have branchCount : (∑ v : W, if 3 ≤ T.degree v then 1 else 0) = (branches T).card := by
    simp [branches]
  rw [leafCount,branchCount] at total
  have edges : T.edgeFinset.card + 1 = Fintype.card W := tree.card_edgeFinset
  norm_cast at total
  omega

variable {G}

/-- The count is controlled by the original terminal set, even when the
connecting paths are arbitrarily long. -/
theorem Supplied.branches_le (terminals : Finset V) (supplied : Supplied G terminals)
    (two : 2 ≤ terminals.card) :
    (branches supplied.graph).card + 2 ≤ terminals.card := by
  have count : 2 ≤ Fintype.card ↥supplied.vertices := by
    rw [Fintype.card_coe]
    exact two.trans (Finset.card_le_card supplied.contains)
  have bound := branching_bound supplied.graph supplied.tree count
  have leavesBound : (TerminalTreeSupply.leaves supplied.graph).card ≤ terminals.card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro v hv
      exact supplied.leaves v (Finset.mem_filter.mp hv).2
    · intro a _ b _ same
      exact Subtype.ext same
  exact bound.trans leavesBound

end
end FourColor.TerminalTreeSupply
