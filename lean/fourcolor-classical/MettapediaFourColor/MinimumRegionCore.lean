import MettapediaFourColor.MinimalTerminalRegion

/-!
# Where extra edges of a minimum terminal region can occur

For a spanning tree of a smallest connected terminal region, mark the
terminals and tree branching vertices. Every additional induced edge has
both endpoints in the closed tree neighbourhood of the marked set.
Consequently, outside this core the induced region consists of tree paths.

This localizes encounters; it does not supply a colouring or assert that
the ambient neighbourhood of a path has any prescribed width.
-/
namespace FourColor.MinimumRegionCore
open SimpleGraph TerminalTreeSupply
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
  (T H : SimpleGraph V)

/-- A spanning connected graph can be rerouted around a deleted vertex
when its actual neighbours remain mutually reachable. -/
theorem delete_connected (connected : T.Connected) (included : T ≤ H)
    (u : V) (r : {v : V // v ≠ u})
    (neighbours : ∀ v (edge : T.Adj u v),
      (H.induce {u}ᶜ).Reachable ⟨v,edge.ne.symm⟩ r) :
    (H.induce {u}ᶜ).Connected := by
  have follow {a b : V} (p : T.Walk a b) : b = u → ∀ live : a ≠ u,
      (H.induce {u}ᶜ).Reachable ⟨a,live⟩ r := by
    induction p with
    | nil => intro same live; exact (live same).elim
    | @cons a b c edge tail ih =>
      intro finish live
      by_cases next : b = u
      · subst b
        exact neighbours a edge.symm
      · exact (show (H.induce {u}ᶜ).Adj ⟨a,live⟩ ⟨b,next⟩ from included edge).reachable.trans
          (ih finish next)
  have all (v : ↥({u}ᶜ : Set V)) : (H.induce {u}ᶜ).Reachable v r := by
    obtain ⟨p⟩ := connected.preconnected v.val u
    exact follow p rfl v.property
  letI : Nonempty ({u}ᶜ : Set V) := ⟨r⟩
  exact ⟨fun a b => (all a).trans (all b).symm⟩

lemma degree_two_neighbours (u a b : V) (degree : T.degree u = 2)
    (ua : T.Adj u a) (ub : T.Adj u b) (different : a ≠ b) :
    ∀ v, T.Adj u v → v = a ∨ v = b := by
  intro v uv
  by_contra missing
  have va : v ≠ a := fun same => missing (Or.inl same)
  have vb : v ≠ b := fun same => missing (Or.inr same)
  have subset : ({a,b,v} : Finset V) ⊆ T.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa using (by assumption : T.Adj u x)
  have bound := Finset.card_le_card subset
  simp [different,va.symm,vb.symm,degree] at bound

/-- An edge bypassing an internal degree-two tree vertex contradicts
that vertex's being a cut vertex of the induced region. -/
theorem no_bypass (tree : T.IsTree) (included : T ≤ H)
    (u a b z : V) (degree : T.degree u = 2)
    (ua : T.Adj u a) (ub : T.Adj u b) (different : a ≠ b)
    (cut : ¬(H.induce {u}ᶜ).Connected)
    (az : H.Adj a z) (zu : z ≠ u)
    (tail : T.Walk b z) (avoids : u ∉ tail.support) : False := by
  let r : {v : V // v ≠ u} := ⟨a,ua.ne.symm⟩
  have tailLive : ∀ x ∈ tail.support, x ∈ ({u}ᶜ : Set V) := by
    intro x hx same
    exact avoids (same ▸ hx)
  have bz : (H.induce {u}ᶜ).Reachable ⟨b,ub.ne.symm⟩ ⟨z,zu⟩ := by
    exact (tail.induce {u}ᶜ tailLive).reachable.mono (by intro x y h; exact included h)
  have ba : (H.induce {u}ᶜ).Reachable ⟨b,ub.ne.symm⟩ r :=
    bz.trans (show (H.induce {u}ᶜ).Adj ⟨z,zu⟩ r from az.symm).reachable
  apply cut
  apply delete_connected T H tree.connected included u r
  intro v uv
  rcases degree_two_neighbours T u a b degree ua ub different v uv with rfl | rfl
  · exact .refl _
  · exact ba

def marked (terminals : Finset V) : Finset V := terminals ∪ branches T

def core (terminals : Finset V) : Finset V :=
  marked T terminals ∪ (marked T terminals).biUnion (fun v => T.neighborFinset v)

/-- Every edge at a vertex outside the marked tree neighbourhood is a
literal tree edge. The cut condition will be supplied by minimality. -/
theorem outside_edges (tree : T.IsTree) (included : T ≤ H)
    (terminals : Finset V)
    (regular : ∀ v, v ∉ marked T terminals → T.degree v = 2)
    (cuts : ∀ v, v ∉ terminals → ¬(H.induce {v}ᶜ).Connected)
    (v : V) (outside : v ∉ core T terminals) (w : V) (edge : H.Adj v w) : T.Adj v w := by
  by_contra absent
  obtain ⟨p,path,_⟩ := tree.existsUnique_path v w
  cases p with
  | nil => exact edge.ne rfl
  | @cons a u w first rest =>
    have unmarked : u ∉ marked T terminals := by
      intro member
      apply outside
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u,member,by simpa using first.symm⟩)
    have degree := regular u unmarked
    have nonterminal : u ∉ terminals := fun ht => unmarked (Finset.mem_union_left _ ht)
    have uw : u ≠ w := by
      intro same
      exact absent (same ▸ first)
    cases rest with
    | nil => exact uw rfl
    | @cons u b w second tail =>
      have nodup := path.support_nodup
      simp only [Walk.support_cons,List.nodup_cons] at nodup
      have ab : v ≠ b := by
        intro same
        apply nodup.1
        exact List.mem_cons_of_mem _ (same ▸ tail.start_mem_support)
      have avoids : u ∉ tail.support := nodup.2.1
      exact no_bypass T H tree included u v b w degree first.symm second ab
        (cuts u nonterminal) edge uw.symm tail avoids

/-- The nonmarked portion of a terminal-leaved tree has degree exactly two. -/
theorem regular (tree : T.IsTree) (nontrivial : 2 ≤ Fintype.card V)
    (terminals : Finset V) (leaves : ∀ v, T.degree v = 1 → v ∈ terminals) :
    ∀ v, v ∉ marked T terminals → T.degree v = 2 := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro v outside
  have positive := tree.preconnected.minDegree_pos_of_nontrivial.trans_le
    (T.minDegree_le_degree v)
  have notLeaf : T.degree v ≠ 1 := fun h =>
    outside (Finset.mem_union_left _ (leaves v h))
  have notBranch : ¬3 ≤ T.degree v := fun h =>
    outside (Finset.mem_union_right _ (by simp [branches,h]))
  omega

/-- All exceptional incidences fit into a core linear in the number of
terminals. Connector lengths do not enter the estimate. -/
theorem core_card (tree : T.IsTree) (nontrivial : 2 ≤ Fintype.card V)
    (terminals : Finset V) (leaves : ∀ v, T.degree v = 1 → v ∈ terminals) :
    (core T terminals).card + 8 ≤ 6 * terminals.card := by
  have branchesBound := branching_bound T tree nontrivial
  have leavesBound : (TerminalTreeSupply.leaves T).card ≤ terminals.card := by
    apply Finset.card_le_card
    intro v hv
    exact leaves v (Finset.mem_filter.mp hv).2
  have markedBound := Finset.card_union_le terminals (branches T)
  change (marked T terminals).card ≤ terminals.card + (branches T).card at markedBound
  have sumSplit := (marked T terminals).sum_add_sum_compl (fun v => T.degree v)
  have sumOutside : (∑ v ∈ (marked T terminals)ᶜ, T.degree v) =
      2 * ((marked T terminals)ᶜ).card := by
    calc
      _ = ∑ _v ∈ (marked T terminals)ᶜ, 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        exact regular T tree nontrivial terminals leaves v (Finset.mem_compl.mp hv)
      _ = _ := by simp [Nat.mul_comm]
  rw [sumOutside,T.sum_degrees_eq_twice_card_edges] at sumSplit
  have complement := Finset.card_compl_add_card (marked T terminals)
  have edges := tree.card_edgeFinset
  have degreeSum : (∑ v ∈ marked T terminals, T.degree v) + 2 =
      2 * (marked T terminals).card := by omega
  have unionBound := Finset.card_union_le (marked T terminals)
    ((marked T terminals).biUnion (fun v => T.neighborFinset v))
  have neighbours : ((marked T terminals).biUnion (fun v => T.neighborFinset v)).card ≤
      ∑ v ∈ marked T terminals, T.degree v := by
    simpa using (Finset.card_biUnion_le (s := marked T terminals)
      (t := fun v => T.neighborFinset v))
  change (core T terminals).card ≤ _ at unionBound
  omega

/-- Outside the core the induced region is literally a subgraph of its
tree, not merely a collection of abstract path profiles. -/
theorem outside_acyclic (tree : T.IsTree) (included : T ≤ H)
    (terminals : Finset V)
    (regular : ∀ v, v ∉ marked T terminals → T.degree v = 2)
    (cuts : ∀ v, v ∉ terminals → ¬(H.induce {v}ᶜ).Connected) :
    (H.induce ((core T terminals : Set V)ᶜ)).IsAcyclic := by
  apply SimpleGraph.IsAcyclic.anti (G' := T.induce ((core T terminals : Set V)ᶜ))
    ?_ (tree.isAcyclic.induce _)
  intro a b edge
  exact outside_edges T H tree included terminals regular cuts a.val a.property b.val edge

end
end FourColor.MinimumRegionCore
