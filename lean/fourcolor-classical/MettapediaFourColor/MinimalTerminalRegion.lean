import MettapediaFourColor.TerminalTreeSupply
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Geometric constraints on a smallest connecting region

Every nonterminal is essential to terminal connectivity. More generally,
a replacement walk joining two retained connected shores gives an exact
vertex-budget inequality. The replacement's connectedness is proved from
its actual walk and attachment vertices; it is not an oracle premise.
-/
namespace FourColor.MinimalTerminalRegion
open SimpleGraph TerminalTreeSupply
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (terminals S : Finset V)
  (eligible : Eligible G terminals S)
  (least : ∀ U : Finset V, Eligible G terminals U → S.card ≤ U.card)

include eligible least in
theorem erase_disconnects (v : V) (inside : v ∈ S) (notTerminal : v ∉ terminals) :
    ¬(G.induce ((S.erase v : Finset V) : Set V)).Connected := by
  intro connected
  have kept : terminals ⊆ S.erase v := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨fun same => notTerminal (same ▸ ht),eligible.1 ht⟩
  have bound := least (S.erase v) ⟨kept,connected⟩
  have count := Finset.card_erase_add_one inside
  omega

include least in
lemma component_cannot_contain_all (v : V) (inside : v ∈ S)
    (K : (G.induce ((S.erase v : Finset V) : Set V)).ConnectedComponent) :
    ¬∀ t ∈ terminals, ∃ ht : t ∈ S.erase v,
      (G.induce ((S.erase v : Finset V) : Set V)).connectedComponentMk ⟨t,ht⟩ = K := by
  intro allTerminals
  let U : Finset V := K.supp.toFinset.image Subtype.val
  have subset : U ⊆ S.erase v := by
    intro u hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact x.property
  have kept : terminals ⊆ U := by
    intro t ht
    obtain ⟨member,component⟩ := allTerminals t ht
    exact Finset.mem_image.mpr ⟨⟨t,member⟩,by simpa using component,rfl⟩
  let projection : K.toSimpleGraph →g G.induce (U : Set V) := {
    toFun := fun x => ⟨x.val.val,Finset.mem_image.mpr ⟨x.val,by simpa using x.property,rfl⟩⟩
    map_rel' := fun h => h }
  have onto : Function.Surjective projection := by
    intro u
    obtain ⟨x,hx,same⟩ := Finset.mem_image.mp u.property
    refine ⟨⟨x,?_⟩,Subtype.ext same⟩
    change (G.induce ((S.erase v : Finset V) : Set V)).connectedComponentMk x = K
    simpa using hx
  have bound := least U ⟨kept,K.connected_toSimpleGraph.map projection onto⟩
  have count := Finset.card_le_card subset
  have smaller := Finset.card_erase_add_one inside
  omega

include eligible least in
/-- The two separated vertices are actual prescribed terminals. -/
theorem separates_terminals (nonempty : terminals.Nonempty) (v : V)
    (inside : v ∈ S) (notTerminal : v ∉ terminals) :
    ∃ a b : ↥(S.erase v), a.val ∈ terminals ∧ b.val ∈ terminals ∧
      ¬(G.induce ((S.erase v : Finset V) : Set V)).Reachable a b := by
  obtain ⟨a,ha⟩ := nonempty
  have ae : a ∈ S.erase v :=
    Finset.mem_erase.mpr ⟨fun same => notTerminal (same ▸ ha),eligible.1 ha⟩
  let H := G.induce ((S.erase v : Finset V) : Set V)
  let root : ↥(S.erase v) := ⟨a,ae⟩
  have impossible := component_cannot_contain_all G terminals S least v inside
    (H.connectedComponentMk root)
  by_contra missing
  apply impossible
  intro t ht
  have te : t ∈ S.erase v :=
    Finset.mem_erase.mpr ⟨fun same => notTerminal (same ▸ ht),eligible.1 ht⟩
  refine ⟨te,?_⟩
  apply ConnectedComponent.sound
  by_contra disconnected
  exact missing ⟨⟨t,te⟩,root,ht,ha,disconnected⟩

include least in
/-- A literal walk connects both retained shores. Minimality then bounds
the removed vertices by the genuinely new vertices of that walk. -/
theorem walk_shortcut_budget (A B : Finset V) (kept : terminals ⊆ A ∪ B)
    (contained : A ∪ B ⊆ S)
    (left : (G.induce (A : Set V)).Connected)
    (right : (G.induce (B : Set V)).Connected)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (p : G.Walk a b) :
    (S \ (A ∪ B)).card ≤ (p.support.toFinset \ (A ∪ B)).card := by
  let W := p.support.toFinset
  have walkConnected : (G.induce (W : Set V)).Connected := by
    have same : (W : Set V) = {v | v ∈ p.support} := by ext v; simp [W]
    rw [same]
    exact p.connected_induce_support
  have first : (G.induce ((A ∪ W : Finset V) : Set V)).Connected := by
    rw [Finset.coe_union]
    apply induce_union_connected left.preconnected walkConnected.preconnected
    exact ⟨a,ha,by simp [W]⟩
  have allConnected : (G.induce ((A ∪ W ∪ B : Finset V) : Set V)).Connected := by
    rw [Finset.coe_union]
    apply induce_union_connected first.preconnected right.preconnected
    exact ⟨b,by simp [W],hb⟩
  have covered : terminals ⊆ A ∪ W ∪ B := by
    intro t ht
    have member := kept ht
    simp only [Finset.mem_union] at member ⊢
    tauto
  have bound := least (A ∪ W ∪ B) ⟨covered,allConnected⟩
  have old := Finset.card_sdiff_add_card_eq_card contained
  have fresh := Finset.card_sdiff_add_card_eq_card
    (show A ∪ B ⊆ A ∪ W ∪ B by intro x hx; simp_all only [Finset.mem_union]; tauto)
  have difference : (A ∪ W ∪ B) \ (A ∪ B) = W \ (A ∪ B) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  rw [difference] at fresh
  change (S \ (A ∪ B)).card ≤ (W \ (A ∪ B)).card
  omega

include least in
/-- A connector with k removed internal vertices cannot be replaced by an
ambient path of fewer than k+1 edges. -/
theorem connector_length_bound (A B : Finset V) (kept : terminals ⊆ A ∪ B)
    (contained : A ∪ B ⊆ S)
    (left : (G.induce (A : Set V)).Connected)
    (right : (G.induce (B : Set V)).Connected)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (different : a ≠ b) (p : G.Walk a b) :
    (S \ (A ∪ B)).card + 1 ≤ p.length := by
  have budget := walk_shortcut_budget G terminals S least A B kept contained left right a b ha hb p
  have endpoints : ({a,b} : Finset V) ⊆ p.support.toFinset := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  have keptEnds : ({a,b} : Finset V) ⊆ A ∪ B := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp_all
  have subset : p.support.toFinset \ (A ∪ B) ⊆ p.support.toFinset \ {a,b} := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun h => (Finset.mem_sdiff.mp hx).2 (keptEnds h)⟩
  have small := Finset.card_le_card subset
  have count := Finset.card_sdiff_add_card_eq_card endpoints
  have two : ({a,b} : Finset V).card = 2 := by simp [different]
  rw [two] at count
  have support := List.toFinset_card_le p.support
  have length : p.support.length = p.length+1 := p.length_support
  omega

include least in
/-- The connector cannot be longer than a shortest ambient replacement.
This constrains encounters between distant parts of a minimum region. -/
theorem connector_distance_bound (connected : G.Connected)
    (A B : Finset V) (kept : terminals ⊆ A ∪ B) (contained : A ∪ B ⊆ S)
    (left : (G.induce (A : Set V)).Connected)
    (right : (G.induce (B : Set V)).Connected)
    (a b : V) (ha : a ∈ A) (hb : b ∈ B) (different : a ≠ b) :
    (S \ (A ∪ B)).card + 1 ≤ G.dist a b := by
  obtain ⟨p,hp⟩ := connected.exists_walk_length_eq_dist a b
  simpa [hp] using
    connector_length_bound G terminals S least A B kept contained left right a b ha hb different p

include least in
/-- If the shores approach a common point within radius r, the part that
can be replaced between them has fewer than 2r vertices. -/
theorem collision_bound (connected : G.Connected)
    (A B : Finset V) (kept : terminals ⊆ A ∪ B) (contained : A ∪ B ⊆ S)
    (left : (G.induce (A : Set V)).Connected)
    (right : (G.induce (B : Set V)).Connected)
    (a b x : V) (ha : a ∈ A) (hb : b ∈ B) (different : a ≠ b)
    (r : ℕ) (nearLeft : G.dist a x ≤ r) (nearRight : G.dist x b ≤ r) :
    (S \ (A ∪ B)).card + 1 ≤ 2*r := by
  have bound := connector_distance_bound G terminals S least connected
    A B kept contained left right a b ha hb different
  have triangle : G.dist a b ≤ G.dist a x + G.dist x b := connected.dist_triangle
  omega

end
end FourColor.MinimalTerminalRegion
