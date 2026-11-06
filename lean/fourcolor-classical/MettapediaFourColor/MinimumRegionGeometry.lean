import MettapediaFourColor.MinimumRegionCore

/-!
# The core is supplied by actual minimum-region geometry

Minimality supplies the cut-vertex condition used by `MinimumRegionCore`.
The remaining vertices have degree two in the whole induced region, and
the graph they induce is acyclic. No abstract incidence graph is substituted
for the original graph.
-/
namespace FourColor.MinimumRegionGeometry
open SimpleGraph TerminalTreeSupply MinimumRegionCore
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (terminals : Finset V) (R : Supplied G terminals)

def regionTerminals : Finset ↥R.vertices :=
  Finset.univ.filter fun v => v.val ∈ terminals

theorem terminals_card : (regionTerminals G terminals R).card = terminals.card := by
  have image : (regionTerminals G terminals R).image Subtype.val = terminals := by
    ext v
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hx).2
    · intro h
      exact Finset.mem_image.mpr ⟨⟨v,R.contains h⟩,by simp [regionTerminals,h],rfl⟩
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans
    (congrArg Finset.card image)

theorem cuts (u : ↥R.vertices) (notTerminal : u ∉ regionTerminals G terminals R) :
    ¬((G.induce (R.vertices : Set V)).induce {u}ᶜ).Connected := by
  intro connected
  have absent : u.val ∉ terminals := by simpa [regionTerminals] using notTerminal
  have eligible : Eligible G terminals R.vertices :=
    ⟨R.contains,Connected.mono R.included R.tree.connected⟩
  apply MinimalTerminalRegion.erase_disconnects G terminals R.vertices
    eligible R.minimal u.val u.property absent
  let projection : ((G.induce (R.vertices : Set V)).induce {u}ᶜ) →g
      G.induce ((R.vertices.erase u.val : Finset V) : Set V) := {
    toFun := fun x => ⟨x.val.val,Finset.mem_erase.mpr
      ⟨fun same => x.property (Subtype.ext same),x.val.property⟩⟩
    map_rel' := fun edge => edge }
  apply connected.map projection
  intro x
  have hx := Finset.mem_erase.mp x.property
  exact ⟨⟨⟨x.val,hx.2⟩,fun same => hx.1 (congrArg Subtype.val same)⟩,Subtype.ext rfl⟩

theorem regular (two : 2 ≤ terminals.card) :
    ∀ v, v ∉ marked R.graph (regionTerminals G terminals R) → R.graph.degree v = 2 := by
  have count : 2 ≤ Fintype.card ↥R.vertices := by
    rw [Fintype.card_coe]
    exact two.trans (Finset.card_le_card R.contains)
  apply MinimumRegionCore.regular R.graph R.tree count
  intro v degree
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,R.leaves v degree⟩

def core : Finset ↥R.vertices := MinimumRegionCore.core R.graph (regionTerminals G terminals R)

theorem core_card (two : 2 ≤ terminals.card) :
    (core G terminals R).card + 8 ≤ 6 * terminals.card := by
  have count : 2 ≤ Fintype.card ↥R.vertices := by
    rw [Fintype.card_coe]
    exact two.trans (Finset.card_le_card R.contains)
  have bound := MinimumRegionCore.core_card R.graph R.tree count
    (regionTerminals G terminals R) (fun v degree =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,R.leaves v degree⟩)
  rw [terminals_card] at bound
  exact bound

theorem core_contains : regionTerminals G terminals R ⊆ core G terminals R := by
  intro v hv
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)

theorem outside_edges (two : 2 ≤ terminals.card) (v : ↥R.vertices)
    (outside : v ∉ core G terminals R) (w : ↥R.vertices) :
    G.Adj v.val w.val ↔ R.graph.Adj v w := by
  constructor
  · exact MinimumRegionCore.outside_edges R.graph (G.induce (R.vertices : Set V))
      R.tree R.included _ (regular G terminals R two) (cuts G terminals R) v outside w
  · intro edge
    exact R.included edge

theorem outside_degree (two : 2 ≤ terminals.card) (v : ↥R.vertices)
    (outside : v ∉ core G terminals R) :
    (G.induce (R.vertices : Set V)).degree v = 2 := by
  have same : (G.induce (R.vertices : Set V)).neighborFinset v = R.graph.neighborFinset v := by
    ext w
    simpa using outside_edges G terminals R two v outside w
  have degree := regular G terminals R two v
    (fun h => outside (Finset.mem_union_left _ h))
  simpa using congrArg Finset.card same |>.trans (by simpa using degree)

theorem outside_acyclic (two : 2 ≤ terminals.card) :
    ((G.induce (R.vertices : Set V)).induce ((core G terminals R : Set ↥R.vertices)ᶜ)).IsAcyclic :=
  MinimumRegionCore.outside_acyclic R.graph (G.induce (R.vertices : Set V))
    R.tree R.included _ (regular G terminals R two) (cuts G terminals R)

end
end FourColor.MinimumRegionGeometry
