import MettapediaFourColor.SourceTightRegionComponent
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Small source edge deficit forces a large component to exhaust its region

Every nonempty source region with connected exterior has edge deficit at
least three. The large rooted component has deficit at least nine unless
the original source is already coloured. Thus a total deficit at most
eleven leaves no room for a second component.
-/
namespace FourColor.SourceRegionComponentSlack

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (side : V → Prop) (root : V) (atRoot : side root)

local notation "C" => SourceTightRegionComponent.component G side root atRoot
local notation "rest" => fun v => side v ∧ ¬ C v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem crossing (ambient : G.Connected) (p : V → Prop)
    (inside : Nonempty {v // p v}) (outside : Nonempty {v // ¬ p v}) :
    ∃ u, p u ∧ ∃ v, G.Adj u v ∧ ¬ p v := by
  classical
  obtain ⟨a⟩ := inside
  obtain ⟨b⟩ := outside
  by_contra absent
  have closed : ∀ u, p u → ∀ v, G.Adj u v → p v := by
    intro u member v edge
    by_contra off
    exact absent ⟨u,member,v,edge,off⟩
  have along {u v : V} (path : G.Walk u v) : p u → p v := by
    induction path with
    | nil => exact id
    | cons edge _ ih => exact fun member => ih (closed _ member _ edge)
  obtain ⟨path⟩ := ambient a.val b.val
  exact b.property (along path a.property)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem rest_exterior_connected (ambient : G.Connected)
    (outside : (G.induce {v | ¬ side v}).Connected) :
    (G.induce {v | ¬ rest v}).Connected := by
  classical
  obtain ⟨a⟩ := outside.nonempty
  have off : ¬ C a.val := fun member => a.property member.choose
  obtain ⟨u,member,v,edge,absent⟩ := crossing G ambient C
    ⟨⟨root,SourceTightRegionComponent.root_member G side root atRoot⟩⟩ ⟨⟨a.val,off⟩⟩
  have out : ¬ side v := by
    intro within
    exact absent (SourceTightRegionComponent.closed G side root atRoot u v member within edge)
  have joined := SimpleGraph.connected_induce_union
    (SourceTightRegionComponent.connected G side root atRoot).preconnected outside.preconnected
    member out edge
  apply (RootedCutSaturation.induce_connected_congr (G := G) (first := fun v => ¬ rest v)
    (second := fun v => C v ∨ ¬ side v) (fun _ => by tauto)).mpr
  exact joined

variable (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

omit side root atRoot in
include sphere degrees in
theorem positive_deficit (p : V → Prop) (outside : (G.induce {v | ¬ p v}).Connected)
    (nonempty : Nonempty {v // p v}) (opposite : 4 ≤ Nat.card {v // ¬ p v}) :
    Nat.card (G.induce {v | p v}).edgeSet + 3 ≤ 3 * Nat.card {v // p v} := by
  by_cases many : 4 ≤ Nat.card {v // p v}
  · have strict := SourceRegionStrictDensity.bound rotation sphere degrees p outside many opposite
    omega
  have positive : 0 < Nat.card {v // p v} := Nat.card_pos
  let H := G.induce {v | p v}
  have bound := H.card_edgeFinset_le_card_choose_two
  rw [SimpleGraph.edgeFinset_card] at bound
  have vertices : Fintype.card ({v | p v} : Set V) = Nat.card {v // p v} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.refl _)
  have edges : Fintype.card H.edgeSet = Nat.card (G.induce {v | p v}).edgeSet := by
    rw [← Nat.card_eq_fintype_card]
  rw [vertices,edges] at bound
  interval_cases count : Nat.card {v // p v} <;> norm_num [count] at bound ⊢ <;> omega

include sphere degrees in
theorem colourable_or_connected
    (outside : (G.induce {v | ¬ side v}).Connected)
    (opposite : 7 ≤ Nat.card {v // ¬ side v})
    (budget : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + 11)
    (large : 7 ≤ Nat.card {v // C v}) :
    G.Colorable 4 ∨ (G.induce {v | side v}).Connected := by
  have other : 7 ≤ Nat.card {v // ¬ C v} := by
    let embed : {v // ¬ side v} → {v // ¬ C v} := fun v =>
      ⟨v.val,fun member => v.property member.choose⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ C v} => v.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees C
      (SourceTightRegionComponent.outside_connected G side root atRoot sphere.connected outside)
      large other with solved | sparse
  · exact Or.inl solved
  by_cases all : ∀ v, side v → C v
  · apply Or.inr
    have same : side = C := funext fun v => propext ⟨all v,fun member => member.choose⟩
    rw [same]
    exact SourceTightRegionComponent.connected G side root atRoot
  have nonempty : Nonempty {v // rest v} := by
    push Not at all
    obtain ⟨v,member,away⟩ := all
    exact ⟨⟨v,member,away⟩⟩
  have oppositeRest : 4 ≤ Nat.card {v // ¬ rest v} := by
    let embed : {v // ¬ side v} → {v // ¬ rest v} := fun v =>
      ⟨v.val,fun member => v.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ rest v} => v.val) same)
    exact (show 4 ≤ Nat.card {v // ¬ side v} from by omega).trans
      (Nat.card_le_card_of_injective embed injective)
  have strict := positive_deficit G rotation sphere degrees rest
    (rest_exterior_connected G side root atRoot sphere.connected outside) nonempty oppositeRest
  have vertices := SourceTightRegionComponent.vertex_partition G side root atRoot
  have edges := SourceTightRegionComponent.edge_partition G side root atRoot
  dsimp only at vertices edges strict
  exact False.elim (by omega)

end
end FourColor.SourceRegionComponentSlack
