import MettapediaFourColor.ProperSixRegionDensity
import MettapediaFourColor.SourceConnectedExteriorDensity
import Mettapedia.GraphTheory.FourColor.RootedCutSaturation

/-!
# A tight region containing a large component is connected or colours the source

The root component has connected complement. Its edge deficit is at least
nine unless the original source is already coloured. Any additional
component has positive deficit, contradicting the total deficit of nine.
The component is selected by actual induced reachability.
-/
namespace FourColor.SourceTightRegionComponent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CyclicThreeCutConnectedSides
open GoertzelV24RotationVertexCutProfile
open GoertzelV24PlanarBondBoundaryOrder

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (side : V → Prop) (root : V) (atRoot : side root)

def component : V → Prop := inducedReachableSide G side root atRoot

local notation "C" => component G side root atRoot
local notation "rest" => fun v => side v ∧ ¬ C v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem subset (v : V) (member : C v) : side v := member.choose

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem root_member : C root := inducedReachableSide_root side root atRoot

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem closed (v w : V) (member : C v) (within : side w) (edge : G.Adj v w) : C w :=
  ⟨within,member.choose_spec.trans
    (show (G.induce {v | side v}).Adj ⟨v,member.choose⟩ ⟨w,within⟩ from edge).reachable⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem connected : (G.induce {v | C v}).Connected :=
  RootedCutSaturation.induce_inducedReachableSide_connected side root atRoot

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem outside_connected (ambient : G.Connected)
    (outside : (G.induce {v | ¬ side v}).Connected) :
    (G.induce {v | ¬ C v}).Connected := by
  obtain ⟨a⟩ := outside.nonempty
  have result := RootedCutSaturation.induce_complement_component_complement_connected
    ambient (fun v => ¬ side v) outside a.val root a.property (not_not_intro atRoot)
  have same (v : V) : C v ↔ inducedReachableSide G (fun p => ¬¬side p)
      root (not_not_intro atRoot) v := by
    constructor
    · exact RootedCutSaturation.inducedReachableSide_mono
        (fun _ member => not_not_intro member) root atRoot v
    · exact RootedCutSaturation.inducedReachableSide_mono
        (fun _ member => not_not.mp member) root (not_not_intro atRoot) v
  exact (RootedCutSaturation.induce_connected_congr
    (fun v => not_congr (same v))).mpr result

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem vertex_partition [Finite V] : Nat.card {v // C v} + Nat.card {v // rest v} =
    Nat.card {v // side v} := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have partition := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter side) C
  have first : (Finset.univ.filter side).filter C = Finset.univ.filter C := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨subset G side root atRoot v h,h⟩⟩
  rw [first] at partition
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.filter_filter]
    using partition

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem edge_partition [Finite V] : Nat.card (G.induce {v | C v}).edgeSet +
    Nat.card (G.induce {v | rest v}).edgeSet = Nat.card (G.induce {v | side v}).edgeSet := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have pair (p : V → Prop) (u v : V) :
      s(u,v) ∈ graphEdgesAllOnSide G p ↔ G.Adj u v ∧ p u ∧ p v := by
    rw [mem_graphEdgesAllOnSide_iff]
    simp only [SimpleGraph.mem_edgeSet,Sym2.mem_iff]
    constructor
    · rintro ⟨edge,ends⟩
      exact ⟨edge,ends u (Or.inl rfl),ends v (Or.inr rfl)⟩
    · rintro ⟨edge,first,last⟩
      exact ⟨edge,fun w member => member.elim (fun same => same ▸ first)
        (fun same => same ▸ last)⟩
  have partition : graphEdgesAllOnSide G side =
      graphEdgesAllOnSide G C ∪ graphEdgesAllOnSide G rest := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    rw [Finset.mem_union,pair,pair,pair]
    constructor
    · rintro ⟨edge,first,last⟩
      by_cases onComponent : C u
      · exact Or.inl ⟨edge,onComponent,closed G side root atRoot u v onComponent last edge⟩
      · apply Or.inr
        refine ⟨edge,⟨first,onComponent⟩,last,?_⟩
        intro member
        exact onComponent (closed G side root atRoot v u member first edge.symm)
    · rintro (⟨edge,first,last⟩ | ⟨edge,first,last⟩)
      · exact ⟨edge,subset G side root atRoot u first,subset G side root atRoot v last⟩
      · exact ⟨edge,first.1,last.1⟩
  have disjoint : Disjoint (graphEdgesAllOnSide G C) (graphEdgesAllOnSide G rest) := by
    apply Finset.disjoint_left.mpr
    intro e first last
    revert first last
    refine Sym2.inductionOn e ?_
    intro u v first last
    obtain ⟨_,within,_⟩ := (pair C u v).mp first
    exact ((pair rest u v).mp last).2.1.2 within
  have count := Finset.card_union_of_disjoint disjoint
  rw [← partition] at count
  simpa only [card_graphEdgesAllOnSide_eq_card_inducedEdgeSet,
    Nat.card_eq_fintype_card] using count.symm

variable (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

include sphere degrees in
theorem colourable_or_connected
    (outside : (G.induce {v | ¬ side v}).Connected)
    (opposite : 7 ≤ Nat.card {v // ¬ side v})
    (tight : Nat.card (G.induce {v | side v}).edgeSet + 9 =
      3 * Nat.card {v // side v})
    (large : 7 ≤ Nat.card {v // C v}) :
    G.Colorable 4 ∨ (G.induce {v | side v}).Connected := by
  have other : 7 ≤ Nat.card {v // ¬ C v} := by
    let embed : {v // ¬ side v} → {v // ¬ C v} := fun v =>
      ⟨v.val,fun member => v.property (subset G side root atRoot v.val member)⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ C v} => v.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees C
      (outside_connected G side root atRoot sphere.connected outside) large other
      with solved | sparse
  · exact Or.inl solved
  by_cases all : ∀ v, side v → C v
  · apply Or.inr
    have same : side = C := funext fun v => propext ⟨all v,subset G side root atRoot v⟩
    rw [same]
    exact connected G side root atRoot
  have nonempty : Nonempty {v // rest v} := by
    push Not at all
    obtain ⟨v,member,away⟩ := all
    exact ⟨⟨v,member,away⟩⟩
  have proper : Nonempty {v // ¬ rest v} :=
    ⟨⟨root,fun member => member.2 (root_member G side root atRoot)⟩⟩
  have strict := ProperSixRegionDensity.bound G sphere.connected
    (fun v => by
      calc
        _ = G.degree v := G.degree_instance_independent v _ _
        _ ≤ 6 := by rcases degrees v <;> omega) rest nonempty proper
  have vertices := vertex_partition G side root atRoot
  have edges := edge_partition G side root atRoot
  dsimp only at vertices edges strict
  exact False.elim (by omega)

end
end FourColor.SourceTightRegionComponent
