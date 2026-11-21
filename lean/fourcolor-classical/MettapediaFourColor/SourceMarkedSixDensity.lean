import MettapediaFourColor.SourceRegionMarkedSix

/-!
# A small deficit around a marked original six-valent vertex

The marker and its induced neighbours are disjoint from all original
pentagons. If the edge deficit is paid by at most eight units in total,
with at most four units apart from those pentagons, a region of at least
two vertices colours the whole source. Puncturing the marker preserves
the connected exterior and contradicts the source density bounds.
-/
namespace FourColor.SourceMarkedSixDensity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (side : V → Prop) (outside : (G.induce {v | ¬ side v}).Connected)
  (many : 2 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (c : ℕ) (offset : c ≤ 4)
  (paid : c + (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 8)
  (budget : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + c +
    (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card)
  (root : V) (within : side root) (six : G.degree root = 6)
  (starSix : ∀ v, G.Adj root v → G.degree v = 6)

include sphere degrees outside many opposite offset paid budget within six starSix in
theorem colourable : G.Colorable 4 := by
  let p := Finset.univ.filter (fun v => side v ∧ G.degree v = 5)
  change c + p.card ≤ 8 at paid
  change 3 * Nat.card {v // side v} ≤
    Nat.card (G.induce {v | side v}).edgeSet + c + p.card at budget
  by_cases large : 7 ≤ Nat.card {v // side v}
  · rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees side outside
        large opposite with solved | sparse
    · exact solved
    · exact False.elim (by omega)
  have small : Nat.card {v // side v} ≤ 6 := by omega
  have contact := SourceRegionMarkedSix.degree_pentagon_budget G side root within six starSix
  change (G.induce {v | side v}).degree ⟨root,within⟩ + p.card + 1 ≤
    Nat.card {v // side v} at contact
  have escape : ∃ w, G.Adj root w ∧ ¬ side w := by
    by_contra absent
    have all : G.neighborSet root ⊆ {v | side v} := by
      intro v edge
      by_contra off
      exact absent ⟨v,edge,off⟩
    have equal := G.degree_induce_of_neighborSet_subset (v := ⟨root,within⟩) all
    have actual : (G.induce {v | side v}).degree ⟨root,within⟩ = 6 := equal.trans six
    omega
  obtain ⟨w,edge,away⟩ := escape
  let K := fun v => side v ∧ v ≠ root
  have outsideK := SourceRegionMarkedSix.exterior_connected G side root outside w edge away
  have vertices := SourceRegionMarkedSix.vertex_count side root within
  have edges := SourceRegionMarkedSix.edge_count G side root within
  have oppositeK : 4 ≤ Nat.card {v // ¬ K v} := by
    let embed : {v // ¬ side v} → {v // ¬ K v} := fun v =>
      ⟨v.val,fun member => v.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ K v} => v.val) same)
    exact (show 4 ≤ Nat.card {v // ¬ side v} from by omega).trans
      (Nat.card_le_card_of_injective embed injective)
  change Nat.card {v // K v} + 1 = Nat.card {v // side v} at vertices
  change Nat.card (G.induce {v | K v}).edgeSet +
    (G.induce {v | side v}).degree ⟨root,within⟩ =
      Nat.card (G.induce {v | side v}).edgeSet at edges
  by_cases largeK : 4 ≤ Nat.card {v // K v}
  · have sparse :=
      SourceRegionStrictDensity.bound rotation sphere degrees K outsideK largeK oppositeK
    exact False.elim (by omega)
  · let T := G.induce {v | K v}
    have edgeBound := T.card_edgeFinset_le_card_choose_two
    rw [SimpleGraph.edgeFinset_card] at edgeBound
    have kCount : Fintype.card ({v | K v} : Set V) = Nat.card {v // K v} := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.refl _)
    have eCount : Fintype.card T.edgeSet = Nat.card (G.induce {v | K v}).edgeSet := by
      rw [← Nat.card_eq_fintype_card]
    rw [kCount,eCount] at edgeBound
    interval_cases count : Nat.card {v // K v} <;>
      norm_num only [count,Nat.choose_two_right] at edgeBound <;> omega

end
end FourColor.SourceMarkedSixDensity
