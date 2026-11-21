import MettapediaFourColor.SourceRegionSevenBoundary
import MettapediaFourColor.SourceRegionMarkedSix
import MettapediaFourColor.NestedRegionIncidence

/-!
# A flat six-star behind a ten-deficit, three-pentagon source frontier

Peeling the seven-edge frontier leaves a region of deficit at most seven.
Large interiors colour the source by cyclic-five connectivity. In a small
interior, the marked six-valent vertex is disjoint from every pentagon.
Removing it contradicts either strict source density or the elementary
edge bound for a graph with at most three vertices.
-/
namespace FourColor.SourceThreePentagonFlatStar

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness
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
  (side : V → Prop) (inside : (G.induce {v | side v}).Connected)
  (outside : (G.induce {v | ¬ side v}).Connected)
  (many : 10 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + 10 = 3 * Nat.card {v // side v})
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 3)
  (root : V) (within : side root) (six : G.degree root = 6)
  (starInside : ∀ v, G.Adj root v → side v)
  (starSix : ∀ v, G.Adj root v → G.degree v = 6)

include sphere degrees inside outside many opposite tight few within six starInside starSix in
theorem colourable : G.Colorable 4 := by
  rcases SourceRegionSevenBoundary.colourable_or_count rotation sphere degrees side inside outside
      (by omega) opposite tight with solved | ⟨width,covered⟩
  · exact solved
  let J := SourceRegionFrontier.interior rotation side
  let B := SourceRegionFrontier.boundary rotation side
  let p := Finset.univ.filter (fun v => J v ∧ G.degree v = 5)
  have boundary := SourceRegionSevenBoundary.boundary_bounds rotation sphere degrees side width
  change B.card ≤ 7 ∧ 7 ≤ Nat.card (G.induce (B : Set V)).edgeSet at boundary
  have partition := SourceRegionFrontier.vertex_partition rotation side
  change Nat.card {v // J v} + B.card = Nat.card {v // side v} at partition
  have lower : 3 ≤ Nat.card {v // J v} := by omega
  have closed : ∀ v, J v → ∀ w, G.Adj v w → side w :=
    SourceRegionSevenBoundary.interior_closed rotation sphere side inside (by omega) covered
  have exterior := SourceRegionFrontier.exterior_connected rotation sphere side outside
  have other : 7 ≤ Nat.card {v // ¬ J v} := by
    let embed : {v // ¬ side v} → {v // ¬ J v} := fun v =>
      ⟨v.val,fun member => v.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ J v} => v.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  have countPentagons : p.card ≤ 3 := by
    apply (Finset.card_le_card (show p ⊆
      Finset.univ.filter (fun v => side v ∧ G.degree v = 5) from ?_)).trans few
    intro v member
    obtain ⟨inside,five⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside.1,five⟩
  let selected := Finset.univ.filter J
  have terms (v : V) : G.degree v + (if G.degree v = 5 then 1 else 0) = 6 := by
    rcases degrees v with h | h <;> simp [h]
  have sum := Finset.sum_congr (s₁ := selected) rfl (fun v _ => terms v)
  rw [Finset.sum_add_distrib] at sum
  have pentagonCount : (∑ v ∈ selected, if G.degree v = 5 then 1 else 0) = p.card := by
    simp [selected,p,Finset.filter_filter]
  have selectedCard : selected.card = Nat.card {v // J v} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,selected]
  rw [pentagonCount] at sum
  simp only [Finset.sum_const,smul_eq_mul,selectedCard] at sum
  change (∑ v ∈ Finset.univ.filter J, G.degree v) + p.card = Nat.card {v // J v} * 6 at sum
  let : Nontrivial {v | side v} := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    change 1 < Nat.card {v // side v}
    omega)
  obtain ⟨a⟩ := inside.nonempty
  obtain ⟨b,edge⟩ := inside.preconnected.exists_adj_of_nontrivial a
  have incidence := NestedRegionIncidence.count G side J (fun _ member => member.1) closed
    ⟨a.val,b.val,a.property,b.property,edge⟩
  have boundaryEq : {v | side v ∧ ¬ J v} = (B : Set V) := by
    ext v
    constructor
    · rintro ⟨onSide,notInterior⟩
      by_contra absent
      exact notInterior ⟨onSide,absent⟩
    · intro member
      exact ⟨SourceRegionFrontier.boundary_inside rotation side v member,
        fun interior => interior.2 member⟩
  rw [boundaryEq] at incidence
  have budget : 3 * Nat.card {v // J v} ≤ Nat.card (G.induce {v | J v}).edgeSet + 4 + p.card := by
    omega
  by_cases large : 7 ≤ Nat.card {v // J v}
  · rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees J exterior
        large other with solved | sparse
    · exact solved
    · exact False.elim (by omega)
  have small : Nat.card {v // J v} ≤ 6 := by omega
  have atRoot : J root := by
    refine ⟨within,?_⟩
    intro member
    obtain ⟨w,off,edge⟩ :=
      SourceRegionFrontier.boundary_near_outside rotation sphere side root member
    exact off (starInside w edge)
  have contact := SourceRegionMarkedSix.degree_pentagon_budget G J root atRoot six starSix
  have escape : ∃ w, G.Adj root w ∧ ¬ J w := by
    by_contra absent
    have all : G.neighborSet root ⊆ {v | J v} := by
      intro v edge
      by_contra off
      exact absent ⟨v,edge,off⟩
    have equal := G.degree_induce_of_neighborSet_subset (v := ⟨root,atRoot⟩) all
    have actual : (G.induce {v | J v}).degree ⟨root,atRoot⟩ = 6 := by
      exact equal.trans six
    change (G.induce {v | J v}).degree ⟨root,atRoot⟩ + p.card + 1 ≤
      Nat.card {v // J v} at contact
    omega
  obtain ⟨w,edge,away⟩ := escape
  let K := fun v => J v ∧ v ≠ root
  have outsideK := SourceRegionMarkedSix.exterior_connected G J root exterior w edge away
  have vertices := SourceRegionMarkedSix.vertex_count J root atRoot
  have edges := SourceRegionMarkedSix.edge_count G J root atRoot
  have oppositeK : 4 ≤ Nat.card {v // ¬ K v} := by
    let embed : {v // ¬ J v} → {v // ¬ K v} := fun v =>
      ⟨v.val,fun member => v.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ K v} => v.val) same)
    exact (show 4 ≤ Nat.card {v // ¬ J v} from by omega).trans
      (Nat.card_le_card_of_injective embed injective)
  change (G.induce {v | J v}).degree ⟨root,atRoot⟩ + p.card + 1 ≤
    Nat.card {v // J v} at contact
  by_cases largeK : 4 ≤ Nat.card {v // K v}
  · have sparse :=
      SourceRegionStrictDensity.bound rotation sphere degrees K outsideK largeK oppositeK
    change Nat.card {v // K v} + 1 = Nat.card {v // J v} at vertices
    change Nat.card (G.induce {v | K v}).edgeSet + (G.induce {v | J v}).degree ⟨root,atRoot⟩ =
      Nat.card (G.induce {v | J v}).edgeSet at edges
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
    change Nat.card {v // K v} + 1 = Nat.card {v // J v} at vertices
    change Nat.card (G.induce {v | K v}).edgeSet + (G.induce {v | J v}).degree ⟨root,atRoot⟩ =
      Nat.card (G.induce {v | J v}).edgeSet at edges
    interval_cases count : Nat.card {v // K v} <;>
      norm_num only [count,Nat.choose_two_right] at edgeBound <;> omega

end
end FourColor.SourceThreePentagonFlatStar
