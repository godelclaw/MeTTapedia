import MettapediaFourColor.SourceMarkedSixDensity
import MettapediaFourColor.SourceRegionSevenBoundary
import MettapediaFourColor.SourceRegionInterior
import MettapediaFourColor.NestedRegionIncidence

/-!
# A shared marked-star argument for six- and seven-edge source frontiers

The same peeling account handles a tight nine-deficit region with at
most five pentagons and a tight ten-deficit region with at most four.
The complete all-six star keeps its hub inside the peeled region. The
marked-vertex density law then reconstructs a complete source colouring.
-/
namespace FourColor.SourceFlatStarRegion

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
  (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (root : V) (within : side root) (six : G.degree root = 6)
  (starInside : ∀ v, G.Adj root v → side v)
  (starSix : ∀ v, G.Adj root v → G.degree v = 6)

include sphere degrees inside outside opposite within six starInside starSix in
theorem peel (b : ℕ) (low : 3 ≤ b) (high : b ≤ 7)
    (many : b + 2 ≤ Nat.card {v // side v})
    (tight : Nat.card (G.induce {v | side v}).edgeSet + (b + 3) =
      3 * Nat.card {v // side v})
    (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card + b ≤ 11)
    (boundary : (SourceRegionFrontier.boundary rotation side).card ≤ b)
    (edges : b ≤ Nat.card
      (G.induce (SourceRegionFrontier.boundary rotation side : Set V)).edgeSet)
    (closed : ∀ v, SourceRegionFrontier.interior rotation side v →
      ∀ w, G.Adj v w → side w) : G.Colorable 4 := by
  let J := SourceRegionFrontier.interior rotation side
  let B := SourceRegionFrontier.boundary rotation side
  let p := Finset.univ.filter (fun v => J v ∧ G.degree v = 5)
  change B.card ≤ b at boundary
  change b ≤ Nat.card (G.induce (B : Set V)).edgeSet at edges
  have partition := SourceRegionFrontier.vertex_partition rotation side
  change Nat.card {v // J v} + B.card = Nat.card {v // side v} at partition
  have lower : 2 ≤ Nat.card {v // J v} := by omega
  have exterior := SourceRegionFrontier.exterior_connected rotation sphere side outside
  have other : 7 ≤ Nat.card {v // ¬ J v} := by
    let embed : {v // ¬ side v} → {v // ¬ J v} := fun v =>
      ⟨v.val,fun member => v.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ J v} => v.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  have countPentagons : p.card + b ≤ 11 := by
    have subset : p ⊆ Finset.univ.filter (fun v => side v ∧ G.degree v = 5) := by
      intro v member
      obtain ⟨within,five⟩ := (Finset.mem_filter.mp member).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,within.1,five⟩
    have bound := Finset.card_le_card subset
    omega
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
  obtain ⟨next,edge⟩ := inside.preconnected.exists_adj_of_nontrivial a
  have incidence := NestedRegionIncidence.count G side J (fun _ member => member.1) closed
    ⟨a.val,next.val,a.property,next.property,edge⟩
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
  have budget : 3 * Nat.card {v // J v} ≤
      Nat.card (G.induce {v | J v}).edgeSet + (b - 3) + p.card := by omega
  have atRoot : J root := by
    refine ⟨within,?_⟩
    intro member
    obtain ⟨w,off,edge⟩ :=
      SourceRegionFrontier.boundary_near_outside rotation sphere side root member
    exact off (starInside w edge)
  have paid : b - 3 + p.card ≤ 8 := by omega
  exact SourceMarkedSixDensity.colourable rotation sphere degrees J exterior lower other (b - 3)
    (by omega) paid budget root atRoot six starSix

include sphere degrees inside outside opposite within six starInside starSix in
theorem at_nine (many : 8 ≤ Nat.card {v // side v})
    (tight : Nat.card (G.induce {v | side v}).edgeSet + 9 = 3 * Nat.card {v // side v})
    (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 5) :
    G.Colorable 4 := by
  exact peel rotation sphere degrees side inside outside opposite root within six starInside
    starSix 6 (by decide) (by decide) many tight (by omega)
    (SourceRegionInterior.boundary_count rotation sphere degrees side inside outside
      (by omega) opposite tight)
    (SourceRegionInterior.boundary_edges rotation sphere degrees side inside outside
      (by omega) opposite tight)
    (SourceRegionInterior.closed rotation sphere degrees side inside outside
      (by omega) opposite tight)

include sphere degrees inside outside opposite within six starInside starSix in
theorem at_ten (many : 9 ≤ Nat.card {v // side v})
    (tight : Nat.card (G.induce {v | side v}).edgeSet + 10 = 3 * Nat.card {v // side v})
    (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 4) :
    G.Colorable 4 := by
  rcases SourceRegionSevenBoundary.colourable_or_count rotation sphere degrees side inside outside
      (by omega) opposite tight with solved | ⟨width,covered⟩
  · exact solved
  have boundary := SourceRegionSevenBoundary.boundary_bounds rotation sphere degrees side width
  exact peel rotation sphere degrees side inside outside opposite root within six starInside
    starSix 7 (by decide) (by decide) many tight (by omega) boundary.1 boundary.2
    (SourceRegionSevenBoundary.interior_closed rotation sphere side inside (by omega) covered)

end
end FourColor.SourceFlatStarRegion
