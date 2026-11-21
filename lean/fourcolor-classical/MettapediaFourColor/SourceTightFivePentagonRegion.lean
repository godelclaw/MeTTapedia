import MettapediaFourColor.SourceRegionInterior
import MettapediaFourColor.NestedRegionIncidence
import MettapediaFourColor.SourceConnectedExteriorDensity

/-!
# A tight region with at most five original pentagons

Peeling its six-edge frontier leaves a region with connected exterior.
If the input has at least thirteen vertices, that interior has at least
seven vertices and edge deficit at most eight. The actual cyclic-five
cut then colours the original source. Otherwise the input has at most
twelve vertices. Neither recursive colouring nor a configuration
certificate is an input.
-/
namespace FourColor.SourceTightFivePentagonRegion

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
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
  (tight : Nat.card (G.induce {v | side v}).edgeSet + 9 = 3 * Nat.card {v // side v})
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 5)

include sphere degrees inside outside opposite tight few in
theorem colourable_or_bound : G.Colorable 4 ∨ Nat.card {v // side v} ≤ 12 := by
  by_cases small : Nat.card {v // side v} ≤ 12
  · exact Or.inr small
  have many : 7 ≤ Nat.card {v // side v} := by omega
  let I := SourceRegionFrontier.interior rotation side
  let B := SourceRegionFrontier.boundary rotation side
  have partition := SourceRegionFrontier.vertex_partition rotation side
  change Nat.card {v // I v} + B.card = Nat.card {v // side v} at partition
  have boundary := SourceRegionInterior.boundary_count rotation sphere degrees side inside
    outside many opposite tight
  change B.card ≤ 6 at boundary
  have edges := SourceRegionInterior.boundary_edges rotation sphere degrees side inside
    outside many opposite tight
  change 6 ≤ Nat.card (G.induce (B : Set V)).edgeSet at edges
  have noEscape : ∀ v, I v → ∀ w, G.Adj v w → side w :=
    SourceRegionInterior.closed rotation sphere degrees side inside outside many opposite tight
  have connected := SourceRegionFrontier.exterior_connected rotation sphere side outside
  change (G.induce {v | ¬ I v}).Connected at connected
  have enough : 7 ≤ Nat.card {v // I v} := by omega
  have otherEnough : 7 ≤ Nat.card {v // ¬ I v} := by
    let encode : {v // ¬ side v} → {v // ¬ I v} := fun v =>
      ⟨v.val,fun member => v.property member.1⟩
    have injective : Function.Injective encode := by
      intro u v same
      exact Subtype.ext (congrArg (fun v : {v // ¬ I v} => v.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective encode injective)
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees I connected
      enough otherEnough with solved | sparse
  · exact Or.inl solved
  let : Nontrivial {v | side v} := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    change 1 < Nat.card {v // side v}
    omega)
  obtain ⟨root⟩ := inside.nonempty
  obtain ⟨next,adjacent⟩ := inside.preconnected.exists_adj_of_nontrivial root
  have incidence := NestedRegionIncidence.count G side I (fun _ member => member.1)
    noEscape ⟨root.val,next.val,root.property,next.property,adjacent⟩
  have boundaryEq : {v | side v ∧ ¬ I v} = (B : Set V) := by
    ext v
    constructor
    · rintro ⟨onSide,notInterior⟩
      by_contra absent
      exact notInterior ⟨onSide,absent⟩
    · intro member
      exact ⟨SourceRegionFrontier.boundary_inside rotation side v member,
        fun inside => inside.2 member⟩
  rw [boundaryEq] at incidence
  let selected := Finset.univ.filter I
  let pentagons := Finset.univ.filter (fun v => I v ∧ G.degree v = 5)
  have fewInner : pentagons.card ≤ 5 := by
    apply (Finset.card_le_card (show pentagons ⊆
      Finset.univ.filter (fun v => side v ∧ G.degree v = 5) from ?_)).trans few
    intro v member
    obtain ⟨onSide,five⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,onSide.1,five⟩
  have terms (v : V) : G.degree v + (if G.degree v = 5 then 1 else 0) = 6 := by
    rcases degrees v with equal | equal <;> simp [equal]
  have sum := Finset.sum_congr (s₁ := selected) rfl (fun v _ => terms v)
  rw [Finset.sum_add_distrib] at sum
  have fiveCount : (∑ v ∈ selected, if G.degree v = 5 then 1 else 0) = pentagons.card := by
    simp [selected,pentagons,Finset.filter_filter]
  have selectedCard : selected.card = Nat.card {v // I v} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,selected]
  rw [fiveCount] at sum
  simp only [Finset.sum_const,smul_eq_mul,selectedCard] at sum
  change (∑ v ∈ Finset.univ.filter I, G.degree v) + pentagons.card =
    Nat.card {v // I v} * 6 at sum
  exact False.elim (by omega)

end
end FourColor.SourceTightFivePentagonRegion
