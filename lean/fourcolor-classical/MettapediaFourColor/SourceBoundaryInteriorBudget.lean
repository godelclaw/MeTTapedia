import MettapediaFourColor.SourceBoundaryInteriorCurvature

/-!
# Exact source incidence bounds the strict interior edge deficit

The alternating frontier of twice the ear count has at least that many
edges. Subtracting it from the actual source account bounds the strict
interior deficit by its original pentagons and the ear count.
-/
namespace FourColor.SourceBoundaryInteriorBudget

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
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (side : V → Prop) (inside : (G.induce {v | side v}).Connected)
  (many : 2 ≤ Nat.card {v // side v}) (m : ℕ)
  (tight : Nat.card (G.induce {v | side v}).edgeSet + (2 * m + 3) =
    3 * Nat.card {v // side v})
  (frontier : (SourceRegionFrontier.boundary rotation side).card = 2 * m)
  (edges : 2 * m ≤ Nat.card
    (G.induce (SourceRegionFrontier.boundary rotation side : Set V)).edgeSet)
  (closed : ∀ v, SourceRegionFrontier.interior rotation side v →
    ∀ w, G.Adj v w → side w)

include degrees inside many tight frontier closed in
theorem exact_budget :
    3 * Nat.card {v // SourceRegionFrontier.interior rotation side v} + 3 +
      Nat.card (G.induce (SourceRegionFrontier.boundary rotation side : Set V)).edgeSet =
    Nat.card (G.induce {v | SourceRegionFrontier.interior rotation side v}).edgeSet +
      (Finset.univ.filter (fun v => SourceRegionFrontier.interior rotation side v ∧
        G.degree v = 5)).card + 4 * m := by
  let I := SourceRegionFrontier.interior rotation side
  let B := SourceRegionFrontier.boundary rotation side
  let p := Finset.univ.filter (fun v => I v ∧ G.degree v = 5)
  have partition := SourceRegionFrontier.vertex_partition rotation side
  change Nat.card {v // I v} + B.card = Nat.card {v // side v} at partition
  let : Nontrivial {v | side v} := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    change 1 < Nat.card {v // side v}
    omega)
  obtain ⟨a⟩ := inside.nonempty
  obtain ⟨b,edge⟩ := inside.preconnected.exists_adj_of_nontrivial a
  have incidence := NestedRegionIncidence.count G side I (fun _ member => member.1) closed
    ⟨a.val,b.val,a.property,b.property,edge⟩
  have equal : {v | side v ∧ ¬ I v} = (B : Set V) := by
    ext v
    constructor
    · rintro ⟨onSide,notInterior⟩
      by_contra absent
      exact notInterior ⟨onSide,absent⟩
    · intro member
      exact ⟨SourceRegionFrontier.boundary_inside rotation side v member,
        fun interior => interior.2 member⟩
  rw [equal] at incidence
  let selected := Finset.univ.filter I
  have terms (v : V) : G.degree v + (if G.degree v = 5 then 1 else 0) = 6 := by
    rcases degrees v with h | h <;> simp [h]
  have sum := Finset.sum_congr (s₁ := selected) rfl (fun v _ => terms v)
  rw [Finset.sum_add_distrib] at sum
  have pCount : (∑ v ∈ selected, if G.degree v = 5 then 1 else 0) = p.card := by
    simp [selected,p,Finset.filter_filter]
  have selectedCount : selected.card = Nat.card {v // I v} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,selected]
  rw [pCount] at sum
  simp only [Finset.sum_const,smul_eq_mul,selectedCount] at sum
  change (∑ v ∈ Finset.univ.filter I, G.degree v) + p.card = Nat.card {v // I v} * 6 at sum
  change B.card = 2*m at frontier
  change 3 * Nat.card {v // I v} + 3 + Nat.card (G.induce (B : Set V)).edgeSet =
    Nat.card (G.induce {v | I v}).edgeSet + p.card + 4*m
  omega

include degrees inside many tight frontier edges closed in
theorem budget : 3 * Nat.card {v // SourceRegionFrontier.interior rotation side v} + 3 ≤
    Nat.card (G.induce {v | SourceRegionFrontier.interior rotation side v}).edgeSet +
      (Finset.univ.filter (fun v => SourceRegionFrontier.interior rotation side v ∧
        G.degree v = 5)).card + 2 * m := by
  have account := exact_budget rotation degrees side inside many m tight frontier closed
  omega

end
end FourColor.SourceBoundaryInteriorBudget
