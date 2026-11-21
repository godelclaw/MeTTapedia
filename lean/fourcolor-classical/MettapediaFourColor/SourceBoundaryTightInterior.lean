import MettapediaFourColor.SourceBoundaryInteriorCurvature

/-!
# Equality in the source frontier budget forces a tight interior

At most twelve units of interior pentagons and alternating frontier
length leave no slack in the connected-exterior density bound. Either
the original source is already coloured, or its strict interior has
exact edge deficit nine.
-/
namespace FourColor.SourceBoundaryTightInterior

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (side : X → Prop) (inside : (G.induce {x | side x}).Connected)
  (outside : (G.induce {x | ¬ side x}).Connected)
  (opposite : 7 ≤ Nat.card {x // ¬ side x}) (m : ℕ)
  (tight : Nat.card (G.induce {x | side x}).edgeSet + (2 * m + 3) =
    3 * Nat.card {x // side x})
  (frontier : (SourceRegionFrontier.boundary rotation side).card = 2 * m)
  (edges : 2 * m ≤ Nat.card
    (G.induce (SourceRegionFrontier.boundary rotation side : Set X)).edgeSet)
  (closed : ∀ x, SourceRegionFrontier.interior rotation side x →
    ∀ y, G.Adj x y → side y)
  (large : 7 ≤ Nat.card {x // SourceRegionFrontier.interior rotation side x})
  (paid : (Finset.univ.filter (fun x =>
    SourceRegionFrontier.interior rotation side x ∧ G.degree x = 5)).card + 2 * m ≤ 12)

include sphere degrees inside outside opposite tight frontier edges closed large paid in
theorem colourable_or_tight : G.Colorable 4 ∨
    Nat.card (G.induce {x | SourceRegionFrontier.interior rotation side x}).edgeSet + 9 =
      3 * Nat.card {x // SourceRegionFrontier.interior rotation side x} := by
  let I := SourceRegionFrontier.interior rotation side
  let B := SourceRegionFrontier.boundary rotation side
  have partition := SourceRegionFrontier.vertex_partition rotation side
  change Nat.card {x // I x} + B.card = Nat.card {x // side x} at partition
  have exterior := SourceRegionFrontier.exterior_connected rotation sphere side outside
  have otherEnough : 7 ≤ Nat.card {x // ¬ I x} := by
    let embed : {x // ¬ side x} → {x // ¬ I x} := fun x =>
      ⟨x.val,fun member => x.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun x : {x // ¬ I x} => x.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees I
      exterior large otherEnough with solved | density
  · exact Or.inl solved
  let : Nontrivial {x | side x} := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    change 1 < Nat.card {x // side x}
    omega)
  obtain ⟨root⟩ := inside.nonempty
  obtain ⟨next,adjacent⟩ := inside.preconnected.exists_adj_of_nontrivial root
  have incidence := NestedRegionIncidence.count G side I (fun _ member => member.1)
    closed ⟨root.val,next.val,root.property,next.property,adjacent⟩
  have boundaryEq : {x | side x ∧ ¬ I x} = (B : Set X) := by
    ext x
    constructor
    · rintro ⟨onSide,notInterior⟩
      by_contra absent
      exact notInterior ⟨onSide,absent⟩
    · intro member
      exact ⟨SourceRegionFrontier.boundary_inside rotation side x member,
        fun inside => inside.2 member⟩
  rw [boundaryEq] at incidence
  let selected := Finset.univ.filter I
  let pentagons := Finset.univ.filter (fun x => I x ∧ G.degree x = 5)
  have terms (x : X) : G.degree x + (if G.degree x = 5 then 1 else 0) = 6 := by
    rcases degrees x with equal | equal <;> simp [equal]
  have sum := Finset.sum_congr (s₁ := selected) rfl (fun x _ => terms x)
  rw [Finset.sum_add_distrib] at sum
  have fiveCount : (∑ x ∈ selected, if G.degree x = 5 then 1 else 0) = pentagons.card := by
    simp [selected,pentagons,Finset.filter_filter]
  have selectedCard : selected.card = Nat.card {x // I x} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,selected]
  rw [fiveCount] at sum
  simp only [Finset.sum_const,smul_eq_mul,selectedCard] at sum
  change (∑ x ∈ Finset.univ.filter I, G.degree x) + pentagons.card =
    Nat.card {x // I x} * 6 at sum
  apply Or.inr
  change Nat.card (G.induce {x | I x}).edgeSet + 9 = 3 * Nat.card {x // I x}
  change B.card = 2*m at frontier
  change 2*m ≤ Nat.card (G.induce (B : Set X)).edgeSet at edges
  change pentagons.card + 2*m ≤ 12 at paid
  omega

end
end FourColor.SourceBoundaryTightInterior
