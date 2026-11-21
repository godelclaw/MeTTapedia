import MettapediaFourColor.SourceRegionSevenBoundary
import MettapediaFourColor.NestedRegionIncidence

/-!
# Exact source geometry supplies a reusable frontier-peeling budget

The literal frontier and original triangular faces supply the smaller
vertex region, its connected exterior, its inherited pentagons and its
edge-deficit budget. No colouring, marked star or successful repair is
an input to this geometric account.
-/
namespace FourColor.SourceFrontierPeeling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24RotationVertexCutProfile
open GoertzelV24CubicSmallBoundaryCycle NativeTriangularDual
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
  (b : ℕ)
  (many : 8 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + (b + 3) = 3 * Nat.card {v // side v})

local notation "F" => SourceRegionEuler.faces rotation side
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere

structure Frame : Prop where
  outside : (G.induce {v | ¬ SourceRegionFrontier.interior rotation side v}).Connected
  opposite : 7 ≤ Nat.card {v // ¬ SourceRegionFrontier.interior rotation side v}
  vertices : Nat.card {v // SourceRegionFrontier.interior rotation side v} +
    (SourceRegionFrontier.boundary rotation side).card = Nat.card {v // side v}
  boundary : (SourceRegionFrontier.boundary rotation side).card ≤ b
  pentagons : (Finset.univ.filter (fun v =>
    SourceRegionFrontier.interior rotation side v ∧ G.degree v = 5)).card ≤
      (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card
  budget : 3 * Nat.card {v // SourceRegionFrontier.interior rotation side v} + 3 ≤
    Nat.card (G.induce {v | SourceRegionFrontier.interior rotation side v}).edgeSet + b +
      (Finset.univ.filter (fun v =>
        SourceRegionFrontier.interior rotation side v ∧ G.degree v = 5)).card

include sphere degrees inside outside many opposite tight in
theorem supplied
    (width : (crossingEdgeFinset H (fun f => f ∈ F)).card = b)
    (covered : (vertexSetRegionEdges N F).card = Nat.card (G.induce {v | side v}).edgeSet) :
    Frame rotation side b := by
  let J := SourceRegionFrontier.interior rotation side
  let B := SourceRegionFrontier.boundary rotation side
  let p := Finset.univ.filter (fun v => J v ∧ G.degree v = 5)
  have boundary :=
    SourceFaceFrontier.vertices_card rotation sphere (NativeFiveSixDual.low degrees) F
  rw [width] at boundary
  change B.card ≤ b at boundary
  have boundaryEdges := SourceRegionFrontier.boundary_edges rotation sphere side
  rw [SourceFaceFrontier.exits_card rotation sphere (NativeFiveSixDual.low degrees),width]
    at boundaryEdges
  change b ≤ Nat.card (G.induce (B : Set V)).edgeSet at boundaryEdges
  have partition := SourceRegionFrontier.vertex_partition rotation side
  change Nat.card {v // J v} + B.card = Nat.card {v // side v} at partition
  have exterior := SourceRegionFrontier.exterior_connected rotation sphere side outside
  have other : 7 ≤ Nat.card {v // ¬ J v} := by
    let embed : {v // ¬ side v} → {v // ¬ J v} := fun v =>
      ⟨v.val,fun member => v.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ J v} => v.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  have pentagonSubset : p ⊆ Finset.univ.filter (fun v => side v ∧ G.degree v = 5) := by
    intro v member
    obtain ⟨within,five⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,within.1,five⟩
  have closed : ∀ v, J v → ∀ w, G.Adj v w → side w :=
    SourceRegionSevenBoundary.interior_closed rotation sphere side inside (by omega) covered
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
  refine ⟨exterior,other,partition,boundary,Finset.card_le_card pentagonSubset,?_⟩
  change 3 * Nat.card {v // J v} + 3 ≤ Nat.card (G.induce {v | J v}).edgeSet + b + p.card
  omega

end
end FourColor.SourceFrontierPeeling
