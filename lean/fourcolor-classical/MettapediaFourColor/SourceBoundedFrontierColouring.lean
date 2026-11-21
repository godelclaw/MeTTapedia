import MettapediaFourColor.SourceSmallDeficitConnected
import MettapediaFourColor.SourceTightFivePentagonRegion
import MettapediaFourColor.SourceRegionSevenBoundary

/-!
# Bounded source frontiers reconstruct complete original colourings

Peeling an actual frontier leaves at least thirteen vertices with
connected exterior. Its width together with the pentagon budget bounds
the inner edge deficit by nine. A denser interior already colours the
source; equality gives a connected region contradicting the twelve-vertex
bound. This covers widths seven and eight through one argument and does
not require a marked star to survive the peel.
-/
namespace FourColor.SourceBoundedFrontierColouring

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
  (many : b + 13 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + (b + 3) = 3 * Nat.card {v // side v})
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 5)
  (paid : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card + b ≤ 12)

local notation "F" => SourceRegionEuler.faces rotation side
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere

include sphere degrees inside outside many opposite tight few paid in
theorem colourable
    (width : (crossingEdgeFinset H (fun f => f ∈ F)).card = b)
    (covered : (vertexSetRegionEdges N F).card = Nat.card (G.induce {v | side v}).edgeSet) :
    G.Colorable 4 := by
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
  have lower : 13 ≤ Nat.card {v // J v} := by omega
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
  have countPentagons : p.card ≤ 5 := (Finset.card_le_card pentagonSubset).trans few
  have countPaid : p.card + b ≤ 12 := by
    have bound := Finset.card_le_card pentagonSubset
    omega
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
  have budget : 3 * Nat.card {v // J v} ≤
      Nat.card (G.induce {v | J v}).edgeSet + 9 := by omega
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees J exterior
      (by omega) other with solved | sparse
  · exact solved
  have innerTight : Nat.card (G.induce {v | J v}).edgeSet + 9 =
      3 * Nat.card {v // J v} := by omega
  have connected := SourceSmallDeficitConnected.connected rotation sphere degrees J exterior
    (by omega) (by omega) budget
  rcases SourceTightFivePentagonRegion.colourable_or_bound rotation sphere degrees J connected
      exterior other innerTight (by change p.card ≤ 5; omega) with solved | small
  · exact solved
  · exact False.elim (by omega)

end
end FourColor.SourceBoundedFrontierColouring
