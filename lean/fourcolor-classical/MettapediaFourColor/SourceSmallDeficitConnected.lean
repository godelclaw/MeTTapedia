import MettapediaFourColor.SourceRegionComponentSlack
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# A source region with deficit at most nine is connected

At least five selected vertices and the edge budget supply a vertex of
induced degree at least three. Its component has at least four vertices
and deficit at least seven. Any second component contributes at least
three more, contradicting the total budget of nine.
-/
namespace FourColor.SourceSmallDeficitConnected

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
  (many : 5 ≤ Nat.card {v // side v}) (opposite : 4 ≤ Nat.card {v // ¬ side v})
  (budget : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + 9)

include sphere degrees outside many opposite budget in
theorem connected : (G.induce {v | side v}).Connected := by
  let H := G.induce {v | side v}
  have high : ∃ v, 3 ≤ H.degree v := by
    by_contra absent
    push Not at absent
    have low (v) : H.degree v ≤ 2 := by have bound := absent v; omega
    have terms := Finset.sum_le_sum (s := Finset.univ)
      (fun v _ => low v)
    have sum := H.sum_degrees_eq_twice_card_edges
    rw [SimpleGraph.edgeFinset_card] at sum
    have vertices : Fintype.card ({v | side v} : Set V) = Nat.card {v // side v} := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.refl _)
    have edges : Fintype.card H.edgeSet = Nat.card (G.induce {v | side v}).edgeSet := by
      rw [← Nat.card_eq_fintype_card]
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,vertices] at terms
    rw [edges] at sum
    omega
  obtain ⟨r,degree⟩ := high
  let C := SourceTightRegionComponent.component G side r.val r.property
  have root : C r.val := SourceTightRegionComponent.root_member G side r.val r.property
  have neighbours (v : H.neighborSet r) : C v.val.val := by
    exact SourceTightRegionComponent.closed G side r.val r.property r.val v.val.val root
      v.val.property v.property
  let embed : Option (H.neighborSet r) → {v // C v} := fun x => match x with
    | none => ⟨r.val,root⟩
    | some v => ⟨v.val.val,neighbours v⟩
  have injective : Function.Injective embed := by
    intro a b same
    have raw := congrArg (fun v : {v // C v} => v.val) same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some v =>
        change r.val = v.val.val at raw
        exact (v.property.ne raw).elim
    | some u =>
      cases b with
      | none =>
        change u.val.val = r.val at raw
        exact (u.property.ne raw.symm).elim
      | some v => exact congrArg some (Subtype.ext (Subtype.ext raw))
  have count := Nat.card_le_card_of_injective embed injective
  simp only [Nat.card_eq_fintype_card,Fintype.card_option,SimpleGraph.card_neighborSet_eq_degree]
    at count
  have componentMany : 4 ≤ Nat.card {v // C v} := by
    rw [Nat.card_eq_fintype_card]
    omega
  have outsideC := SourceTightRegionComponent.outside_connected G side r.val r.property
    sphere.connected outside
  have otherC : 4 ≤ Nat.card {v // ¬ C v} := by
    let embed : {v // ¬ side v} → {v // ¬ C v} := fun v =>
      ⟨v.val,fun member => v.property member.choose⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ C v} => v.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  have sparse := SourceRegionStrictDensity.bound rotation sphere degrees C outsideC
    componentMany otherC
  by_cases all : ∀ v, side v → C v
  · have same : side = C := funext fun v => propext ⟨all v,fun member => member.choose⟩
    rw [same]
    exact SourceTightRegionComponent.connected G side r.val r.property
  let rest := fun v => side v ∧ ¬ C v
  have nonempty : Nonempty {v // rest v} := by
    push Not at all
    obtain ⟨v,member,off⟩ := all
    exact ⟨⟨v,member,off⟩⟩
  have restOutside := SourceRegionComponentSlack.rest_exterior_connected G side r.val r.property
    sphere.connected outside
  have otherRest : 4 ≤ Nat.card {v // ¬ rest v} := by
    let embed : {v // ¬ side v} → {v // ¬ rest v} := fun v =>
      ⟨v.val,fun member => v.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun v : {v // ¬ rest v} => v.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  have restSparse := SourceRegionComponentSlack.positive_deficit G rotation sphere degrees rest
    restOutside nonempty otherRest
  have vertices := SourceTightRegionComponent.vertex_partition G side r.val r.property
  have edges := SourceTightRegionComponent.edge_partition G side r.val r.property
  change Nat.card {v // C v} + Nat.card {v // rest v} = Nat.card {v // side v} at vertices
  change Nat.card (G.induce {v | C v}).edgeSet + Nat.card (G.induce {v | rest v}).edgeSet =
    Nat.card (G.induce {v | side v}).edgeSet at edges
  exact False.elim (by omega)

end
end FourColor.SourceSmallDeficitConnected
