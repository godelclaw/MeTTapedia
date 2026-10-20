import FourColor.Kempe
import Mathlib.Data.Fintype.Card

/-!
# Euler balance forces a faithful vertex quotient

A connected plain map carries vertex labels constant on its node orbits.
Assume every intended label occurs and the intended labels plus the face
cycles are at least the edge cycles plus two. The Euler
inequality leaves no room for a label to split into multiple node orbits.
The label interpretation is therefore faithful, and the map is planar.

Connectedness and the disk balance must be proved for each construction;
neither is inferred from the mere connectedness of a collapsed region.
-/

namespace FourColor.EulerFaithfulQuotient

open Equiv Equiv.Perm

noncomputable section

variable {D W : Type*} (H : Hypermap D) (label : D → W)
  (constant : ∀ d, label (H.node d) = label d)

def nodeLabel : Quotient (SameCycle.setoid H.node) → W :=
  Quotient.lift label (fun _ _ related => congr_of_sameCycle constant related)

include constant in
theorem nodeLabel_surjective (onto : Function.Surjective label) :
    Function.Surjective (nodeLabel H label constant) := by
  intro w
  obtain ⟨d, hd⟩ := onto w
  exact ⟨Quotient.mk _ d, hd⟩

include constant in
/-- The geometric lower bound and actual connectedness close both
planarity and the converse vertex-label interpretation. Equality of the
edge/face count is a conclusion rather than a required input. -/
theorem planar_and_faithful_of_lower [Finite D] [Finite W]
    (plain : H.Plain) (connected : H.Connected) (onto : Function.Surjective label)
    (disk_balance : cycleCount H.edge + 2 ≤ Nat.card W + cycleCount H.face) :
    H.Planar ∧ ∀ x y : D, H.CNode x y ↔ label x = label y := by
  classical
  let : Fintype D := Fintype.ofFinite _
  let : Fintype W := Fintype.ofFinite _
  let : Fintype (Quotient (SameCycle.setoid H.node)) := Fintype.ofFinite _
  have surjective := nodeLabel_surjective H label constant onto
  have lower : Nat.card W ≤ cycleCount H.node := by
    rw [cycleCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective (nodeLabel H label constant) surjective
  have inequality := H.eulerRhs_le_eulerLhs
  have edge_count := plain.card_eq
  have components : H.compCount = 1 := connected
  simp only [Hypermap.EulerRhs, Hypermap.EulerLhs, components] at inequality
  have nodes : cycleCount H.node = Nat.card W := by omega
  have balanced : H.EulerLhs = H.EulerRhs := by
    simp only [Hypermap.EulerLhs, Hypermap.EulerRhs, components]
    omega
  have planar : H.Planar := by
    have genus := H.two_mul_genus
    rw [balanced, Nat.sub_self] at genus
    change H.genus = 0
    omega
  have card_eq : Fintype.card (Quotient (SameCycle.setoid H.node)) = Fintype.card W := by
    simpa only [cycleCount, Nat.card_eq_fintype_card] using nodes
  have bijective := (Fintype.bijective_iff_surjective_and_card
    (nodeLabel H label constant)).mpr ⟨surjective, card_eq⟩
  refine ⟨planar, fun x y => ⟨fun h => congr_of_sameCycle constant h, fun eq => ?_⟩⟩
  apply Quotient.exact (s := SameCycle.setoid H.node)
  exact bijective.injective (show nodeLabel H label constant (Quotient.mk _ x) =
    nodeLabel H label constant (Quotient.mk _ y) from eq)

include constant in
/-- Exact disk balance is a sufficient special case of the one-sided law. -/
theorem planar_and_faithful [Finite D] [Finite W]
    (plain : H.Plain) (connected : H.Connected) (onto : Function.Surjective label)
    (disk_balance : Nat.card W + cycleCount H.face = cycleCount H.edge + 2) :
    H.Planar ∧ ∀ x y : D, H.CNode x y ↔ label x = label y :=
  planar_and_faithful_of_lower H label constant plain connected onto disk_balance.symm.le

end
end FourColor.EulerFaithfulQuotient
