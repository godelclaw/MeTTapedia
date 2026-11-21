import MettapediaFourColor.MatchedWheelOwnedFrees

/-! Disjoint pentagon pairs supply exactly two removed odd petals per pair. -/
namespace FourColor.MatchedWheelOddPetals

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open MatchedWheelCollisionBudget MatchedWheelOddBudget
open EvenWheelBoundaryReading (Index)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite]
  (rotation : Data G) {n : ℕ} (d : G.Dart)
  (geometry : LocalWheelDomain.Data rotation d.fst)
  (degree : G.degree d.fst = n + 5) (pairs : Finset (Index n))
  (profile : ∀ i : Index n, G.degree (EvenWheelAttachmentReading.petal rotation d i) =
    if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)
  (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (even : Even (n + 5))

local notation "P" =>
  LocalMatchedWheel.occurrence rotation d geometry degree pairs profile even disjoint

def shifted : Finset (Index n) := pairs.image (fun i => i + 1)
def covered : Finset (Index n) := pairs ∪ shifted pairs

theorem shifted_mem (i : Index n) : i ∈ shifted pairs ↔ i - 1 ∈ pairs := by
  constructor
  · rintro member
    obtain ⟨j,marked,same⟩ := Finset.mem_image.mp member
    rwa [← same,add_sub_cancel_right]
  · intro marked
    exact Finset.mem_image.mpr ⟨i - 1,marked,sub_add_cancel i 1⟩

include disjoint in
theorem covered_count : (covered pairs).card = 2 * pairs.card := by
  have separate : Disjoint pairs (shifted pairs) := by
    apply Finset.disjoint_left.mpr
    intro i first second
    have previous := (shifted_mem pairs i).mp second
    exact disjoint (i - 1) previous (by simpa only [sub_add_cancel] using first)
  rw [covered,Finset.card_union_of_disjoint separate,shifted,
    Finset.card_image_of_injective _ (fun _ _ same => add_right_cancel same)]
  omega

omit [DecidableEq V] in
include profile disjoint in
theorem cluster_credit : 2 * pairs.card ≤ (clusterOdd P).card := by
  classical
  have subset : (covered pairs).image (P).petal ⊆ clusterOdd P := by
    intro v member
    obtain ⟨i,covered,rfl⟩ := Finset.mem_image.mp member
    have condition : i ∈ pairs ∨ i - 1 ∈ pairs := by
      rcases Finset.mem_union.mp covered with first | second
      · exact Or.inl first
      · exact Or.inr ((shifted_mem pairs i).mp second)
    have five : G.degree ((P).petal i) = 5 := by
      change G.degree (EvenWheelAttachmentReading.petal rotation d i) = 5
      rw [profile,ite_eq_left condition]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [five]; decide⟩,
        (P).petal_mem_cluster i⟩
  have count := Finset.card_le_card subset
  rw [Finset.card_image_of_injective _ (P).petal_injective,
    covered_count pairs disjoint] at count
  exact count

end
end FourColor.MatchedWheelOddPetals
