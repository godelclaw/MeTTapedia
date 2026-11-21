import MettapediaFourColor.LocalMatchedWheel
import MettapediaFourColor.MatchedWheelCollisionBudget

/-!
# Actual owned boundary positions charge shared free ports once

A marked pentagon pair has one shared free vertex. Every unmarked
free vertex owns its actual petal boundary position. Boundary injectivity
therefore forces every two-sided lost-incidence overlap onto a marked
pair. The total parity cost is bounded by the number of pairs, rather
than by all free vertices.
-/
namespace FourColor.MatchedWheelOwnedFrees

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap
open EvenWheelBoundaryReading (Index Port)
open MatchedWheelDigonUnion MatchedWheelCollisionBudget

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Finite V]
  {G : SimpleGraph V} [G.LocallyFinite]
  (rotation : Data G) {n : ℕ} (d : G.Dart)
  (geometry : LocalWheelDomain.Data rotation d.fst)
  (degree : G.degree d.fst = n + 5) (pairs : Finset (Index n))
  (profile : ∀ i : Index n, G.degree (EvenWheelAttachmentReading.petal rotation d i) =
    if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)
  (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)

def owner (i : Index n) : Index n := if i ∈ pairs then i + 1 else i

include profile disjoint in
theorem owned (i : Index n) : ∃ p : Port rotation d (n := n),
    p.1 = owner pairs i ∧
      EvenWheelBoundaryReading.boundary rotation d geometry.cyclic degree geometry.triangular p =
        EvenWheelAttachmentReading.free rotation d geometry.cyclic degree
          geometry.triangular pairs i := by
  by_cases current : i ∈ pairs
  · have previous : i - 1 ∉ pairs := by
      intro member
      exact disjoint (i - 1) member (by simpa only [sub_add_cancel] using current)
    have five : G.degree (EvenWheelAttachmentReading.petal rotation d i) = 5 := by
      rw [profile,ite_eq_left (Or.inl current)]
    refine ⟨WheelHatReading.port rotation d
      (EvenWheelAttachmentReading.room rotation d pairs profile) i,?_,?_⟩
    · simp only [WheelHatReading.port,owner,ite_eq_left current]
    · change EvenWheelAttachmentReading.hat rotation d geometry.cyclic degree
        geometry.triangular pairs profile i = _
      simpa only [EvenWheelAttachmentReading.free,ite_eq_right previous,five] using
        (EvenWheelAttachmentReading.after rotation d geometry.cyclic degree
          geometry.triangular pairs profile i).symm
  · by_cases previous : i - 1 ∈ pairs
    · refine ⟨WheelHatReading.port rotation d
        (EvenWheelAttachmentReading.room rotation d pairs profile) (i - 1),?_,?_⟩
      · simp only [WheelHatReading.port,owner,ite_eq_right current,sub_add_cancel]
      · change EvenWheelAttachmentReading.hat rotation d geometry.cyclic degree
          geometry.triangular pairs profile (i - 1) = _
        simpa only [EvenWheelAttachmentReading.free,ite_eq_left previous] using
          EvenWheelAttachmentReading.before rotation d geometry.cyclic degree
            geometry.triangular pairs profile i
    · have six : G.degree (EvenWheelAttachmentReading.petal rotation d i) = 6 := by
        rw [profile,ite_eq_right (not_or.mpr ⟨current,previous⟩)]
      refine ⟨⟨i,⟨⟨4,by
        change 4 < G.degree (EvenWheelAttachmentReading.petal rotation d i)
        omega⟩,(show 3 ≤ 4 by omega),?_⟩⟩,?_,?_⟩
      · change 4 + 1 < G.degree (EvenWheelAttachmentReading.petal rotation d i)
        omega
      · simp only [owner,ite_eq_right current]
      · simp only [EvenWheelBoundaryReading.boundary,WheelNeighborhood.neighbor,
          EvenWheelAttachmentReading.free,ite_eq_right previous,EvenWheelAttachmentReading.point]

include profile disjoint in
theorem unmarked_injective {i j : Index n} (first : i ∉ pairs) (second : j ∉ pairs)
    (same : EvenWheelAttachmentReading.free rotation d geometry.cyclic degree
      geometry.triangular pairs i = EvenWheelAttachmentReading.free rotation d
        geometry.cyclic degree geometry.triangular pairs j) : i = j := by
  obtain ⟨p,pi,pvalue⟩ := owned rotation d geometry degree pairs profile disjoint i
  obtain ⟨q,qj,qvalue⟩ := owned rotation d geometry degree pairs profile disjoint j
  have ports := EvenWheelBoundaryReading.boundary_injective rotation d geometry.cyclic
    degree geometry.triangular geometry.triangle_facial geometry.four_cycle_chord
    (pvalue.trans (same.trans qvalue.symm))
  have owners := pi.symm.trans ((congrArg Sigma.fst ports).trans qj)
  simpa only [owner,ite_eq_right first,ite_eq_right second] using owners

variable (even : Even (n + 5))
local notation "P" =>
  LocalMatchedWheel.occurrence rotation d geometry degree pairs profile even disjoint

theorem free_value (i : Index n) : (P).free i =
    EvenWheelAttachmentReading.free rotation d geometry.cyclic degree
      geometry.triangular pairs i := rfl

variable [Fintype V] [DecidableEq V]

include disjoint in
theorem collision_subset : collisions rotation geometry.triangular P ⊆
    pairs.image (P).free := by
  intro v member
  have overlap := (Finset.mem_filter.mp member).2
  obtain ⟨x,leftMember,rightMember⟩ := Finset.not_disjoint_iff.mp overlap
  obtain ⟨i,first,leftValue⟩ := Finset.mem_image.mp leftMember
  obtain ⟨j,second,rightValue⟩ := Finset.mem_image.mp rightMember
  have freei : (P).free i = v := (Finset.mem_filter.mp first).2
  have freej : (P).free j = v := (Finset.mem_filter.mp second).2
  by_cases marked : i ∈ pairs
  · exact Finset.mem_image.mpr ⟨i,marked,freei⟩
  · have markedj : j ∈ pairs := by
      by_contra absent
      have same := unmarked_injective rotation d geometry degree pairs profile disjoint
        marked absent (freei.trans freej.symm)
      subst j
      exact left_ne_right rotation geometry.triangular P i (leftValue.trans rightValue.symm)
    exact Finset.mem_image.mpr ⟨j,markedj,freej⟩

include disjoint in
theorem collision_count : (collisions rotation geometry.triangular P).card ≤ pairs.card :=
  (Finset.card_le_card
    (collision_subset rotation d geometry degree pairs profile disjoint even)).trans
    Finset.card_image_le

end
end FourColor.MatchedWheelOwnedFrees
