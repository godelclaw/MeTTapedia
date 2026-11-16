import MettapediaFourColor.NativeCoreFourFold

/-!
# A six-degree bound supplies a successor to every legal core fold

Every noncore degree weakly decreases. At either remaining rim neighbour,
at least two actual incidences disappear. Thus an upper bound of six
supplies another low-degree fringe, independently of remote-five counts.
-/
namespace FourColor.NativeCoreFourUpper

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : EulerianSphere.degree R ((R).vertOf d) = 4)
  (minimum : ∀ v, 4 ≤ EulerianSphere.degree R v) (legal : LegalPair R d)

local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "c" => neighbour R d 0

theorem original_away (v : FoldVertex R d) (away : v ≠ q c) : v.val ≠ c := by
  intro same
  apply away
  exact Subtype.ext (same.trans (label_first R d).symm)

theorem degree_balance (v : FoldVertex R d) (away : v ≠ q c) :
    EulerianSphere.degree S v +
      2 * (if label R d (neighbour R d 1) = v.val then 1 else 0) +
      2 * (if label R d (neighbour R d 3) = v.val then 1 else 0) =
    EulerianSphere.degree R v.val := by
  have different := original_away R d legal v away
  have fibre (u : V) : label R d u = v.val ↔ u = v.val := by
    constructor
    · intro same
      rcases equal_labels R d (same.trans (label_retained R d v).symm) with equal | ⟨_,hit⟩
      · exact equal
      · have core := (label_eq_first_iff R d v.val).mpr hit
        rw [label_retained R d v] at core
        exact (different core).elim
    · rintro rfl
      exact label_retained R d v
  have total : (Finset.univ.filter fun x : R.D => label R d ((R).vertOf x) = v.val).card =
      EulerianSphere.degree R v.val := by
    change _ = ((R).dartsAt v.val).card
    apply congrArg Finset.card
    ext x
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,fibre]
  have balance := folded_degree_balance R d geometry four minimum legal v
  rw [erased_degree R d geometry four minimum,total] at balance
  simp only [ite_eq_right different.symm,Nat.mul_zero,Nat.zero_add] at balance
  omega

theorem upper (old : ∀ v, v ≠ c → EulerianSphere.degree R v ≤ 6) :
    ∀ v, v ≠ q c → EulerianSphere.degree S v ≤ 6 := by
  intro v away
  have bound := old v.val (original_away R d legal v away)
  have balance := degree_balance R d geometry four minimum legal v away
  omega

theorem supplied_low (old : ∀ v, v ≠ c → EulerianSphere.degree R v ≤ 6) :
    ∃ v, (rotationPrimalGraph S).Adj (q c) v ∧ EulerianSphere.degree S v ≤ 4 := by
  let v := q (neighbour R d 1)
  have notHit := odd_neighbour_not_identified R d geometry four 1 (Or.inl rfl)
  have source : v.val = neighbour R d 1 := by
    change label R d (neighbour R d 1) = neighbour R d 1
    simp only [label,ite_eq_right notHit]
  have away : v ≠ q c := by
    intro same
    have equal := congrArg Subtype.val same
    change v.val = label R d c at equal
    rw [source,label_first] at equal
    exact notHit (Or.inr (Or.inl equal))
  have bound := old v.val (original_away R d legal v away)
  have balance := degree_balance R d geometry four minimum legal v away
  have hit : label R d (neighbour R d 1) = v.val := rfl
  rw [ite_eq_left hit] at balance
  refine ⟨v,(NativeCoreFourFold.remaining_rim R d geometry four minimum legal).1,?_⟩
  omega

end
end FourColor.NativeCoreFourUpper
