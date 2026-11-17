import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# Changing the marked vertex retains a controlled native odd budget

The new marker can expose at most the old marker's odd slot. If the old
marker is even, no new slot is exposed. A unique low vertex supplies a
new low-fringe frame at any of its actual neighbours.
-/
namespace FourColor.NativeMarkerBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

theorem change (old next : V) :
    (NativeCoreParity.oddOutside R next).card ≤
      (NativeCoreParity.oddOutside R old).card + 1 := by
  have subset : NativeCoreParity.oddOutside R next ⊆
      insert old (NativeCoreParity.oddOutside R old) := by
    intro v member
    by_cases same : v = old
    · exact Finset.mem_insert.mpr (Or.inl same)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,same,(Finset.mem_filter.mp member).2.2⟩))
  exact (Finset.card_le_card subset).trans (Finset.card_insert_le _ _)

theorem even_change (old next : V) (even : Even (degree R old)) :
    (NativeCoreParity.oddOutside R next).card ≤
      (NativeCoreParity.oddOutside R old).card := by
  apply Finset.card_le_card
  intro v member
  obtain ⟨_,odd⟩ := (Finset.mem_filter.mp member).2
  have away : v ≠ old := by
    intro same
    exact (Nat.not_even_iff_odd.mpr (same ▸ odd)) even
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,odd⟩

theorem unique_low_frame (core : V) (geometry : Geometry R)
    (low : degree R core ≤ 4)
    (high : ∀ v, v ≠ core → 5 ≤ degree R v)
    (upper : ∀ v, degree R v ≤ 6)
    (budget : (NativeCoreParity.oddOutside R core).card ≤ 11) :
    ∃ next : V,
      (∀ v, v ≠ next → degree R v ≤ 6) ∧
      (∀ v, v ≠ next → ¬ (rotationPrimalGraph R).Adj next v → 5 ≤ degree R v) ∧
      (NativeCoreParity.oddOutside R next).card ≤ 12 ∧
      (∃ v, (rotationPrimalGraph R).Adj next v ∧ degree R v ≤ 4) := by
  obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective R geometry core
  let next := R.vertOf (R.alpha d)
  have edge : (rotationPrimalGraph R).Adj next core :=
    ⟨R.alpha d,rfl,by simpa only [R.alpha_involutive] using source⟩
  refine ⟨next,fun v _ => upper v,?_,(change R core next).trans (by omega),core,edge,low⟩
  intro v _ far
  apply high v
  intro same
  exact far (same ▸ edge)

end
end FourColor.NativeMarkerBudget
