import MettapediaFourColor.NativeTriangleInteriorCurvature

/-!
# Exact odd contributions at a triangular boundary

Interior vertices have degree five or six. The off-core odd budget is
therefore bounded by the interior pentagons and precisely the odd
boundary vertices, rather than charging two exceptional vertices blindly.
-/
namespace FourColor.NativeTriangleBoundaryOdd

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open EulerianSphere NativeTriangleInteriorCurvature

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def contribution (d : ℕ) : ℕ := if Odd d then 1 else 0

theorem bound (a b c : V)
    (degrees : ∀ v, v ≠ a → v ≠ b → v ≠ c → degree R v = 5 ∨ degree R v = 6) :
    (NativeCoreParity.oddOutside R a).card ≤ (interiorFives R a b c).card +
      contribution (degree R b) + contribution (degree R c) := by
  let boundary := ({b,c} : Finset V).filter (fun v => Odd (degree R v))
  have subset : NativeCoreParity.oddOutside R a ⊆ interiorFives R a b c ∪ boundary := by
    intro v member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
    by_cases first : v = b
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp [first],odd⟩)
    · by_cases second : v = c
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp [second],odd⟩)
      · have five : degree R v = 5 := by
          rcases degrees v away first second with h | h
          · exact h
          · exact ((by decide : ¬ Odd 6) (h ▸ odd)).elim
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,away,first,second,five⟩)
  have count : boundary.card ≤ contribution (degree R b) + contribution (degree R c) := by
    have union : boundary = ({b} : Finset V).filter (fun v => Odd (degree R v)) ∪
        ({c} : Finset V).filter (fun v => Odd (degree R v)) := by
      rw [← Finset.filter_union]
      rfl
    rw [union]
    have total := Finset.card_union_le (({b} : Finset V).filter (fun v => Odd (degree R v)))
      (({c} : Finset V).filter (fun v => Odd (degree R v)))
    by_cases hb : Odd (degree R b) <;> by_cases hc : Odd (degree R c)
    · simpa [Finset.filter_singleton,contribution,hb,hc] using total
    · simp [Finset.filter_singleton,contribution,hb,hc]
    · simp [Finset.filter_singleton,contribution,hb,hc]
    · simp [Finset.filter_singleton,contribution,hb,hc]
  have total := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  omega

end
end FourColor.NativeTriangleBoundaryOdd
