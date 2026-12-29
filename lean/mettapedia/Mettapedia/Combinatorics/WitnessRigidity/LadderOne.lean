import Mettapedia.Combinatorics.WitnessRigidity.LadderPrices

/-!
# All principal comparisons pass on each half
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Ladder
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


def test (Q : Flags → Prop) [DecidablePred Q] (a : Flags) : ℕ := if Q a then 1 else 0

theorem finite_test (g : Flags → Flags) (Q : Flags → Prop) [DecidablePred Q] :
    mass (g ∘ bits) Q = weigh (test Q ∘ g) := by
  rw [weight_mass]
  have he : mark Q = test Q := by
    funext a
    by_cases h : Q a <;> simp [mark,test,h]
  rw [he]

theorem half_thresholds : Thresholds need offer := by
  apply thresholds_iff.mpr
  rintro ⟨a,b,c,d⟩
  rw [need,offer,finite_test,finite_test]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem critical_up : Monotone critical := by
  intro a b hab h
  exact Or.imp (fun h => h.trans hab) (fun h => h.trans hab) h

theorem critical_mass : mass need critical = 7473 ∧ mass offer critical = 7168 := by
  let : DecidablePred critical := fun x => inferInstanceAs (Decidable (first ≤ x ∨ last ≤ x))
  rw [need,offer,finite_test,finite_test]
  decide

theorem half_exact : ExactFactor need offer 7473 7168 := by
  refine ⟨by decide,half_bound,critical,critical_up,?_⟩
  rw [critical_mass.1,critical_mass.2]
  decide

end

end Mettapedia.Combinatorics.WitnessRigidity.Ladder
