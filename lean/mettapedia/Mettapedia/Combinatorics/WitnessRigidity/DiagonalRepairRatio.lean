import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairOptimum
import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairClassify

/-!
# Two maximal retentions can differ exponentially in both kept and lost mass
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
theorem balance (n : ℕ) : (3 * 2^(n+1) : ℝ) * step n = 1 := by
  have hh := total n
  rw [denom_cast] at hh
  linarith

theorem losses (n : ℕ) :
    (2:ℝ)^(n+1) * (1 - amount n (step n)) = 1 ∧
    (2:ℝ)^n * amount n 0 = 1 := by
  have ht := total n
  have he := balance n
  constructor
  · have hh : 1 - amount n (step n) = 3*step n := by
      unfold amount
      linarith
    rw [hh]
    linarith
  rw [pow_succ] at he
  unfold amount
  linarith

theorem ratio (n : ℕ) :
    1 - amount n 0 = (2^(n+1)-2 : ℝ) * (1 - amount n (step n)) := by
  have hl := (losses n).1
  have hr := (losses n).2
  have hh : amount n 0 = 2 * (1 - amount n (step n)) := by
    apply mul_left_cancel₀ (show (2:ℝ)^n ≠ 0 by positivity)
    rw [pow_succ] at hl
    linarith
  linarith

theorem endpoints (hn : 0 < n) :
    Final (keep n false 0) (keep n true 0) (amount n 0) ∧
    Final (keep n false (step n)) (keep n true (step n)) (amount n (step n)) ∧
    (∀ p q m, Final (n := n) p q m → amount n 0 ≤ m) ∧
    (∀ p q m, Valid (n := n) p q m → m ≤ amount n (step n)) := by
  refine ⟨final_point hn le_rfl (pos n).le,final_point hn (pos n).le le_rfl,
    ?_,fun _ _ _ h => (optimum hn h).1⟩
  intro p q m h
  obtain ⟨t,ht,_,_,_,rfl⟩ := (maximal_iff hn).mp h
  exact (increasing hn).monotone ht

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
