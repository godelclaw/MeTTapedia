import Mettapedia.GraphTheory.FourColor.L0WiredCapParitySafe

/-! # Complete updates and even-incidence selections in the closing policy -/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem checked_move : ∀ (s : Profile) (j : Fin 5), height s ≠ 0 →
    ParitySafe s j ∧ Updated s j ∧ height (target s j) < height s := by
  intro s j
  fin_cases s <;> fin_cases j <;> decide +kernel

theorem moves_valid (s : Profile) (nonterminal : height s ≠ 0) (j : Fin 5) :
    ParitySafe s j ∧ Updated s j ∧ height (target s j) < height s :=
  checked_move s j nonterminal

end Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
