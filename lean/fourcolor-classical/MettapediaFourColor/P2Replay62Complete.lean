import MettapediaFourColor.P2Replay62High8
import MettapediaFourColor.P2Replay62High11
import MettapediaFourColor.P2Replay62Certificates

/-! # Conditional Four Colour endpoint with 62 independent repair certificates -/

namespace FourColor.P2Replay62

set_option maxRecDepth 100000
set_option Elab.async false

/-- The original seven arity presentations, checked with the changed solver. -/
theorem presentations (n : Nat) (lower : 5 ≤ n) (upper : n ≤ 11) :
    ExcludedArity (RedpartSound (P2Conditional.solver retained)) n := by
  interval_cases n
  · exact exclude5
  · exact exclude6
  · exact exclude7
  · exact exclude8
  · exact exclude9
  · exact exclude10
  · exact exclude11

/-- The adjacent-pentagon law remains the sole unproved mathematical input. -/
theorem fourColorTheorem_of_P2 : P2Conditional.P2Law → FourColorTheorem := by
  intro law
  exact P2Conditional.fourColorTheorem_of_checks law retained retained_reducible presentations

end FourColor.P2Replay62
