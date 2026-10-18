import MettapediaFourColor.P2Replay62Base
import FourColor.Present5
import FourColor.Present6

/-! # Fresh degree-five and degree-six presentations for the 62-certificate checker -/

namespace FourColor.P2Replay62

set_option maxRecDepth 100000
set_option Elab.async false

set_option maxHeartbeats 10000000 in
-- Every checker-dependent proof is kernel-checked with the prepared tree.
run_cmd replayRoots [``FourColor.exclude5, ``FourColor.exclude6]

theorem exclude5 : ExcludedArity (RedpartSound (P2Conditional.solver retained)) 5 := by
  rw [← checker_eq_solver]
  exact Replayed.FourColor.exclude5

theorem exclude6 : ExcludedArity (RedpartSound (P2Conditional.solver retained)) 6 := by
  rw [← checker_eq_solver]
  exact Replayed.FourColor.exclude6

end FourColor.P2Replay62
