import MettapediaFourColor.P2Replay62Low
import FourColor.Present7

/-! # Fresh degree-7 presentation for the exact 62-certificate checker -/

namespace FourColor.P2Replay62

set_option maxRecDepth 100000
set_option Elab.async false

set_option maxHeartbeats 100000000 in
-- Each dependent finite presentation fact is checked again by the kernel.
run_cmd replayRoots [``FourColor.exclude7]

theorem exclude7 : ExcludedArity (RedpartSound (P2Conditional.solver retained)) 7 := by
  rw [← checker_eq_solver]
  exact Replayed.FourColor.exclude7

end FourColor.P2Replay62
