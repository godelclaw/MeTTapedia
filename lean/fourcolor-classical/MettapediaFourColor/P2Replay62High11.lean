import MettapediaFourColor.P2Replay62High10
import FourColor.Present11

/-! # Fresh degree-11 presentation for the exact 62-certificate checker -/

namespace FourColor.P2Replay62

set_option maxRecDepth 100000
set_option Elab.async false

set_option maxHeartbeats 100000000 in
-- Each dependent finite presentation fact is checked again by the kernel.
run_cmd do
  let action := replayRoots [``FourColor.exclude11]
  match ← IO.getEnv "FOURCOLOR_REPLAY_PROGRESS" with
  | none => action
  | some path =>
      let handle ← IO.FS.Handle.mk (path ++ ".arity11.log") .append
      IO.withStdout (IO.FS.Stream.ofHandle handle) action

theorem exclude11 : ExcludedArity (RedpartSound (P2Conditional.solver retained)) 11 := by
  rw [← checker_eq_solver]
  exact Replayed.FourColor.exclude11

end FourColor.P2Replay62
