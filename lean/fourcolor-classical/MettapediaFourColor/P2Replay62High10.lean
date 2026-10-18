import MettapediaFourColor.P2Replay62High9
import FourColor.Present10

/-! # Fresh degree-10 presentation for the exact 62-certificate checker -/

namespace FourColor.P2Replay62

set_option maxRecDepth 100000
set_option Elab.async false

set_option maxHeartbeats 100000000 in
-- Each dependent finite presentation fact is checked again by the kernel.
run_cmd do
  let action := replayRoots [``FourColor.exclude10]
  match ← IO.getEnv "FOURCOLOR_REPLAY_PROGRESS" with
  | none => action
  | some path =>
      let handle ← IO.FS.Handle.mk (path ++ ".arity10.log") .append
      IO.withStdout (IO.FS.Stream.ofHandle handle) action

theorem exclude10 : ExcludedArity (RedpartSound (P2Conditional.solver retained)) 10 := by
  rw [← checker_eq_solver]
  exact Replayed.FourColor.exclude10

end FourColor.P2Replay62
