import MettapediaFourColor.P2Replay62High7
import FourColor.Present8
import FourColor.Present9
import FourColor.Present10
import FourColor.Present11

/-! # Pending presentation declarations have disjoint names across arities -/

open Lean Elab Command FourColor

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000 in
-- Inspect full type/value dependency graphs without replaying any new fact.
run_cmd do
  let env ← getEnv
  let roots := [``FourColor.exclude8, ``FourColor.exclude9,
    ``FourColor.exclude10, ``FourColor.exclude11]
  let mut sets : List (Name × NameSet) := []
  for root in roots do
    let changed := P2Replay62.changedConstants (P2Replay62.dependencyGraph env [root])
    let pending : NameSet := changed.toList.foldl (fun names name =>
      if name == ``FourColor.theRedpart || env.contains (P2Replay62.replayName name)
      then names else names.insert name) {}
    logInfo m!"Pending {root}: {pending.size} declarations"
    for (other, previous) in sets do
      let shared := pending.toList.filter previous.contains
      unless shared.isEmpty do
        throwError m!"Pending roots {root} and {other} share declarations: {shared}"
    sets := (root, pending) :: sets
  logInfo "All four pending arities are pairwise disjoint after checked dependencies."
