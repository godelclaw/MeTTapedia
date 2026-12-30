import AllAxioms
import PricedPathsBridge
import NeutralityBridge

/-!
Check every constant of every imported project module. This includes
both integration points and all their local dependencies. The companion
script computes the source closure independently before replay.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`Mettapedia).isPrefixOf mod.module do continue
    modules := modules + 1
    for c in data.constants do
      constants := constants + 1
      if let .thmInfo _ := c then theorems := theorems + 1
      for ax in ← collectAxioms c.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {c.name} from {mod.module}"
        used := used.insert ax
  unless modules == 4561 do throwError "Expected 4561 modules, found {modules}"
  logInfo m!"{modules} project modules, {constants} constant entries, {theorems} theorem entries"
  logInfo m!"Axioms: {used.toArray.qsort Name.lt}"
