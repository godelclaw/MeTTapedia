import MettapediaFourColor.P2Conditional
import FourColor.Present6Chk1
import FourColor.Present7Step1
import FourColor.Present5
import FourColor.Present6
import FourColor.Present7
import Lean.Util.FoldConsts

/-!
# Kernel replay of a changed classical checker

This bounded prototype rechecks original proof terms after substituting the
adjacent-pentagon checker with its 62 retained configurations. Every dependent
named fact is copied and checked again; independent geometry and data are
reused. This does not prove the adjacent-pentagon law or the seven complete
presentations for the changed checker.

The presentations and graph constructions are due to Robertson, Sanders,
Seymour and Thomas, Gonthier and Werner, and the Lean port by Chris Emery.
-/

namespace FourColor.P2ReplayPrototype

set_option maxRecDepth 100000
set_option Elab.async false

def indices : List Nat :=
  [3, 6, 12, 13, 16, 17, 20, 21, 22, 35, 36, 46, 48, 49, 57, 58, 72, 73,
   74, 75, 94, 95, 96, 97, 100, 101, 102, 103, 109, 115, 136, 140, 141, 142,
   144, 151, 177, 182, 183, 184, 186, 188, 189, 191, 197, 199, 217, 218, 222,
   223, 228, 255, 280, 297, 333, 355, 358, 379, 380, 381, 393, 457]

def retained : List Config := indices.map fun i => theConfigs[i]!

theorem retained_length : retained.length = 62 := by decide +kernel

theorem indices_ordered : indices.Pairwise (· < ·) := by decide +kernel

def quizAt (i : Nat) : Quiz × Bool :=
  theQuizzes[i]?.getD (⟨.ask0, .ask0⟩, false)

def selectedQuizzes : List (Quiz × Bool) := indices.map quizAt

def checker : Part → Bool :=
  redpart (P2Conditional.addP2 (quizTreeOf selectedQuizzes))

/-- A previously tested insufficient proposal, retained as a negative control. -/
def insufficientIndices : List Nat :=
  [3, 6, 7, 11, 12, 16, 17, 18, 20, 21, 22, 35, 36, 46, 48, 49, 57, 58,
   72, 73, 74, 75, 94, 95, 96, 97, 100, 101, 102, 103, 109, 115, 136, 140,
   141, 142, 144, 151, 177, 182, 183, 184, 186, 188, 189, 191, 197, 199,
   217, 218, 222, 223, 228, 255, 280, 297, 333, 355, 358, 379, 380, 381, 393, 457]

def insufficientChecker : Part → Bool :=
  redpart (P2Conditional.addP2 (quizTreeOf (insufficientIndices.map quizAt)))

theorem index_bound (i : Nat) (member : i ∈ indices) : i < theConfigs.length := by
  rw [length_theConfigs]
  have bounds : indices.all (fun j => decide (j < 633)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp bounds i member)

theorem quizzes_eq : selectedQuizzes = retained.map (fun cf => (cfquiz cf, cf.sym)) := by
  unfold selectedQuizzes retained
  rw [List.map_map]
  apply List.map_congr_left
  intro i member
  have bound := index_bound i member
  simp [quizAt, ← theQuizzes_eq, List.getElem?_eq_getElem bound,
    List.getElem!_eq_getElem?_getD]

/-- Literal quiz evaluation has the exact retained-configuration semantics. -/
theorem checker_eq_solver : checker = P2Conditional.solver retained := by
  unfold checker P2Conditional.solver
  rw [cfquizTree_eq, ← quizzes_eq]

open Lean Elab Command

/-- The graph includes dependencies in both theorem types and theorem values. -/
private def dependencyGraph (env : Environment) (roots : List Name) :
    NameMap (List Name) := Id.run do
  let mut graph : NameMap (List Name) := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless graph.contains name do
      let dependencies := (env.find? name).map (fun info =>
        info.getUsedConstantsAsSet.toList) |>.getD []
      graph := graph.insert name dependencies
      pending := dependencies ++ pending
  return graph

/-- Reverse reachability computes exactly which facts mention the old checker
through any number of named intermediate facts. -/
private def changedConstants (graph : NameMap (List Name)) : NameSet := Id.run do
  let mut reverse : NameMap (List Name) := {}
  for (name, dependencies) in graph.toList do
    for dependency in dependencies do
      reverse := reverse.insert dependency (name :: (reverse.find? dependency).getD [])
  let mut changed : NameSet := {}
  let mut pending := [``FourColor.theRedpart]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless changed.contains name do
      changed := changed.insert name
      pending := (reverse.find? name).getD [] ++ pending
  return changed

private def replayName (name : Name) : Name :=
  `FourColor.P2ReplayPrototype.Replayed ++ name

private def replaceConstants (changed : NameSet) (e : Expr) : Expr :=
  e.replace fun e => match e with
  | .const name levels =>
      if name == ``FourColor.theRedpart then some (mkConst ``checker)
      else if changed.contains name then some (.const (replayName name) levels)
      else none
  | _ => none

private partial def replayConstant (graph : NameMap (List Name)) (changed : NameSet)
    (stack : NameSet) (name : Name) : CoreM Unit := do
  if name == ``FourColor.theRedpart || !changed.contains name then return
  if (← getEnv).contains (replayName name) then return
  if stack.contains name then throwError m!"Cyclic replay dependency at {name}"
  for dependency in (graph.find? name).getD [] do
    replayConstant graph changed (stack.insert name) dependency
  let some info := (← getEnv).find? name | throwError m!"Missing source declaration {name}"
  let type := replaceConstants changed info.type
  let some oldValue := info.value? true | throwError m!"No source value for {name}"
  let value := replaceConstants changed oldValue
  let fresh := replayName name
  let declaration : Declaration ← match info with
    | .thmInfo old =>
        pure (.thmDecl { name := fresh, levelParams := old.levelParams, type, value })
    | .defnInfo old => do
        unless old.safety == .safe do throwError m!"Unsafe source definition {name}"
        pure (.defnDecl
          { name := fresh
            levelParams := old.levelParams
            type := type
            value := value
            hints := old.hints
            safety := .safe })
    | _ => throwError m!"Unsupported source declaration kind: {name}"
  if debug.skipKernelTC.get (← getOptions) then
    throwError "Kernel checking must be enabled"
  let started ← IO.monoMsNow
  addDecl declaration (forceExpose := true)
  let elapsed := (← IO.monoMsNow) - started
  logInfo m!"Rechecked {name}: {elapsed} ms"

set_option maxHeartbeats 1000000 in
-- Rechecking a changed finite checker needs a fresh kernel normalization.
run_cmd do
  let roots := [``FourColor.c6_28_2, ``FourColor.s7_step23]
  let graph := dependencyGraph (← getEnv) roots
  let changed := changedConstants graph
  logInfo m!"Replay graph: {graph.size} declarations; {changed.size} changed declarations"
  for root in roots do
    liftCoreM <| replayConstant graph changed {} root
  for root in roots do
    let closure := dependencyGraph (← getEnv) [replayName root]
    if closure.contains ``FourColor.theRedpart then
      throwError "Replayed theorem still uses the original checker"
    for (name, _) in closure.toList do
      if name != ``checker && changed.contains name then
        throwError m!"An old changed-checker fact remains: {name}"
    for axiomName in (← liftCoreM <| collectAxioms (replayName root)) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError m!"Unexpected axiom: {axiomName}"

/-- The newly checked Boolean fact also has the exact semantic solver type. -/
theorem degree6_member :
    check2Dbound2 (P2Conditional.solver retained) rf6
      (hubcapRot 6 1 p6_19l) (hubSubn 6 3 1) (-1) = true := by
  rw [← checker_eq_solver]
  exact Replayed.FourColor.c6_28_2

/-- One complete original presentation step, with every checker-dependent
helper rechecked and all three original successful-case assumptions retained. -/
theorem degree7_step (sound : RedpartSound (P2Conditional.solver retained))
    (first : Successful q7_1) (second : Successful q7_8) (third : Successful q7_15) :
    SucceedsIn p7_0 p7_19r := by
  rw [← checker_eq_solver] at sound
  exact Replayed.FourColor.s7_step23 sound first second third

/-- The step consumes the proposed law and precisely the retained repairs. -/
theorem degree7_step_of_law (law : P2Conditional.P2Law)
    (reducible : ∀ cf ∈ retained, CfReducible cf)
    (first : Successful q7_1) (second : Successful q7_8) (third : Successful q7_15) :
    SucceedsIn p7_0 p7_19r :=
  degree7_step (P2Conditional.solver_sound law retained reducible) first second third

run_cmd do
  let env ← getEnv
  let originals := [``FourColor.c6_28_2, ``FourColor.s7_step23]
  let changed := changedConstants (dependencyGraph env originals)
  for root in [``degree6_member, ``degree7_step, ``degree7_step_of_law] do
    let closure := dependencyGraph env [root]
    for forbidden in [`FourColor.theRedpart, `FourColor.redpartSound_theRedpart,
        `FourColor.fourColorTheorem, `FourColor.reducibility] do
      if closure.contains forbidden then
        throwError m!"Unexpected original proof dependency in {root}: {forbidden}"
    for (name, _) in closure.toList do
      if changed.contains name then
        throwError m!"Original changed-checker fact retained by {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}: {axioms}"

-- Check the same original proof against an insufficient checker. The temporary
-- kernel environment is discarded: no failed declaration is installed.
set_option maxHeartbeats 1000000 in
-- The negative control normalizes the same finite changed-checker computation.
run_cmd do
  let env ← getEnv
  let options ← getOptions
  if debug.skipKernelTC.get options then throwError "Kernel checking must be enabled"
  let roots := [``FourColor.c6_28_2]
  let graph := dependencyGraph env roots
  let changed := changedConstants graph
  let intermediate := ((graph.find? ``FourColor.c6_28_2).getD []).filter
    (fun name => changed.contains name && name != ``FourColor.theRedpart)
  unless intermediate.length == 1 do
    throwError "The negative-control root must have one changed proof auxiliary"
  let rejectedName := fun name => `FourColor.P2ReplayPrototype.NegativeControl ++ name
  let replace := fun e : Expr => e.replace fun e => match e with
    | .const name levels =>
        if name == ``FourColor.theRedpart then some (mkConst ``insufficientChecker)
        else if changed.contains name then some (.const (rejectedName name) levels)
        else none
    | _ => none
  let mut kernelEnv := env.toKernelEnv
  let mut rejected := false
  for original in intermediate ++ roots do
    let some (.thmInfo old) := env.find? original
      | throwError m!"Missing source theorem {original}"
    let declaration := Declaration.thmDecl
      { name := rejectedName original
        levelParams := old.levelParams
        type := replace old.type
        value := replace old.value }
    match kernelEnv.addDecl options declaration with
    | .ok updated => kernelEnv := updated
    | .error (.declTypeMismatch ..) => rejected := true; break
    | .error (.exprTypeMismatch ..) => rejected := true; break
    | .error (.appTypeMismatch ..) => rejected := true; break
    | .error _ => throwError "Unexpected rejection reason for negative control"
  unless rejected do throwError "The insufficient checker unexpectedly accepted the original proof"
  for original in roots do
    if (← getEnv).contains (rejectedName original) then
      throwError "Negative-control declaration escaped its temporary kernel environment"
  logInfo "Kernel rejected the original proof after the insufficient-checker substitution"

-- Inspect larger dependency graphs without replaying their declarations.
run_cmd do
  let env ← getEnv
  for root in [``FourColor.exclude5, ``FourColor.exclude6, ``FourColor.exclude7] do
    let graph := dependencyGraph env [root]
    let changed := changedConstants graph
    let mut members : Nat := 0
    let mut fits : Nat := 0
    let mut steps : Nat := 0
    let mut auxiliaries : Nat := 0
    for name in changed.toList do
      let text := name.toString
      if text.endsWith "._proof_1" then auxiliaries := auxiliaries + 1
      else if ["FourColor.c5_", "FourColor.c6_", "FourColor.c7_"].any
          (fun start => text.startsWith start) then members := members + 1
      else if ["FourColor.f5_", "FourColor.f6_", "FourColor.f7_"].any
          (fun start => text.startsWith start) then fits := fits + 1
      else if ["FourColor.s5_", "FourColor.s6_", "FourColor.s7_"].any
          (fun start => text.startsWith start) then steps := steps + 1
    logInfo m!"Projection {root}: reachable={graph.size}, changed={changed.size}, \
      members={members}, fits={fits}, steps={steps}, privateProofs={auxiliaries}"

end FourColor.P2ReplayPrototype
