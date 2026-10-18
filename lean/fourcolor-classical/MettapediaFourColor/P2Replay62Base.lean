import MettapediaFourColor.P2Conditional
import Lean.Util.FoldConsts
import Lean.Meta.Reduce

/-!
# Exact checker preparation and checked presentation transport

The selected list has 62 original configuration certificates. A normalized
recognition tree is proved equal to its construction before use. Presentation
proofs are copied only when their types or values depend on the changed
checker; every copied declaration is checked again by the Lean kernel.

The graph constructions and presentations are due to Robertson, Sanders,
Seymour and Thomas, Gonthier and Werner, and the Lean port by Chris Emery.
-/

namespace FourColor.P2Replay62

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

def computedTree : QuizTree :=
  P2Conditional.addP2 (quizTreeOf selectedQuizzes)

open Lean Elab Command Meta

set_option maxHeartbeats 10000000 in
-- The selected recognition tree is normalized once, then kernel-checked.
run_cmd do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "Kernel checking must be enabled"
  let value ← liftTermElabM <| withTransparency .all <| reduce (mkConst ``computedTree)
  liftCoreM <| addDecl (.defnDecl
    { name := `FourColor.P2Replay62.preparedTree
      levelParams := []
      type := mkConst ``QuizTree
      value := value
      hints := .regular 0
      safety := .safe }) (forceExpose := true)

/-- Preparing the finite recognition tree changes no mathematics. -/
theorem preparedTree_eq : preparedTree = computedTree := rfl

noncomputable def checker : Part → Bool := redpart preparedTree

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
  unfold checker
  rw [preparedTree_eq]
  unfold computedTree P2Conditional.solver
  rw [cfquizTree_eq, ← quizzes_eq]

/-- The graph includes dependencies in both theorem types and theorem values. -/
def dependencyGraph (env : Environment) (roots : List Name) :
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
def changedConstants (graph : NameMap (List Name)) : NameSet := Id.run do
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

def replayName (name : Name) : Name :=
  `FourColor.P2Replay62.Replayed ++ name

def replaceConstants (changed : NameSet) (e : Expr) : Expr :=
  e.replace fun e => match e with
  | .const name levels =>
      if name == ``FourColor.theRedpart then some (mkConst ``checker)
      else if changed.contains name then some (.const (replayName name) levels)
      else none
  | _ => none

partial def replayConstant (graph : NameMap (List Name)) (changed : NameSet)
    (stack : NameSet) (count : IO.Ref Nat) (started : Nat) (name : Name) : CoreM Unit := do
  if name == ``FourColor.theRedpart || !changed.contains name then return
  if (← getEnv).contains (replayName name) then return
  if stack.contains name then throwError m!"Cyclic replay dependency at {name}"
  for dependency in (graph.find? name).getD [] do
    replayConstant graph changed (stack.insert name) count started dependency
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
  let declarationStarted ← IO.monoMsNow
  addDecl declaration (forceExpose := true)
  let elapsed := (← IO.monoMsNow) - declarationStarted
  let copied ← count.modifyGet fun n => (n + 1, n + 1)
  if copied % 25 == 0 || elapsed > 2000 then
    let out ← IO.getStdout
    out.putStrLn s!"Replay progress: {copied} copied, {(← IO.monoMsNow) - started} ms; \
      last {name}: {elapsed} ms"
    out.flush


/-- Recheck all and only checker-dependent source declarations. -/
def replayRoots (roots : List Name) : CommandElabM Unit := do
  let graph := dependencyGraph (← getEnv) roots
  let changed := changedConstants graph
  let count ← IO.mkRef 0
  let started ← IO.monoMsNow
  let out ← IO.getStdout
  out.putStrLn s!"Replay graph: {graph.size} reachable; {changed.size} changed"
  out.flush
  for root in roots do
    liftCoreM <| replayConstant graph changed {} count started root
  for root in roots do
    let closure := dependencyGraph (← getEnv) [replayName root]
    if closure.contains ``FourColor.theRedpart then
      throwError "Replayed theorem retains the original checker"
    for (name, _) in closure.toList do
      if changed.contains name then
        throwError m!"Original changed-checker fact remains: {name}"
    let axioms ← liftCoreM <| collectAxioms (replayName root)
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError m!"Unexpected axiom: {axiomName}"
    out.putStrLn s!"Audited replay root {root}; axioms: {axioms}"
    out.flush
  out.putStrLn s!"Replay completed: {← count.get} copied in {(← IO.monoMsNow) - started} ms"
  out.flush

end FourColor.P2Replay62
