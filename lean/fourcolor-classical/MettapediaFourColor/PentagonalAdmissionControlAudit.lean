import MettapediaFourColor.PentagonalAdmissionControl
import Lean.Util.CollectAxioms

/-! Audit the literal remote-degree obstruction without any colouring theorem. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.PentagonalAdmissionControl.sphere,
    ``FourColor.PentagonalAdmissionControl.pentagon,
    ``FourColor.PentagonalAdmissionControl.apex_ports,
    ``FourColor.PentagonalAdmissionControl.apex_degree,
    ``FourColor.PentagonalAdmissionControl.geometry,
    ``FourColor.PentagonalAdmissionControl.minimum,
    ``FourColor.PentagonalAdmissionControl.upper,
    ``FourColor.PentagonalAdmissionControl.odd,
    ``FourColor.PentagonalAdmissionControl.low,
    ``FourColor.PentagonalAdmissionControl.smaller,
    ``FourColor.PentagonalAdmissionControl.remote_failure,
    ``FourColor.PentagonalAdmissionControl.obstruction]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing admission-control root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden admission-control dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.PentagonalAdmissionControl.obstruction then
      for required in [``FourColor.TriangularRotationSphere.of_dart_count,
          ``FourColor.FiniteStarRotation.connected,
          ``FourColor.FiniteStarRotation.cyclic,
          ``FourColor.PentagonalAdmissionControl.minimum,
          ``FourColor.PentagonalAdmissionControl.upper,
          ``FourColor.PentagonalAdmissionControl.odd,
          ``FourColor.PentagonalAdmissionControl.low,
          ``FourColor.PentagonalAdmissionControl.smaller,
          ``FourColor.PentagonalAdmissionControl.remote_failure] do
        unless seen.contains required do
          throwError m!"Missing actual obstruction dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected admission-control axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Literal admission obstruction: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only. The actual \
    spherical map has sixteen vertices, 84 darts, minimum degree four, \
    off-core upper bound six, nine odd noncore vertices, a low core neighbour \
    and fewer darts than the 138-dart control, but fails remote degree five. \
    Generic source-cone identification, source ancestry and universal \
    colouring remain unproved."
