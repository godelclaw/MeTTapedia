import MettapediaFourColor.TwoTipPinchedContinuation
import Lean.Util.CollectAxioms

/-! Audit of actual cap admission, geometric closure and physical reconstruction. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometry := [``FourColor.TwoTipPinchedCaps.sphere,
    ``FourColor.TwoTipPinchedCaps.darts,
    ``FourColor.TwoTipPinchedCaps.strict_darts,
    ``FourColor.TwoTipPinchedCaps.frame,
    ``FourColor.TwoTipPinchedCaps.odd_exact,
    ``FourColor.TwoTipPinchedCaps.adjacency_exact,
    ``FourColor.TwoTipPinchedDisk.graph_eq,
    ``FourColor.TwoTipPinchedDisk.planar,
    ``FourColor.TwoTipPinchedDisk.actual_closed,
    ``FourColor.GraphTraceSymmetry.iso_closed,
    ``FourColor.GraphTraceSymmetry.reverse_closed,
    ``FourColor.TwoTipPinchedContinuation.right_closed]
  let conditional := [``FourColor.TwoTipPinchedCaps.colourable,
    ``FourColor.TwoTipPinchedContinuation.reconstruct,
    ``FourColor.TwoTipPinchedContinuation.colourable]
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
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let roots := geometry ++ conditional
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing physical continuation root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden physical continuation dependency in {root}: {name}"
        if geometry.contains root &&
            (`FourColor.NativeTwoSeamContinuation.Smaller).isPrefixOf name then
          throwError m!"Recursive colouring hidden in physical cap geometry: {root}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.TwoTipPinchedContinuation.reconstruct then
      for required in [``FourColor.TwoTipPinchedCaps.colourable,
          ``FourColor.TwoTipPinchedCaps.frame,
          ``FourColor.TwoTipPinchedCaps.strict_darts,
          ``FourColor.TwoTipPinchedDisk.actual_closed,
          ``FourColor.TwoTipPinchedContinuation.right_closed,
          ``FourColor.FourCycleShoreReconstruction.reconstruct,
          ``FourColor.FourCycleJointColouring.compatible] do
        unless seen.contains required do
          throwError m!"Missing physical admission or shared witness: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected physical continuation axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Physical pinched continuation: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. Both actual diagonal caps are admitted \
    native spheres with strict dart descent. Actual disk geometry supplies \
    both shore closures; complete witnesses reconstruct jointly. Only the \
    explicit strict smaller-map colouring hypothesis remains. Universal \
    two-tip supply, original-source ancestry and the full induction stay open."

#check FourColor.TwoTipPinchedContinuation.reconstruct
