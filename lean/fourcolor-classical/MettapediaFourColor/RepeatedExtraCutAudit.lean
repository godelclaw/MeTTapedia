import MettapediaFourColor.TwoTipPinchedCut
import Lean.Util.CollectAxioms

/-! Dependency audit of the geometrically supplied repeated-extra cut. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.TwoTipRepeatedExtraCut.tips_distinct,
    ``FourColor.TwoTipRepeatedExtraCut.hub_extra_not_adjacent,
    ``FourColor.TwoTipRepeatedExtraCut.tips_not_adjacent,
    ``FourColor.TwoTipRepeatedExtraCut.walk_cycle,
    ``FourColor.TwoTipRepeatedExtraCut.supplied,
    ``FourColor.TwoTipPinchedCut.shared,
    ``FourColor.TwoTipPinchedCut.ordered,
    ``FourColor.TwoTipPinchedCut.no_diagonal,
    ``FourColor.TwoTipPinchedCut.supplied]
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
    unless env.contains root do throwError m!"Missing repeated-extra cut root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden repeated-extra cut dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.TwoTipRepeatedExtraCut.supplied then
      for required in [``FourColor.NativeSphericalCycleCut.exists_cut,
          ``FourColor.CycleFaceShores.cover,
          ``FourColor.CycleFaceShores.intersection,
          ``FourColor.CycleFaceShores.no_cross] do
        unless seen.contains required do
          throwError m!"Missing actual spherical cut or shore geometry: {required}"
    if root == ``FourColor.TwoTipPinchedCut.supplied then
      unless seen.contains ``FourColor.TwoTipRepeatedExtraCut.supplied do
        throwError "The physical consumer must use the uniform cut supplier."
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected repeated-extra cut axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Repeated-extra cut: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. A repeated actual extra neighbour \
    supplies an exact four-edge dual cut and a whole-graph vertex-shore \
    partition. Separated tips give an induced cycle. General smaller-cap \
    admission and universal mixed-frontier supply remain open."
