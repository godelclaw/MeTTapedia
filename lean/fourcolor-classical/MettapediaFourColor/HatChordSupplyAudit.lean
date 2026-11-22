import MettapediaFourColor.TwoTipHatChordControl
import Lean.Util.CollectAxioms

/-! Audit actual attachment-edge cycle supply, proper shores and the physical consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SmallCycleEmbeddings.four,
    ``FourColor.SmallCycleEmbeddings.five,
    ``FourColor.TwoTipHatChordSupply.boundary_not_adjacent_hub,
    ``FourColor.TwoTipHatChordSupply.contact_pair,
    ``FourColor.TwoTipHatChordSupply.common_contact,
    ``FourColor.TwoTipHatChordSupply.exact_contacts,
    ``FourColor.TwoTipHatChordSupply.supplied,
    ``FourColor.TwoTipHatChordSupply.alternative,
    ``FourColor.TwoTipHatChordSupply.unfilled,
    ``FourColor.InducedFiveCycleShores.walk_cycle,
    ``FourColor.InducedFiveCycleShores.connected,
    ``FourColor.InducedFiveCycleShores.proper,
    ``FourColor.TwoTipHatChordShores.supplied,
    ``FourColor.TwoTipHatChordControl.supplied,
    ``FourColor.TwoTipHatChordControl.unfilled_cycle,
    ``FourColor.TwoTipHatChordControl.actualShoreSupply]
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
    unless env.contains root do throwError m!"Missing attachment-cut root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden attachment-cut dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.TwoTipHatChordShores.supplied then
      for required in [``FourColor.TwoTipHatChordSupply.supplied,
          ``FourColor.TwoTipHatChordSupply.exact_contacts,
          ``FourColor.NativeSphericalCycleCut.exists_cut,
          ``FourColor.InducedFiveCycleShores.connected,
          ``FourColor.InducedFiveCycleShores.proper,
          ``FourColor.CycleFaceShores.intersection,
          ``FourColor.CycleFaceShores.no_cross] do
        unless seen.contains required do
          throwError m!"Missing actual source cut dependency: {required}"
    if root == ``FourColor.TwoTipHatChordControl.actualShoreSupply then
      for required in [``FourColor.TwoTipDistinctRecognition.form,
          ``FourColor.TwoTipDistinctRecognition.boundary_reading,
          ``FourColor.TwoTipDistinctControl.no_induced_four_cycle,
          ``FourColor.TwoTipHatChordShores.supplied] do
        unless seen.contains required do
          throwError m!"Missing physical attachment-cut consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected attachment-cut axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Attachment-cut supply: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. Every actual ordinary attachment edge \
    supplies a hub quadrilateral or an induced hub pentagon. In the latter \
    case geometry gives proper connected actual vertex shores with the exact \
    five-port intersection and no cross edge. Selected rigid hats exclude a \
    degree-five filling of the pentagon. The physical distinct-extra \
    obstruction consumes this uniform law. Smaller spherical cap admission, \
    strict cap dart bounds, complete compatible colouring reconstruction and \
    the universal induction remain separate open obligations."
