import MettapediaFourColor.NativeAntipodalPentacaps
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativePentagonalCutPurity.same_source_face,
    ``FourColor.NativePentagonalCutPurity.star_side_eq,
    ``FourColor.NativePentagonalCutPurity.cap_card,
    ``FourColor.NativePentagonalCutPurity.cap_five,
    ``FourColor.NativePentagonalCutPurity.cap_on_side,
    ``FourColor.NativeAntipodalPentacaps.centre_on_shore,
    ``FourColor.NativeAntipodalPentacaps.caps_of_cut,
    ``FourColor.NativeAntipodalPentacaps.from_unfilled]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.NativePentacapReduction,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.InducedFiveCycleFilling, `FourColor.InducedFiveCycleShore,
    `FourColor.InducedFiveCycleCrossings,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample"),
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeAntipodalPentacaps.from_unfilled then
      for required in [``FourColor.NativeFiveShoreFilling.unfilled_large_shores,
        ``FourColor.ExactFiveTerminalPeeling.reaches_five,
        ``FourColor.ExactFiveTerminalPeeling.Chain.last_peel,
        ``FourColor.ExactFiveTerminalPeeling.Chain.mono,
        ``FourColor.NativeFifteenPentagons.original_face,
        ``FourColor.NativePentagonalCutPurity.star_side_eq,
        ``FourColor.NativePentagonalCutPurity.cap_on_side,
        ``FourColor.NativePentagonalCutPurity.cap_card,
        ``FourColor.SphericalSixStarSupply.defects_twelve] do
        unless seen.contains required do
          throwError m!"Missing actual antipodal source dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native antipodal pentacaps: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Both actual \
    terminal shores supply disjoint complete caps, exhausting all twelve \
    source defects. No colouring, finite repair base, discharging or minimality."
