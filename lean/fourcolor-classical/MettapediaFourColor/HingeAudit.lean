import MettapediaFourColor.HingeWide
import MettapediaFourColor.FiveRingNative
import MettapediaFourColor.HingeSixNative
import MettapediaFourColor.HingeEarRecognition
import MettapediaFourColor.HingeRoutes
import Lean.Util.CollectAxioms

/-! Audit the hinge and its spherical applications independently of the catalogue. -/

open Lean Elab Command
open FourColor

private def originalCertificate : Name → Bool
  | .str stem "reducible" =>
    stem.toString.startsWith "FourColor.Bulk.Cfg" || stem.toString.startsWith "FourColor.Bulk.Hyb"
  | _ => false

run_cmd do
  let env ← getEnv
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfigs, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.theDrules, `FourColor.baseDrules, `FourColor.redpartSound_theRedpart,
    `FourColor.P2Replay62, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mustUse : List (Name × List Name) := [
    (``HingeCylinder.History.realize_step, [``HingeCylinder.History.presentation,
      ``HingeCylinder.advance]),
    (``HingeCylinder.History.reorder, [``HingeCylinder.History.rebuild,
      ``HingeCylinder.History.interval, ``HingeCylinder.History.support]),
    (``HingeCylinder.History.turn_test, [``HingeCylinder.History.turns,
      ``TriangleHinge.switch_iff, ``HingeCylinder.live, ``HingeCylinder.History.answers_iff]),
    (``HingeCylinder.History.exact_observer, [``HingeCylinder.History.distinguish,
      ``HingeCylinder.History.answers_iff, ``HingeCylinder.History.support]),
    (``HingeCylinder.History.all_orders, [``HingeCylinder.History.from_empty,
      ``HingeCylinder.History.native, ``HingeCylinder.realize, ``HingeCylinder.ready]),
    (``HingeCylinder.History.pole_invisible, [``HingeCylinder.History.distinguish,
      ``HingeCylinder.History.sufficient, ``HingeCylinder.simultaneous]),
    (``HingeCylinder.OneEar.detects, [``HingeCylinder.OneEar.exact,
      ``HingeCylinder.OneEar.index_eq, ``RotationMatch.exact_root]),
    (``HingeCylinder.OneEar.reduce, [``HingeCylinder.ear_descent, ``HingeCylinder.lift,
      ``RotationMatch.adjacent, ``StellationRecognition.old_adj,
      ``RotationMatch.exact_root, ``RotationMatch.transfer, ``RotationMatch.reflected]),
    (``HingeCylinder.OneEar.colourable, [``HingeCylinder.OneEar.reduce,
      ``HingeCylinder.witness, ``HingeCylinder.realize, ``HingeCylinder.ready]),
    (``RotationMatch.exact_root, [``RotationMatch.found,
      ``RotationMatch.spread, ``RotationMatch.accepts]),
    (``RotationMatch.unique, [``RotationMatch.spread]),
    (``RotationMatch.aligned_face, []),
    (``HingeCylinder.recognized_iff, [``HingeCylinder.height_eq, ``RotationMatch.reflected,
      ``RotationMatch.vertices, ``RotationMatch.exact_root]),
    (``HingeCylinder.detects, [``HingeCylinder.recognized_iff, ``HingeCylinder.realize]),
    (``HingeCylinder.recognized_full, [``HingeCylinder.full, ``HingeCylinder.measured,
      ``HingeCylinder.witness, ``RotationMatch.degree, ``RotationMatch.transfer,
      ``RotationMatch.exact_root, ``HingeCylinder.ready]),
    (``HingeCylinder.recognized_short, [``HingeCylinder.short, ``HingeCylinder.measured,
      ``RotationMatch.exact_root, ``RotationMatch.transfer, ``HingeCylinder.lift,
      ``HingeCylinder.ear_descent]),
    (``HingeCylinder.incompatible, [``HingeCylinder.recognized_full,
      ``HingeCylinder.recognized_short]),
    (``SixRing.Native.straight, [``FiveRingReturn.StraightCycle.distinct,
      ``NativeFourCycleChord.four_cycle_chord, ``SixRing.Native.five_six,
      ``SixRing.short_chord, ``SixRing.skip_three, ``NativeFaceCorners.triangle_facial,
      ``SixRing.Native.strict_drop, ``SixRing.Native.reconstruct,
      ``HexagonTriangleFilling.central, ``SixRing.Disk.aligned,
      ``SixRing.bridge, ``SixRing.both, ``SixRing.pulse, ``SixRing.Caps.assembleCaps,
      ``CappedBand.assembleRows]),
    (``SixRing.Native.geometry, [``PolygonHole.Program.fill_spherical]),
    (``SixRing.Native.total, [``SixRing.Disk.darts, ``NativeBandSource.actual_source_darts]),
    (``FiveRingReturn.Wide.one_row_fails, [``FiveRingReturn.Wide.obstruct,
      ``FiveRingReturn.Wide.carries, ``FiveRingReturn.Wide.propagate]),
    (``TriangleHinge.read_step, [``TriangleHinge.read_name]),
    (``TriangleHinge.shared, [``TriangleHinge.classify, ``TriangleHinge.restore]),
    (``HingeFive.sharp, [``HingeFive.necessary, ``HingeFive.attained, ``CylinderDarts.geometry]),
    (``FiveRingReturn.native_lift, [``FiveRingReturn.Loop.from_one,
      ``FiveRingReturn.normal, ``HingeFive.shift, ``NativeBandSource.originalHom]),
    (``FiveRingReturn.strict_drop, [``FiveRingReturn.dart_saving]),
    (``FiveRingReturn.smaller_geometry, [``CappedBand.geometry]),
    (``FiveRingReturn.Loop.sharp, [``FiveRingReturn.triangle]),
    (``FiveRingReturn.Ports.insert_rows, [``FiveRingReturn.Loop.arbitrary]),
    (``FiveRingReturn.Loop.capped, [``FiveRingReturn.Loop.sharp,
      ``FiveCylinderPalette.assemble, ``FiveCylinderPalette.fits]),
    (``FiveRingReturn.Straight.reduce, [``FiveRingReturn.Straight.cells,
      ``FiveRingReturn.StraightCycle.distinct, ``NativeFaceCorners.triangle_facial,
      ``FiveRingReturn.FanNative.reduce]),
    (``FiveRingReturn.FanNative.reduce, [``FiveRingReturn.FanCaps.supply,
      ``FiveRingReturn.FanNative.strict_drop, ``FiveRingReturn.FanNative.reconstruct,
      ``CappedBand.assembleRows, ``FiveRingReturn.FanDisk.spherical,
      ``FiveRingReturn.FanDisk.root_adjacent]),
    (``FiveRingReturn.FanNative.reconstruct, [``FiveRingReturn.Fan.bridge,
      ``FiveRingReturn.Fan.pulse, ``FiveRingReturn.assembleCaps, ``NativeBandSource.originalHom]),
    (``FiveRingReturn.FanNative.geometry, [``FanHoleStar.sphere_filled]),
    (``FiveRingReturn.FanNative.total, [``FiveRingReturn.FanDisk.darts,
      ``NativeBandSource.actual_source_darts]),
    (``HingeFive.disjoint, []),
    (``HingeFive.necessary, [``HingeFive.chain, ``HingeFive.mode, ``TriangleHinge.switch_iff]),
    (``HingeFive.attained, [``HingeFive.proper, ``HingeFive.chain, ``HingeFive.injective]),
    (``HingeCylinder.transport, [``HingeCylinder.simultaneous, ``HingeCylinder.ready]),
    (``HingeCylinder.realize, [``HingeCylinder.advance, ``TriangularFlip.flipped_spherical,
      ``TriangularFlipSimplicity.simple, ``HingeCylinder.fresh]),
    (``HingeCylinder.five_six, [``HingeCylinder.measured, ``HingeCylinder.full,
      ``HingeCylinder.telescoping, ``HingeCylinder.realize, ``HingeCylinder.ready,
      ``TriangleHinge.restore]),
    (``HingeCylinder.auxiliary, [``HingeCylinder.short, ``HingeCylinder.realize,
      ``HingeCylinder.lift, ``HingeCylinder.ear_descent, ``SelectedFaceInsertions.sphere,
      ``TriangleHinge.switch_iff])]
  let roots := mustUse.map Prod.fst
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
        if originalCertificate name || forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FiveRingReturn.native_lift || root == ``FiveRingReturn.FanNative.reduce then
      for old in [``FiveRingReturn.transport, ``FiveRingReturn.six] do
        if seen.contains old then throwError m!"Unexpected routing dependency {old}"
    for (consumer,dependencies) in mustUse do
      if consumer == root then
        for dependency in dependencies do
          unless seen.contains dependency do
            throwError m!"Missing required dependency in {root}: {dependency}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Hinges: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only."
