import MettapediaFourColor.CoreFourValentSupply
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CycleFaceShores.constant,
    ``FourColor.CycleFaceShores.intersection,
    ``FourColor.CycleFaceShores.no_cross,
    ``FourColor.CycleFaceShores.proper_split,
    ``FourColor.BlockedCoreTriangle.neighbour_injective,
    ``FourColor.BlockedCoreTriangle.supplied_cut,
    ``FourColor.CoreCliqueShore.neighbourEquiv,
    ``FourColor.CoreCliqueShore.degree,
    ``FourColor.CoreCliqueShore.remote_minimum,
    ``FourColor.CoreCliqueShore.remote_fives,
    ``FourColor.CoreTriangleSplitReduction.supplied,
    ``FourColor.CoreFourValentSupply.supplied]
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
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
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
    if root == ``FourColor.BlockedCoreTriangle.supplied_cut then
      for required in [``FourColor.NativeSphericalCycleCut.exists_cut,
        ``FourColor.CycleFaceShores.constant,
        ``FourColor.CycleFaceShores.proper_split,
        ``FourColor.SphericalTriangleCuts.shore_spheres,
        ``FourColor.CliqueShoreGeometry.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing actual face cut, native shore geometry or descent: {required}"
    if root == ``FourColor.CoreTriangleSplitReduction.supplied then
      for required in [``FourColor.BlockedCoreTriangle.supplied_cut,
        ``FourColor.CoreCliqueShore.remote_minimum,
        ``FourColor.CoreCliqueShore.remote_fives,
        ``FourColor.IntrinsicSphericalAssembly.reconstruct,
        ``FourColor.CliqueSeparatorColouring.align] do
        unless seen.contains required do
          throwError m!"Missing inherited core budget or joint complete reconstruction: {required}"
    if root == ``FourColor.CoreFourValentSupply.supplied then
      for required in [``FourColor.SphericalSixStarSupply.curvature,
        ``FourColor.CoreFringeCurvature.remote_budget,
        ``FourColor.BlockedCoreTriangle.supplied_cut] do
        unless seen.contains required do
          throwError m!"Missing Euler supply or actual blocked-fold alternative: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Core fold-or-cut: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Actual face observations supply a native separator; \
    both smaller shores retain the core domain and compose whole colourings. \
    Minimum-four simple sources supply a legal core pair or such a cut. \
    General native normalization, degree-three moves and source entry remain open."
