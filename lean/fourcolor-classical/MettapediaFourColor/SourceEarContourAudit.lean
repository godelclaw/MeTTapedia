import MettapediaFourColor.SourceEarBoundaryContour
import Lean.Util.CollectAxioms

/-! Audit of the geometrically supplied complete original ear contour. -/
open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceBoundaryBalance.balance,
    ``FourColor.SourceIndependentStar.bound,
    ``FourColor.SourceFacePackingEquality.endpoint_injective,
    ``FourColor.SourcePackedFrontier.off_selected,
    ``FourColor.SourcePackedFrontier.source_injective,
    ``FourColor.SourcePackedFrontier.target_injective,
    ``FourColor.SourceEarBoundaryUnbranched.supplied,
    ``FourColor.SourceFaceStarConnectivity.supplied,
    ``FourColor.SourceRegionFaceConnectivity.preconnected,
    ``FourColor.SourceExteriorFaceConnectivity.connected,
    ``FourColor.SourceEarFaceShores.supplied,
    ``FourColor.SourceBoundaryCycles.isCycles,
    ``FourColor.SourceBoundaryCycles.length,
    ``FourColor.SourceBoundaryContour.constant_on_shore,
    ``FourColor.SourceBoundaryContour.supplied,
    ``FourColor.SourceEarBoundaryContour.for_form,
    ``FourColor.SourceEarBoundaryContour.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.SourceRegionDensity.colourable_or_bound,
    `FourColor.NativeFivePortSourceColouring.colourable_of_cut,
    `FourColor.NativeSevenOdd.colourable,
    `FourColor.EulerianSimpleColouring.three_colourable,
    `FourColor.EulerianSimpleColouring.four_colourable]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing theorem: {root}"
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
    let mut required : List Name := []
    if root == ``FourColor.SourceBoundaryContour.supplied then
      required := [``FourColor.SourceBoundaryCycles.isCycles,
        ``FourColor.SourceBoundaryContour.constant_on_shore,
        ``GoertzelV24WalkFaceParityCut.exists_orbitFaceLabeling_ne_alpha_iff_mem_edges_of_isTrail]
    if root == ``FourColor.SourceEarBoundaryContour.for_form then
      required := [``FourColor.SourceEarBoundaryUnbranched.supplied,
        ``FourColor.SourceEarFaceShores.supplied,
        ``FourColor.SourceBoundaryContour.supplied,
        ``FourColor.SourceBoundaryCycles.length,
        ``FourColor.SourceEarBoundaryNormal.cut_endpoints]
    if root == ``FourColor.SourceEarBoundaryContour.supplied then
      required := [``FourColor.NativeEarBatch.supplied,
        ``FourColor.SourceEarBoundaryContour.for_form,
        ``FourColor.SourceBoundaryBalance.balance,
        ``FourColor.SourceIndependentStar.bound,
        ``FourColor.SourceRegionFaceConnectivity.preconnected,
        ``FourColor.SourceExteriorFaceConnectivity.connected]
    for name in required do
      unless seen.contains name do
        throwError m!"Missing actual boundary geometry in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Complete original ear contour: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Tight independent \
    packing and source degrees force unique frontier exits. Original region \
    and exterior geometry connect both actual facial shores. A spherical \
    face potential forces their complete frontier onto one simple source \
    cycle of length twice the ear count. Every edge joins an actual original \
    selected ear and the old core. The actual ear batch is supplied. No \
    colouring theorem, original certificate, discharging, minimality or \
    recursive colouring input occurs. A compatible decreasing repair and \
    complete five/six induction remain open."

#check FourColor.SourceEarBoundaryContour.supplied
