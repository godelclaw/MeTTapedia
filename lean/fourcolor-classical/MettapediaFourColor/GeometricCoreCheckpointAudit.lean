import MettapediaFourColor.BoundaryCornerSupply
import MettapediaFourColor.NeutralStripTransition
import MettapediaFourColor.PentagonalConeBoundary
import MettapediaFourColor.SeparatedPaletteSupply
import MettapediaFourColor.PaletteJunctionContract
import MettapediaFourColor.JunctionCoordinateArcs
import MettapediaFourColor.TriangularStripConcatenation
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.BoundaryCornerExchange.supplied_target,
    ``FourColor.BoundaryCornerExchange.independent,
    ``FourColor.BoundaryCornerExchange.proper,
    ``FourColor.BoundaryCornerExchange.unchanged,
    ``FourColor.BoundaryCornerSupply.supplied_corner,
    ``FourColor.BoundaryCornerSupply.spherical_corner,
    ``FourColor.NeutralStripTransition.colouring,
    ``FourColor.NeutralStripTransition.original,
    ``FourColor.NeutralStripTransition.neutral,
    ``FourColor.NeutralStripTransition.rails,
    ``FourColor.PentagonalConeColouring.colouring,
    ``FourColor.PentagonalConeColouring.horizontal,
    ``FourColor.PentagonalConeColouring.vertical,
    ``FourColor.PentagonalConeColouring.diagonal,
    ``FourColor.PentagonalConeColouring.rays,
    ``FourColor.PentagonalConeColouring.port_contract,
    ``FourColor.PentagonalConeColouring.outside_slit,
    ``FourColor.PentagonalConeColouring.apex_neighbours,
    ``FourColor.PentagonalConeColouring.neighbours_distinct,
    ``FourColor.PaletteBoundaryInterpolation.adjacent_palettes,
    ``FourColor.PaletteBoundaryInterpolation.layered,
    ``FourColor.PaletteBoundaryInterpolation.colouring,
    ``FourColor.PaletteBoundaryInterpolation.two_domains,
    ``FourColor.SeparatedPaletteRepair.different_supports,
    ``FourColor.SeparatedPaletteRepair.colouring,
    ``FourColor.SeparatedPaletteRepair.boundary_contract,
    ``FourColor.SeparatedPaletteSupply.between_components,
    ``FourColor.SeparatedPaletteSupply.supplied_separation,
    ``FourColor.SeparatedPaletteSupply.colouring,
    ``FourColor.SeparatedPaletteSupply.boundary_contract,
    ``FourColor.PaletteWordRepair.neighbouring_prefixes,
    ``FourColor.PaletteWordRepair.colouring,
    ``FourColor.PaletteWordRepair.boundary_contract,
    ``FourColor.TriangularPaletteLayers.lipschitz,
    ``FourColor.TriangularPaletteLayers.separate,
    ``FourColor.PaletteJunction.source,
    ``FourColor.PaletteJunction.exterior_contract,
    ``FourColor.PaletteJunction.finish,
    ``FourColor.PaletteJunction.coreColouring,
    ``FourColor.PaletteJunction.adapter,
    ``FourColor.PaletteJunction.adapter_start,
    ``FourColor.PaletteJunction.adapter_end,
    ``FourColor.PaletteJunction.boundary_checked,
    ``FourColor.PaletteJunction.core_exterior,
    ``FourColor.PaletteJunction.joint_repair,
    ``FourColor.JunctionCoordinateArcs.coordinate_complete_arcs,
    ``FourColor.JunctionCoordinateArcs.coordinate_iff,
    ``FourColor.TriangularStripConcatenation.colouring,
    ``FourColor.TriangularStripConcatenation.left_value,
    ``FourColor.TriangularStripConcatenation.right_value]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.MinimalExceptionalEmbedding,
    `FourColor.JunctionFiveData.witnessCode, `FourColor.JunctionFiveData.requiredCode,
    `FourColor.JunctionFiveChecked, `FourColor.JunctionFive.witness,
    `FourColor.JunctionFive.colouring, `FourColor.JunctionFive.joint_repair,
    `FourColor.JunctionArmGraph.colouring, `FourColor.JunctionArmGraph.arc_distinct]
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
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Geometric core investigation: surviving constructive results: \
    {roots.length} roots; {all.toList.length} declarations."
