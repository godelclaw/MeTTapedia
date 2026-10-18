import Mettapedia.GraphTheory.FourColor.L0OriginalMinimumSupply
import Lean.Util.CollectAxioms

/-! Dependency audit of essential-exchange supply from the original
endpoint-simple spherical cubic cyclic-five pentagon-pair map. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0OriginalMinimumSupply.seam_endpoint_injective,
      [``L0ExteriorConnectivity.seam_adj_iff,
       ``L0ExteriorConnectivity.core_adj]),
    (``L0OriginalMinimumSupply.smaller_primalDart_injective,
      [``L0OriginalMinimumSupply.seam_endpoint_injective,
       ``GoertzelV24RotationSystemPrimalGraphBacking.primalDart_injective]),
    (``L0OriginalMinimumSupply.smaller_simple,
      [``L0OriginalMinimumSupply.smaller_primalDart_injective,
       ``PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive]),
    (``L0OriginalMinimumSupply.connected_map, []),
    (``L0OriginalMinimumSupply.physical_mate_map,
      [``L0OriginalMinimumSupply.connected_map,
       ``GoertzelV24PortTanglePhysicalKempeClosure.physicalMate_eq_iff_of_active]),
    (``L0OriginalMinimumSupply.coreIso,
      [``OpenTangleIsomorphism.ofRetainedDarts]),
    (``L0OriginalMinimumSupply.coreBoundaryData,
      [``L0OriginalMinimumSupply.coreIso,
       ``FullereneL0Geometry.tree_return,
       ``OpenTangleVertexSideReturn.returnCode_eq]),
    (``L0OriginalMinimumSupply.exteriorIso,
      [``L0SewnShoreIso.iso]),
    (``L0OriginalMinimumSupply.exterior_noncrossing,
      [``L0OriginalMinimumSupply.coreBoundaryData,
       ``L0OriginalMinimumSupply.physical_mate_map,
       ``ComplementaryShoreKempeNoncrossing.physical_mate_in_opposite_coordinates,
       ``GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided]),
    (``L0OriginalMinimumSupply.original_trapped_class_supplies_essential_escaping_exchange,
      [``L0ExteriorConnectivity.smaller_geometry,
       ``L0OriginalMinimumSupply.smaller_simple,
       ``L0OriginalMinimumSupply.exterior_noncrossing,
       ``L0MinimumMarkedRegion.trapped_class_supplies_essential_escaping_exchange])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0NativeShoreGeometry,
    `Mettapedia.GraphTheory.FourColor.L0NativeCyclicShoreGeometry,
    `Mettapedia.GraphTheory.FourColor.L0MinimumGraphPath.trapped_class_supplies_aligned_pair_or_larger_minimum,
    `Mettapedia.GraphTheory.FourColor.L0MinimumEndFaces.trapped_class_supplies_position_or_larger_minimum]
  let mut all : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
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
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Original L0 minimum supply: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. The original simple spherical cubic cyclic-five map \
    supplies smaller endpoint simplicity, connectedness, spherical geometry, \
    two-sidedness, physical noncrossing and an essential escaping exchange. \
    No smaller facial-length guard, native three-connectivity assumption, \
    favourable exchange selector, classical complete theorem or bulk repair \
    data is used. Successful repair remains open."
