import Mettapedia.GraphTheory.FourColor.OpenTangleExteriorCutTransfer
import Lean.Util.CollectAxioms

/-! Dependency audit of exterior-supported cut transport and its actual
closed-component consumer under the literal six-port replacement. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``OpenTangleExteriorCutTransfer.cutSize_iso, []),
    (``OpenTangleExteriorCutTransfer.boundary_card_eq_cutSize, []),
    (``OpenTangleExteriorCutTransfer.exterior_boundary_card,
      [``BoundarySmallCutProfile.cutSize_glue,
       ``GoertzelV24CompositeSeamMultigraph.compositeIso,
       ``GoertzelV24CompositeSeamMultigraph.edgeEquiv,
       ``OpenTangleExteriorCutTransfer.boundary_card_eq_cutSize]),
    (``OpenTangleExteriorCutTransfer.exterior_boundary_card_eq,
      [``OpenTangleExteriorCutTransfer.exterior_boundary_card]),
    (``OpenTangleExteriorCutTransfer.image_exteriorShore, []),
    (``OpenTangleExteriorCutTransfer.l0_exterior_boundary_card_eq,
      [``OpenTangleExteriorCutTransfer.exterior_boundary_card_eq]),
    (``OpenTangleExteriorCutTransfer.closed_component_supported,
      [``L0ClosedComponentSupply.source_edge_surjective]),
    (``OpenTangleExteriorCutTransfer.closed_component_junction_cut_transfer,
      [``OpenTangleExteriorCutTransfer.l0_exterior_boundary_card_eq,
       ``OpenTangleExteriorCutTransfer.closed_component_supported,
       ``L0ClosedCycleSourceLift.closed_component_is_single_source_switch])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData]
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
  logInfo m!"Exterior cut transfer: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Arbitrary open cores preserve each exterior-supported \
    shore's exact edge-boundary count. The literal L0 closed-component junction \
    consumer retains the complete source colouring and actual components; \
    no facial-length, successful-selection or global-cut-lifting claim."
