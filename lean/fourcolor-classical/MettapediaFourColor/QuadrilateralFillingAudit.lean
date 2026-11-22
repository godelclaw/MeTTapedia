import MettapediaFourColor.TwoTipPinchedFilling
import Lean.Util.CollectAxioms

/-! Audit of structural quadrilateral filling and both actual cap interpretations. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.QuadrilateralHoleFilling.distinct,
    ``FourColor.QuadrilateralHoleFilling.sphere,
    ``FourColor.QuadrilateralHoleFilling.dart_count,
    ``FourColor.QuadrilateralHoleFilling.adjacency,
    ``FourColor.QuadrilateralHoleFilling.diagonal,
    ``FourColor.QuadrilateralHoleFilling.degree_balance,
    ``FourColor.QuadrilateralHoleFilling.retainedColouring,
    ``FourColor.TwoTipPinchedCone.sphere,
    ``FourColor.TwoTipPinchedCone.model_edges,
    ``FourColor.TwoTipPinchedCone.shore_edges,
    ``FourColor.TwoTipPinchedFilling.iso,
    ``FourColor.TwoTipPinchedFilling.sphere,
    ``FourColor.TwoTipPinchedFilling.darts,
    ``FourColor.TwoTipPinchedFilling.transport,
    ``FourColor.TwoTipPinchedFilling.shoreColour]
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
    unless env.contains root do throwError m!"Missing quadrilateral filling root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden quadrilateral filling dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.QuadrilateralHoleFilling.sphere then
      for required in [``FourColor.TriangularFlip.flipped_spherical,
          ``FourColor.NativeThreeStar.sphere_reduced] do
        unless seen.contains required do
          throwError m!"Missing actual flip or star deletion: {required}"
    if root == ``FourColor.TwoTipPinchedFilling.iso then
      for required in [``FourColor.QuadrilateralHoleFilling.adjacency,
          ``FourColor.TwoTipPinchedCone.model_edges] do
        unless seen.contains required do
          throwError m!"Missing complete cap interpretation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected quadrilateral filling axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Quadrilateral filling: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. Actual four-valent cone stars \
    supply a spherical diagonal filling with six fewer darts and complete \
    retained witnesses. Both physical diagonal caps are whole-graph \
    instances of this operation. Universal source cap supply, native \
    resource admission and the full five/six induction remain open."

#check FourColor.QuadrilateralHoleFilling.adjacency
#check FourColor.TwoTipPinchedFilling.iso
