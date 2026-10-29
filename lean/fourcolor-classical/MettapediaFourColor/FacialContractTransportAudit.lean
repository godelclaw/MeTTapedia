import MettapediaFourColor.FacialContractTransportNative
import Lean.Util.CollectAxioms

/-!
# Audit actual contraction-source transport and its spherical consumers

The roots use complete contract assignments, physically supplied facial
stars and a common exterior component history. No reference reducibility
certificate or completed Four Colour endpoint is used. Endpoint contract
transport remains distinct from an independent finishing law.
-/

open Lean Elab Command FourColor

private def transportClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        todo := info.getUsedConstantsAsSet.toList ++ todo
  return seen

run_cmd do
  let env ← getEnv
  let generic := [``FacialContractTransport.restrict_history,
    ``FacialContractTransport.witness_history, ``FacialContractTransport.closeContract,
    ``FacialContractTransport.normalize, ``FacialContractTransport.path_peeling,
    ``FacialContractTransport.through_peeling]
  let consumers := [``FacialContractTransportNative.Degree7.transport,
    ``FacialContractTransportNative.Degree8.transport]
  let controls := [``FacialContractTransportNative.Degree7.hub_degree,
    ``FacialContractTransportNative.Degree7.source_transports,
    ``FacialContractTransportNative.Degree7.no_fixed_exterior,
    ``FacialContractTransportNative.Degree8.hub_degree,
    ``FacialContractTransportNative.Degree8.source_transports,
    ``FacialContractTransportNative.Degree8.no_fixed_exterior]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.reducible_all,
    `FourColor.ClassicalAssembly.no_minimalCounterExample,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.FanComplete, `FourColor.FanDegreeComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in generic ++ consumers ++ controls do
    let seen := transportClosure env root
    for name in seen.toList do
      all := all.insert name
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    if consumers.contains root then
      let geometry : List Name := if root == consumers.head! then
          [``FacialContractTransportNative.Degree7.path_degrees,
           ``FacialContractTransportNative.Degree7.path_simple,
           ``FacialContractTransportNative.Degree7.triangular,
           ``FacialContractTransportNative.Degree7.planar,
           ``FacialContractTransportNative.Degree7.connected]
        else
          [``FacialContractTransportNative.Degree8.path_degrees,
           ``FacialContractTransportNative.Degree8.path_simple,
           ``FacialContractTransportNative.Degree8.triangular,
           ``FacialContractTransportNative.Degree8.planar,
           ``FacialContractTransportNative.Degree8.connected]
      for required in geometry ++ [``FacialContractTransport.puncture,
          ``FacialContractTransport.through_peeling, ``FacialContractTransport.path_peeling,
          ``FacialContractTransport.normalize, ``FacialContractTransport.closeContract,
          ``FacialContractTransport.witness_history, ``FacialContractTransport.restrict_history,
          ``FacialHoleRouting.Peeling.route, ``FacialHoleMobility.five,
          ``FacialStripRouting.star] do
        unless seen.contains required do
          throwError m!"Missing physical or geometric dependency in {root}: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Contraction transport: 6 structural roots, 2 universal native consumers, \
    6 geometry/source/obstruction controls; {all.toList.length} declarations; \
    standard axioms; zero original configuration certificates or complete endpoints."
