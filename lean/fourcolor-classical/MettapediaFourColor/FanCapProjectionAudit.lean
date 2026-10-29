import MettapediaFourColor.FanConservedCapConsumers
import Lean.Util.CollectAxioms

/-!
# Audit the conserved-block law and native fan cap projection

Contraction assignments and ordered traces are interpreted directly.
The joint-switch controls retain one specified chromogram. Their hypotheses
are not identified with arbitrary physical exterior component matchings.
No complete theorem or original configuration repair certificate is used.
-/

open Lean Elab Command FourColor

private def capClosure (env : Environment) (root : Name) : NameSet := Id.run do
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
  let structural := [``KempeConservedBlock.single_crossing_changes_sum,
    ``KempeConservedBlock.chords_separated, ``KempeConservedBlock.swap_matches_of_separated,
    ``KempeConservedBlock.swap_matches, ``KempeConservedBlock.swap_mem,
    ``KempeConservedBlock.permute_mem,``KempeConservedFiber.restrict_matching,
    ``KempeConservedFiber.fiber_closed,
    ``FanCapProjection.middle_sum, ``FanCapProjection.zero_gap_iff,
    ``FanCapProjection.word_decomposition, ``FanCapProjection.cap_word,
    ``FanCapProjection.project, ``FanCapProjection.source_cap, ``FanCapProjection.source_avoids]
  let consumers := [``FanCapProjectionNative.Degree7.cap,``FanCapProjectionNative.Degree8.cap,
    ``FanConservedCapConsumers.Degree7.joint_answer,``FanConservedCapConsumers.Degree8.joint_answer,
    ``FanConservedCapConsumers.Degree7.fixed_cap_fiber,
    ``FanConservedCapConsumers.Degree8.fixed_cap_fiber]
  let controls := [``FanCapProjection.interior_degrees,
    ``FanCapProjectionNative.Degree7.exact_boundary,``FanCapProjectionNative.Degree8.exact_boundary,
    ``FanCapProjectionNative.Degree7.zero_gap,``FanCapProjectionNative.Degree8.zero_gap,
    ``FanCapProjectionNative.Degree7.source_cap_proper,
    ``FanCapProjectionNative.Degree8.source_cap_proper,
    ``FanCapProjectionNative.Degree7.no_fixed_boundary,
    ``FanCapProjectionNative.Degree8.no_fixed_boundary,
    ``FanConservedCapConsumers.Degree7.cap_retained,
    ``FanConservedCapConsumers.Degree8.cap_retained,
    ``FanConservedCapConsumers.Degree7.middle_changed,
    ``FanConservedCapConsumers.Degree8.middle_changed,
    ``FanCapProjectionNative.ConservationControl.not_conserved,
    ``FacialContractTransportNative.Degree7.planar,``FacialContractTransportNative.Degree8.planar,
    ``FacialContractTransportNative.Degree7.triangular,
    ``FacialContractTransportNative.Degree8.triangular,
    ``FacialContractTransportNative.Degree7.hub_degree,
    ``FacialContractTransportNative.Degree8.hub_degree]
  let forbidden := [`sorryAx,`Lean.ofReduceBool,`FourColor.Bulk,
    `FourColor.cfred,`FourColor.reducible_all,`FourColor.fourColorTheorem,
    `FourColor.ClassicalAssembly,`FourColor.CompositionalComplete,
    `FourColor.WheelComplete,`FourColor.SkeletonComplete,`FourColor.FanComplete,
    `FourColor.FanDegreeComplete,`FourColor.WheelRepairData,`FourColor.ExceptionalRepairData]
  let allowed := [``propext,``Classical.choice,``Quot.sound]
  let mut all : NameSet := {}
  for root in structural ++ consumers ++ controls do
    let seen := capClosure env root
    for name in seen.toList do
      all := all.insert name
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    if consumers.take 2 |>.contains root then
      for required in [``FanCapProjection.cap_word,``FanCapProjection.zero_gap_iff,
          ``FanCapProjection.source_cap,``FanCapProjection.project] do
        unless seen.contains required do
          throwError m!"Missing joint source interpretation in {root}: {required}"
    if (consumers.drop 2).take 2 |>.contains root then
      for required in [``KempeConservedBlock.chords_separated,
          ``KempeConservedBlock.swap_matches_of_separated,``KempeConservedBlock.swap_matches] do
        unless seen.contains required do
          throwError m!"Missing conserved matching dependency in {root}: {required}"
    if consumers.drop 4 |>.contains root then
      for required in [``KempeConservedFiber.fiber_closed,``KempeConservedFiber.restrict_matching,
          ``KempeConservedBlock.permute_mem,``KempeConservedBlock.chords_separated] do
        unless seen.contains required do
          throwError m!"Missing fixed-cap witness dependency in {root}: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Fan cap projection: 15 structural roots, 6 consumers, 20 controls; \
    {all.toList.length} declarations; standard axioms; \
    zero original certificates or complete endpoints."
