import Mettapedia.GraphTheory.FourColor.StoppedRowResidualGeometry
import Lean.Util.CollectAxioms

/-! The literal large deletion has its own geometry proof. Its dependency
closure excludes all supplied colouring and repair consumers and complete
Four Colour endpoints. The reusable face and parent arguments are required.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``CubicRotationGeometryLabels.connected_of_rank, []),
    (``CubicRotationGeometryLabels.code_rotationCyclic, []),
    (``StoppedRowResidualGeometry.Source.face_count,
      [``CubicRotationGeometryLabels.FaceReading.face_count,
       ``StoppedRowResidualGeometry.Source.faces_checked]),
    (``StoppedRowResidualGeometry.Source.connected,
      [``CubicRotationGeometryLabels.connected_of_rank,
       ``StoppedRowResidualGeometry.Source.parent_checked]),
    (``StoppedRowResidualGeometry.Source.map_class,
      [``CubicRotationGeometryLabels.FaceReading.bridgeFree,
       ``StoppedRowResidualGeometry.Source.euler]),
    (``StoppedRowResidualGeometry.Source.fullerene,
      [``CubicRotationGeometryLabels.FaceReading.fullerene,
       ``StoppedRowResidualGeometry.Source.face_sizes_checked]),
    (``StoppedRowResidualGeometry.Smaller.face_count,
      [``CubicRotationGeometryLabels.FaceReading.face_count,
       ``StoppedRowResidualGeometry.Smaller.faces_checked]),
    (``StoppedRowResidualGeometry.Smaller.connected,
      [``CubicRotationGeometryLabels.connected_of_rank,
       ``StoppedRowResidualGeometry.Smaller.parent_checked]),
    (``StoppedRowResidualGeometry.Smaller.map_class,
      [``CubicRotationGeometryLabels.FaceReading.bridgeFree,
       ``StoppedRowResidualGeometry.Smaller.euler]),
    (``StoppedRowResidualGeometry.Smaller.fullerene,
      [``CubicRotationGeometryLabels.FaceReading.fullerene,
       ``StoppedRowResidualGeometry.Smaller.face_sizes_checked]),
    (``StoppedRowResidualGeometry.literal_class_preservation,
      [``StoppedRowCommandConsumers.Residual228.literal_deletion,
       ``StoppedRowResidualGeometry.Source.map_class,
       ``StoppedRowResidualGeometry.Smaller.map_class])]
  let forbidden : List Name := [
    `FourColor, `MettapediaFourColor, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.DualTruncateResidualCertificates.Residual2.target_tait,
    `Mettapedia.GraphTheory.FourColor.DualTruncateResidualCertificates.Residual2.source_word_proper,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.smaller_proper,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.smaller_tait,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage1,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage2,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.reconstructed_tait,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.repair_result]
  let mut inspected : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        inspected := inspected.insert name
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Required dependency {name} is absent from {root}"
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Large stopped-row geometry: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour and supplied-colouring repair consumers absent."
