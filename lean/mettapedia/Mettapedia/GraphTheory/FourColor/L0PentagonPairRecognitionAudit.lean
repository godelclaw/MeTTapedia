import Mettapedia.GraphTheory.FourColor.L0PentagonPairRecognition
import Lean.Util.CollectAxioms

/-! Dependency audit of facial recognition, the complete six-port occurrence,
and exact source reassembly for an adjacent pentagon pair. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0PentagonPairRecognition.dart_flip,
      [``L0WiredCapTrace.pentagonal_closings]),
    (``L0PentagonPairRecognition.vertex_injective,
      [``PartialCubicDartSeparation.Realization.girthApart_sound]),
    (``L0PentagonPairRecognition.geometry,
      [``L0PentagonPairRecognition.vertex_injective,
       ``PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive,
       ``PartialCubicDartSeparation.Realization.unpaired_leaves_of_cyclicallyFive]),
    (``L0PentagonPairRecognition.occurrence,
      [``OpenTangleIsomorphism.ofRetainedDarts,
       ``L0PentagonPairRecognition.coordinates_internal,
       ``L0PentagonPairRecognition.coordinates_boundary,
       ``L0PentagonPairRecognition.coordinates_rotate]),
    (``L0PentagonPairRecognition.recognize,
      [``L0PentagonPairRecognition.geometry,
       ``GoertzelV24OrbitFaceCyclicOrder.phi_isCycleOn_faceOrbit]),
    (``L0PentagonPairRecognition.recognized_port,
      [``L0PentagonPairRecognition.recognize]),
    (``L0PentagonPairRecognition.recognized_return,
      [``L0PentagonPairRecognition.recognize,
       ``FullereneL0Geometry.pentagons_return]),
    (``L0PentagonPairRecognition.outside,
      [``L0PentagonPairRecognition.recognize,
       ``OpenTangleVertexOccurrence.ports]),
    (``L0PentagonPairRecognition.source_alpha,
      [``L0PentagonPairRecognition.normalize_alpha,
       ``OpenTangleVertexOccurrence.darts_alpha]),
    (``L0PentagonPairRecognition.source_vertex,
      [``L0PentagonPairRecognition.normalize_vertex,
       ``OpenTangleVertexOccurrence.darts_vertex]),
    (``L0PentagonPairRecognition.source_rotation,
      [``L0PentagonPairRecognition.normalize_rotation,
       ``OpenTangleVertexOccurrence.darts_rotation]),
    (``L0PentagonPairRecognition.expanded_class,
      [``L0PentagonPairRecognition.source_alpha,
       ``L0PentagonPairRecognition.source_vertex,
       ``L0PentagonPairRecognition.source_rotation,
       ``RotationSystemExactTransport.mapClass]),
    (``L0PentagonPairRecognition.source_vertex_count,
      [``OpenTangleVertexOccurrence.vertex_count]),
    (``L0PentagonPairRecognition.reassemble_colouring,
      [``L0PentagonPairRecognition.sourceDarts,
       ``GoertzelV24VertexSideReassembly.exists_taitColoring_of_dartEquiv])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0NativeShoreGeometry,
    `Mettapedia.GraphTheory.FourColor.L0NativeCyclicShoreGeometry,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapTrace.closings_of_faces,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapTrace.closings_of_coloured_faces,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapTrace.realization]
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
  logInfo m!"L0 pentagon-pair recognition: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Two adjacent pentagonal face lengths supply the exact \
    eight-vertex six-port core, cyclic boundary, complete complementary exterior \
    and source reassembly. No marked colouring, native face bounds, successful \
    selector, classical Four Colour theorem or bulk repair data is used."
