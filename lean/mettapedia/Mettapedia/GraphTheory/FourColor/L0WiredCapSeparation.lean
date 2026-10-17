import Mettapedia.GraphTheory.FourColor.L0WiredCapTrace
import Mettapedia.GraphTheory.FourColor.PartialCubicSevenPortAlternative

/-! # Colour-aware separation of the eleven actual cap vertices

Joint rotation and reversal separate all but two dart readings. Both
residual readings identify the same pair of vertices and contradict the
actual smaller-path colouring. No vertex-injection premise is supplied.
Extra ambient edges remain a separate boundary question.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapTrace

open PartialCubicDartSeparation
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

private theorem separation_or_residual : ∀ (u v : Vertex), u ≠ v → ∀ s : Fin 3,
    diagram.separatesWith diagram.girthApart 2 (u,0) (v,s) = true ∨
      (u = 1 ∧ v = 10 ∧ s = 1) ∨ (u = 10 ∧ v = 1 ∧ s = 2) := by
  decide +kernel

variable {V : Type*} {G : SimpleGraph V} (F : Realization diagram G)

theorem vertex_injective_of_residual
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (residual : F.dart (1,0) ≠ F.dart (10,1)) : Function.Injective F.vertex := by
  intro u v same
  by_contra ne
  obtain ⟨s,reading⟩ := F.slots_surjective v (F.dart (u,0)) ((F.fst _).trans same)
  have equality := reading.symm
  rcases separation_or_residual u v ne s with checked | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact F.separatesWith_sound diagram.girthApart
      (fun _ _ h => F.girthApart_sound triangles squares h) checked equality
  · exact residual equality
  · have rotated := congrArg F.rotation equality
    rw [← F.rotate_eq,← F.rotate_eq] at rotated
    exact residual rotated.symm

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (data : SimpleGraphDartRotation.Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
include cubic

/-- Equal actual colours on the two specified outgoing edges exclude the
only remaining dart collision, because the next path incidence differs. -/
theorem vertex_injective_of_colouring (closing : Closings data root)
    {A : Type*} (C : data.toRotationSystem.EdgeColoring A)
    (same : C (data.toRotationSystem.edgeOf (dart data root (1,0))) =
      C (data.toRotationSystem.edgeOf (dart data root (10,0))))
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G)) : Function.Injective (vertex data root) := by
  apply vertex_injective_of_residual (realization data root cubic closing) triangles squares
  intro equal
  have proper := colour_injective_at data root cubic C 10
  have colours : C (data.toRotationSystem.edgeOf (dart data root (10,0))) =
      C (data.toRotationSystem.edgeOf (dart data root (10,1))) :=
    same.symm.trans (congrArg (fun d => C (data.toRotationSystem.edgeOf d)) equal)
  exact (by decide : (0 : Fin 3) ≠ 1) (proper colours)

/-- The actual facial readings supply the whole partial interpretation
and its injective vertices. The colour at the last path edge is retained
through its actual reversal, rather than selected anew. -/
theorem face_readings_supply_injective_trace
    (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (first : (data.toRotationSystem.phi ^ 5) (data.vertexRotation root) =
      data.vertexRotation root)
    (second : (data.toRotationSystem.phi ^ 5) root = root)
    (small : (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 6)
    (capRed : C (data.toRotationSystem.edgeOf (dart data root (5,0))) = red)
    (capBlue : C (data.toRotationSystem.edgeOf (dart data root (5,1))) = blue)
    (pathBlue : C (data.toRotationSystem.edgeOf (dart data root (9,0))) = blue)
    (pathRed : C (data.toRotationSystem.edgeOf (dart data root (9,2))) = red)
    (outerRed : C (data.toRotationSystem.edgeOf (dart data root (1,0))) = red)
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G)) :
    Closings data root ∧ Function.Injective (vertex data root) := by
  have closing := closings_of_coloured_faces data root cubic C tait first second small
    capRed capBlue pathBlue pathRed
  refine ⟨closing,vertex_injective_of_colouring data root cubic closing C ?_ triangles squares⟩
  have reversed : dart data root (10,0) = (dart data root (9,2)).symm := by rfl
  rw [outerRed,reversed]
  change red = C (data.toRotationSystem.edgeOf
    (data.toRotationSystem.alpha (dart data root (9,2))))
  rw [data.toRotationSystem.edge_alpha]
  exact pathRed.symm

/-- On the explicit internal-six domain, the independently derived trace
has exactly seven outgoing incidences. Cyclic five connectivity alone is
not substituted for this stronger small-cut hypothesis. -/
theorem seven_ports_leave (closing : Closings data root)
    (injective : Function.Injective (vertex data root))
    (regular : G.IsRegularOfDegree 3)
    (internal : CubicDualInternallySixConnected G)
    (space : 17 ≤ Fintype.card V)
    (p : Realization.Unpaired (P := diagram)) :
    ¬ (realization data root cubic closing).imageSide
      ((realization data root cubic closing).dart p.val).snd := by
  apply (realization data root cubic closing).unpaired_leaves_of_internalSix
    injective (by rw [Fintype.card_subtype]; decide +kernel)
    (by decide) (by decide) (by simpa using space)
    regular internal

/-- Under cyclic-five connectivity alone, retain the actual five-cut
alternative. It is neither a contradiction nor a colouring repair. -/
theorem exposure_or_five_cut (closing : Closings data root)
    (injective : Function.Injective (vertex data root))
    (regular : G.IsRegularOfDegree 3)
    (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V) :
    (∀ p : Realization.Unpaired (P := diagram),
      ¬ (realization data root cubic closing).imageSide
        ((realization data root cubic closing).dart p.val).snd) ∨
    ∃ cut : ExactSizedCyclicEdgeCut G 5,
      cut.side = (realization data root cubic closing).imageSide := by
  exact (realization data root cubic closing).seven_ports_or_five_cut
    injective (by rw [Fintype.card_subtype]; decide +kernel)
    (by decide) (by decide) (by simpa using space) regular cyclic

/-- Independently inspectable face periods and source-colour observations.
Neither an embedding nor an accepted next colouring is a field. -/
structure FaceReadings (C : data.toRotationSystem.EdgeColoring Color) : Prop where
  first : (data.toRotationSystem.phi ^ 5) (data.vertexRotation root) = data.vertexRotation root
  second : (data.toRotationSystem.phi ^ 5) root = root
  small : (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 5 ∨
    (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 6
  capRed : C (data.toRotationSystem.edgeOf (dart data root (5,0))) = red
  capBlue : C (data.toRotationSystem.edgeOf (dart data root (5,1))) = blue
  pathBlue : C (data.toRotationSystem.edgeOf (dart data root (9,0))) = blue
  pathRed : C (data.toRotationSystem.edgeOf (dart data root (9,2))) = red
  outerRed : C (data.toRotationSystem.edgeOf (dart data root (1,0))) = red

/-- Facial input supplies the actual injective trace and either full
boundary exposure or an exact cyclic five-cut in the same ambient graph.
No occurrence classification or useful five-cut repair is asserted. -/
theorem face_geometry_or_five_cut (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C) (readings : FaceReadings data root C)
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V) :
    ∃ closing : Closings data root, Function.Injective (vertex data root) ∧
      ((∀ p : Realization.Unpaired (P := diagram),
        ¬ (realization data root cubic closing).imageSide
          ((realization data root cubic closing).dart p.val).snd) ∨
      ∃ cut : ExactSizedCyclicEdgeCut G 5,
        cut.side = (realization data root cubic closing).imageSide) := by
  obtain ⟨closing,injective⟩ := face_readings_supply_injective_trace data root cubic C tait
    readings.first readings.second readings.small readings.capRed readings.capBlue
    readings.pathBlue readings.pathRed readings.outerRed triangles squares
  exact ⟨closing,injective,exposure_or_five_cut data root cubic closing injective regular cyclic space⟩

/-- On the explicitly stronger small-cut domain, actual facial input
supplies every boundary port without an induced-patch hypothesis. -/
theorem face_geometry_internal_six (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C) (readings : FaceReadings data root C)
    (triangles : Realization.TriangleFree (G := G))
    (squares : Realization.FourCycleFree (G := G))
    (regular : G.IsRegularOfDegree 3) (internal : CubicDualInternallySixConnected G)
    (space : 17 ≤ Fintype.card V) :
    ∃ closing : Closings data root, Function.Injective (vertex data root) ∧
      ∀ p : Realization.Unpaired (P := diagram),
        ¬ (realization data root cubic closing).imageSide
          ((realization data root cubic closing).dart p.val).snd := by
  obtain ⟨closing,injective⟩ := face_readings_supply_injective_trace data root cubic C tait
    readings.first readings.second readings.small readings.capRed readings.capBlue
    readings.pathBlue readings.pathRed readings.outerRed triangles squares
  exact ⟨closing,injective,seven_ports_leave data root cubic closing injective regular internal space⟩

end Mettapedia.GraphTheory.FourColor.L0WiredCapTrace
