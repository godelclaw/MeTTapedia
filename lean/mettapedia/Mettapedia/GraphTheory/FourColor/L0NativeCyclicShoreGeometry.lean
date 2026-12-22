import Mettapedia.GraphTheory.FourColor.CyclicMinimumShoreBridge
import Mettapedia.GraphTheory.FourColor.L0NativeCyclicCutLowerBound

/-! # Bridge-free shores supplied by the actual native minimum cut

The same independently admitted source supplies a minimum small cyclic
cut, connected complementary shores, and survival of each shore edge
after that edge is deleted. No cyclic-four or cyclic-five premise is
assumed, and the actual source is not replaced by a noncolourable
minimal counterexample. Boundary-cycle and inward-peeling constructions
remain separate geometric steps.
-/

namespace Mettapedia.GraphTheory.FourColor.L0NativeCyclicShoreGeometry

open _root_.SimpleGraph GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open L0SewnCircuitCount L0ShoreBoundary
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24DeletedEdgeTrail GoertzelV24FourEdgeCutRetainedBridge
open GoertzelV24RotationSystemPrimalGraphBacking

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (O : OpenTangleData V I (Fin 6))

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

/-- The actual minimum supplies connected bridge-free shores. Every
retained dart has an alternate path between its own endpoints after
deletion of that same edge. -/
theorem minimum_bridge_free_shores_of_minimum
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)))
    (minimum : ∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      cut.edgeCut.card ≤ other.edgeCut.card) :
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ((rotationPrimalGraph (source O)).induce {v | cut.side v}).Connected ∧
      ((rotationPrimalGraph (source O)).induce {v | ¬ cut.side v}).Connected ∧
      (∀ d : (retainedCutGraph (rotationPrimalGraph (source O)) cut).Dart,
        ((retainedCutGraph (rotationPrimalGraph (source O)) cut).deleteEdges {d.edge}).Reachable
          d.fst d.snd) ∧
      (∀ d : (retainedCutGraph (rotationPrimalGraph (source O)) cut.compl).Dart,
        ((retainedCutGraph (rotationPrimalGraph (source O)) cut.compl).deleteEdges {d.edge}).Reachable
          d.fst d.snd) := by
  classical
  have card := L0NativeCyclicCutLowerBound.small_cut_card O three cut
  have lowerMin : CyclicEdgeConnectivityAtLeast (rotationPrimalGraph (source O)) cut.edgeCut.card := minimum
  obtain ⟨inside, outside⟩ :=
    GoertzelV24CyclicExactCutConnectedSides.induce_both_sides_connected_of_card_eq
      sphere.primalConnected lowerMin cut rfl
  have cubic := L0NativeCyclicCutLowerBound.source_regular O simple sphere
  have regular : (rotationPrimalGraph (source O)).IsRegularOfDegree 3 := by
    intro v
    have h := cubic v
    rw [incidentEdgeFinset_card_eq_degree] at h
    exact (GoertzelV24CubicSmallBoundaryCycle.degree_instance_independent v _ _).trans h
  let data := graphData (source O) simple
  have backed : BridgelessSphericalCubicMapData data.toRotationSystem :=
    RotationSystemExactTransport.mapClass (source O) data.toRotationSystem
      (primalDartEquiv (source O) simple) (Equiv.refl (V ⊕ Fin 4))
      (primalDartEquiv_alpha (source O) simple) (fun _ => rfl)
      (primalDartEquiv_rho (source O) simple) sphere
  have lower : 3 ≤ cut.edgeCut.card := L0NativeCyclicCutLowerBound.cyclic_three O three cut
  exact ⟨card, inside, outside,
    CyclicMinimumShoreBridge.shore_bridge_free data regular cubic cut minimum lower backed.edgeBridgeFree,
    CyclicMinimumShoreBridge.shore_bridge_free data regular cubic cut.compl minimum lower backed.edgeBridgeFree⟩

/-- An arbitrary given cut supplies an edge-cardinality minimum; the
same-cut geometric theorem then retains all its observations. -/
theorem minimum_bridge_free_shores
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (given : SmallCyclicEdgeCut (rotationPrimalGraph (source O))) :
    ∃ cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      (∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
        cut.edgeCut.card ≤ other.edgeCut.card) ∧
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ((rotationPrimalGraph (source O)).induce {v | cut.side v}).Connected ∧
      ((rotationPrimalGraph (source O)).induce {v | ¬ cut.side v}).Connected ∧
      (∀ d : (retainedCutGraph (rotationPrimalGraph (source O)) cut).Dart,
        ((retainedCutGraph (rotationPrimalGraph (source O)) cut).deleteEdges {d.edge}).Reachable
          d.fst d.snd) ∧
      (∀ d : (retainedCutGraph (rotationPrimalGraph (source O)) cut.compl).Dart,
        ((retainedCutGraph (rotationPrimalGraph (source O)) cut.compl).deleteEdges {d.edge}).Reachable
          d.fst d.snd) := by
  obtain ⟨cut, minimum, _⟩ :=
    L0NativeCyclicCutLowerBound.minimum_cut_geometry O three sphere simple given
  exact ⟨cut, minimum, minimum_bridge_free_shores_of_minimum O three sphere simple cut minimum⟩

end
end Mettapedia.GraphTheory.FourColor.L0NativeCyclicShoreGeometry
