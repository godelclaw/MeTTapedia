import Mettapedia.GraphTheory.FourColor.ThreeVertexCyclicCuts
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalGraphBacking
import Mettapedia.GraphTheory.FourColor.RotationSystemExactTransport
import Mettapedia.GraphTheory.FourColor.CyclicMinimumMatching
import Mettapedia.GraphTheory.FourColor.L0ShoreBoundary
import Mettapedia.GraphTheory.FourColor.L0SewnCircuitCount
import Mettapedia.GraphTheory.FourColor.GoertzelV24CyclicExactCutConnectedSides

/-! # Native three-connectivity rules out cyclic cuts below three

This is the first geometric rung toward cyclic-five connectivity, with
the original source unchanged. It does not exclude the remaining three-
or four-edge cases. In particular, no noncolourability or minimal
counterexample hypothesis is imported into a coloured native source.
-/

namespace Mettapedia.GraphTheory.FourColor.L0NativeCyclicCutLowerBound

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing L0ShoreBoundary L0SewnCircuitCount
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CyclicExactCutConnectedSides GoertzelV24DeletedEdgeTrail

noncomputable section
set_option autoImplicit false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (O : OpenTangleData V I (Fin 6))

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

/-- Endpoint simplicity and cubic source geometry supply the actual
simple-graph incident degree; it is not a separate cut assumption. -/
theorem source_regular (simple : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O)) :
    ∀ v, (incidentEdgeFinset (rotationPrimalGraph (source O)) v).card = 3 := by
  let data := GoertzelV24RotationSystemPrimalGraphBacking.graphData (source O) simple
  have backed : data.toRotationSystem.IsCubic :=
    RotationSystemExactTransport.cubic (source O) data.toRotationSystem
      (GoertzelV24RotationSystemPrimalGraphBacking.primalDartEquiv (source O) simple)
      (Equiv.refl (V ⊕ Fin 4)) (fun _ => rfl) sphere.spherical.cubic
  have regular := data.toRotationSystem_isCubic_iff.mp backed
  intro v
  exact (incidentEdgeFinset_card_eq_degree v).trans
    ((GoertzelV24CubicSmallBoundaryCycle.degree_instance_independent v _ _).trans (regular v))

/-- The native admission hypothesis itself supplies cyclic connectivity
at least three for the literal smaller-source primal graph. -/
theorem cyclic_three (three : ThreeConnectedSource O (Equiv.refl (Fin 6))) :
    CyclicEdgeConnectivityAtLeast (rotationPrimalGraph (source O)) 3 :=
  ThreeVertexCyclicCuts.cyclic_three three

/-- The entire residual small-cut obligation has cardinality three or
four; cases zero, one and two need no extra source assumption. -/
theorem small_cut_card (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O))) :
    cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4 := by
  have lower := cyclic_three O three cut
  have upper := cut.card_le_four
  omega

/-- Any residual three-edge cyclic cut has two connected actual shores.
This supplies the connected-side premise for a geometric exclusion proof;
the existence of such a cut is not asserted. -/
theorem three_cut_connected_shores
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)))
    (card : cut.edgeCut.card = 3) :
    ((rotationPrimalGraph (source O)).induce {v | cut.side v}).Connected ∧
      ((rotationPrimalGraph (source O)).induce {v | ¬ cut.side v}).Connected :=
  ⟨induce_side_connected_of_card_eq sphere.primalConnected (cyclic_three O three) cut card,
   induce_complement_connected_of_card_eq sphere.primalConnected (cyclic_three O three) cut card⟩

/-- Any hypothetical native small cyclic cut independently supplies a
minimum cut of size three or four, two connected actual shores, and
distinct endpoints at every source vertex. The geometric exclusion of
these remaining two cardinalities is not assumed or proved here. -/
theorem minimum_cut_geometry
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
      (∀ v, ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut,
        e ∈ incidentEdgeFinset (rotationPrimalGraph (source O)) v →
        f ∈ incidentEdgeFinset (rotationPrimalGraph (source O)) v → e = f) := by
  classical
  have regular := source_regular O simple sphere
  let existsSize (n : Nat) :=
    ∃ cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)), cut.edgeCut.card = n
  have someSize : ∃ n, existsSize n := ⟨given.edgeCut.card, given, rfl⟩
  obtain ⟨cut, size⟩ := Nat.find_spec someSize
  have minimum : ∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      cut.edgeCut.card ≤ other.edgeCut.card := by
    intro other
    rw [size]
    exact Nat.find_min' someSize ⟨other, rfl⟩
  have lower : CyclicEdgeConnectivityAtLeast (rotationPrimalGraph (source O))
      cut.edgeCut.card := minimum
  have shores := induce_both_sides_connected_of_card_eq sphere.primalConnected lower cut rfl
  refine ⟨cut, minimum, small_cut_card O three cut, shores.1, shores.2, ?_⟩
  intro v e inE f inF incidentE incidentF
  exact CyclicMinimumMatching.endpoint_unique regular cut minimum v inE inF incidentE incidentF

end
end Mettapedia.GraphTheory.FourColor.L0NativeCyclicCutLowerBound
