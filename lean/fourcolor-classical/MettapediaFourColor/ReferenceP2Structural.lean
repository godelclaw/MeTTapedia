import MettapediaFourColor.ReferenceP2Exterior
import MettapediaFourColor.P2Replay62Certificates
import Mettapedia.GraphTheory.FourColor.CubicDualInternalSixConnectivity
import Mettapedia.GraphTheory.FourColor.CyclicSixCutLeaf

/-! # Structural restrictions on a reference adjacent-pentagon counterexample

The reference minimality hypothesis supplies the full cubic-dual
internal-six condition, not merely cyclic-five connectivity. The retained
62 individual repairs exclude their literal configuration quizzes at every
dart and in either orientation. No adjacent-pentagon law or complete Four
Colour theorem is used to obtain these restrictions.

The hypermap and configuration mathematics is due to Gonthier and Werner,
building on Robertson, Sanders, Seymour and Thomas, and its Lean port to
Chris Emery. These restrictions do not prove progress of an escaping
Kempe exchange.
-/

namespace FourColor.ReferenceP2Structural

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open ReferenceRotationRealization
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24CubicSmallBoundaryCycle

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Fintype D] [DecidableEq D] (G : Hypermap D)
  (minimal : G.MinimalCounterExample) (point : D)

local instance primalAdj : DecidableRel
    (rotationPrimalGraph (minimalRotation G minimal point)).Adj := Classical.decRel _

/-- Both parts of Birkhoff's cut restriction apply to the same actual
reference realization used to extract the pentagon pair. -/
theorem internal_six : CubicDualInternallySixConnected
    (rotationPrimalGraph (minimalRotation G minimal point)) :=
  cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample
    (minimalGraphData G minimal point) (minimal_graphbacked G minimal point)

/-- The shore guaranteed by an actual cyclic five-cut is the support of
a five-cycle. No identification with a chosen quotient face is asserted. -/
theorem five_cut_pentagonal
    (cut : ExactSizedCyclicEdgeCut
      (rotationPrimalGraph (minimalRotation G minimal point)) 5) :
    HasPentagonalCycleShore (rotationPrimalGraph (minimalRotation G minimal point)) cut.side ∨
      HasPentagonalCycleShore (rotationPrimalGraph (minimalRotation G minimal point))
        (fun v => ¬ cut.side v) :=
  exactCyclicFiveEdgeCut_has_pentagonal_shore_of_vertexMinimalTaitCounterexample
    (minimalGraphData G minimal point) (minimal_graphbacked G minimal point) cut

set_option maxHeartbeats 2000000 in
-- Compile and check all 62 retained quizzes once.
/-- A local recognition fact concerns an actual retained configuration,
including its prescribed degrees and ordered construction program. -/
theorem retained_quiz_right (i : Nat) (kept : i ∈ P2Replay62.indices) :
    (cfquiz (theConfigs.getD i default)).IsQuizR := by
  have checked : P2Replay62.indices.all
      (fun j => decide ((cfquiz (theConfigs.getD j default)).IsQuizR)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked i kept)

/-- Exactly the retained repair proofs rule out these readings everywhere
in a reference minimal counterexample. This does not use P2. -/
theorem no_retained_quiz {Dm : Type} [Finite Dm] (Gm : Hypermap Dm)
    (hmin : Gm.MinimalCounterExample) (i : Nat) (kept : i ∈ P2Replay62.indices) (x : Dm) :
    ¬ Gm.Fitqz x (cfquiz (theConfigs.getD i default)) := by
  have repair : CfReducible (theConfigs.getD i default) := by
    simpa only [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD] using
      P2Replay62.indices_reducible i kept
  exact P2Conditional.no_fit_reducible_quiz repair (retained_quiz_right i kept) hmin x

/-- Reflected readings have the same exclusions, with the full shared
map witness retained rather than an independent degree assignment. -/
theorem no_retained_mirror_quiz {Dm : Type} [Finite Dm] (Gm : Hypermap Dm)
    (hmin : Gm.MinimalCounterExample) (i : Nat) (kept : i ∈ P2Replay62.indices) (x : Dm) :
    ¬ Gm.mirror.Fitqz x (cfquiz (theConfigs.getD i default)) := by
  have repair : CfReducible (theConfigs.getD i default) := by
    simpa only [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD] using
      P2Replay62.indices_reducible i kept
  exact P2Conditional.no_fit_reducible_quiz repair (retained_quiz_right i kept) hmin.mirror x

section LiteralPair

open ReferenceP2Exterior

variable (first : G.arity point = 5) (second : G.arity (G.edge point) = 5)

local instance expandedAdj : DecidableRel
    (rotationPrimalGraph (expanded G minimal point first second)).Adj := Classical.decRel _

abbrev expandedData := graphData (expanded G minimal point first second)
  (expanded_simple G minimal point first second)

theorem expanded_backed_class : BridgelessSphericalCubicMapData
    (expandedData G minimal point first second).toRotationSystem :=
  RotationSystemExactTransport.mapClass (expanded G minimal point first second)
    (expandedData G minimal point first second).toRotationSystem
    (primalDartEquiv _ (expanded_simple G minimal point first second)) (Equiv.refl _)
    (primalDartEquiv_alpha _ _) (fun _ => rfl) (primalDartEquiv_rho _ _)
    (expanded_class G minimal point first second)

/-- The literal reassembled source retains the original minimality
interface, including genuine colourings of every smaller admitted map.
This permits geometric cut arguments on the actual exterior coordinates. -/
def expanded_graphbacked : GraphBackedVertexMinimalTaitCounterexample
    (expandedData G minimal point first second) where
  toBridgelessSphericalCubicMapData := expanded_backed_class G minimal point first second
  facesTwoSided :=
    GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided _
      (expanded_backed_class G minimal point first second)
  notColorable := by
    rintro ⟨c,tait⟩
    let e := RotationGraphKempeTransport.adjacencyIso
      (expanded G minimal point first second) (expanded_simple G minimal point first second)
    have proper : (expanded G minimal point first second).IsTaitEdgeColoring (c.comp e.toHom) :=
      fun edge => tait (e edge)
    obtain ⟨C,hC,_⟩ := L0PentagonPairRecognition.reassemble_colouring
      (backing G minimal point) (markedDart G minimal point)
      (minimal_backed_class G minimal point) (minimal_cyclic_five G minimal point)
      (room G minimal point) (first_five G minimal point first)
      (second_five G minimal point second) (c.comp e.toHom) proper
    exact (minimal_graphbacked G minimal point).notColorable ⟨C,hC⟩
  smallerColorable candidate strict sphere := by
    have sameCard := Fintype.card_congr (sourceVertices G minimal point first second)
    exact minimal_smaller_tait G candidate minimal point sphere (strict.trans_eq sameCard)

theorem expanded_internal_six : CubicDualInternallySixConnected
    (rotationPrimalGraph (expanded G minimal point first second)) :=
  cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample
    (expandedData G minimal point first second)
    (expanded_graphbacked G minimal point first second)

/-- A six-cut leaf in the original sewn map has the exact small shape
forced by Birkhoff. Neither the cut size nor the leaf is inferred from an
escaping exchange. -/
theorem expanded_six_cut_leaf
    (A : Finset (L0PentagonPairRecognition.OutsideVertex (backing G minimal point)
      (markedDart G minimal point) ⊕ Fin 8)) (v : _)
    (member : v ∈ A)
    (leaf : ((rotationPrimalGraph (expanded G minimal point first second)).neighborFinset v ∩
      A).card = 1)
    (six : (crossingEdgeFinset (rotationPrimalGraph (expanded G minimal point first second))
      (fun u => u ∈ A)).card = 6)
    (cyclic : HasCycleOnSide (rotationPrimalGraph (expanded G minimal point first second))
      (fun u => u ∈ A)) (largeComplement : 7 ≤ Aᶜ.card) :
    A.card = 6 ∧ HasPentagonalCycleShore
      (rotationPrimalGraph (expanded G minimal point first second)) (fun u => u ∈ A.erase v) :=
  CyclicSixCutLeaf.six_cut_leaf (expandedData G minimal point first second)
    (expanded_graphbacked G minimal point first second) A v member leaf six cyclic largeComplement

end LiteralPair

end
end FourColor.ReferenceP2Structural
