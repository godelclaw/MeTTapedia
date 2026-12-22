import MettapediaFourColor.LocalGeometric
import MettapediaFourColor.LocalFlow
import Mettapedia.GraphTheory.FourColor.CubicDualInternalSixConnectivity

/-!
# From a minimal embedded graph to a single exposed pair

Here minimality ranges over all smaller bridgeless cubic spherical
rotation systems. The one-zero fields are supplied one edge at a time.
No coherence between these separate choices is assumed.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24SimpleGraphTaitBridge
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24MinimalFaceSize GoertzelV24MinimalTriangleFree
open GoertzelV24OrbitFaceTwoSided GoertzelV24SimpleGraphFaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (data : Data G)
  (small : GraphBackedVertexMinimalTaitCounterexample data)

include small

/-- Each face contributes at least five darts. Euler then gives at least
twenty vertices, using only the actual embedding and its face sizes. -/
theorem twenty_of_minimal : 20 ≤ Fintype.card V := by
  classical
  let R := data.toRotationSystem
  have simple := orbitFaceBoundarySimple_of_twoSided R small.facesTwoSided
  have lower (face : OrbitFace R) : 5 ≤ (orbitFaceDarts R face).card := by
    rw [← simple face]
    exact orbitFaceMinimumFive_of_vertexMinimalTaitCounterexample data small face
  have n : 5 * Fintype.card (OrbitFace R) ≤
      ∑ face : OrbitFace R, (orbitFaceDarts R face).card := by
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] using
      Finset.sum_le_sum (s := Finset.univ) (fun face _ => lower face)
  rw [sum_card_orbitFaceDarts_eq_card_darts] at n
  have t := R.card_darts_eq_three_times_card_vertices small.spherical.cubic
  have e := R.card_darts_eq_twice_card_edges
  have a := small.spherical.euler
  change (Fintype.card V : Int) - Fintype.card G.edgeSet +
    Fintype.card (OrbitFace R) = 2 at a
  omega

theorem geometry_of_minimal : Geometry G := by
  have cubic := data.toRotationSystem_isCubic_iff.mp small.spherical.cubic
  have conn := small.primalConnected
  rw [rotationPrimalGraph_toRotationSystem_eq] at conn
  refine ⟨fun i => (degree_instance_independent i _ _).trans (cubic i),
      ?_,?_,conn,lt_of_lt_of_le (by decide : 10 < 20) (twenty_of_minimal data small)⟩
  · intro a b d ab bd da
    exact no_common_neighbor_of_vertexMinimalTaitCounterexample data small ab d da.symm bd
  intro a b d e ab bd de ea ne
  exact Classical.byContradiction
    (no_fourCycle_of_vertexMinimalTaitCounterexample data small ab bd de ea ne)

/-- All geometric and flow inputs to the remaining exchange law arise
from the same minimal embedded graph. -/
theorem minimal_excluded_of_pair (h : OnePair) : False := by
  have internal := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample data small
  have all := fun i j (e : G.Adj i j) => single_of_minimal data small e
  exact graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable data small
    (spherical_of_onePair h data small.toBridgelessSphericalCubicMapData internal
      (twenty_of_minimal data small) (geometry_of_minimal data small) all)

theorem minimal_excluded_of_residual (h : ResidualGain) : False :=
  minimal_excluded_of_pair data small (onePair_of_residual h)

end
end FourColor.Augment.Local
