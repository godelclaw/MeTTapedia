import MettapediaFourColor.NativeOctavalentExactBudget
import MettapediaFourColor.BalancedFivePorts

/-!
# Exact five-cut peeling supplied by an actual one-octagon source

The two adjacent pentagons compensate the exceptional dual face at
every exact cut with connected shores. The original geometry supplies
that budget, the inner facial lower bound and cyclic-five connectivity.
Consequently both nonterminal shores have independent actual cut ports.
-/
namespace FourColor.NativeOctavalentFivePeeling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24CyclicExactCutConnectedSides
open GoertzelV24RotationCutDartDecomposition NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (core : V)
  (eight : G.degree core = 8)
  (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
  (neighbours : ∀ v, G.Adj core v → G.degree v = 5)

local notation "low" => NativeOctavalentExactBudget.minimum core eight degrees
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (low)
local notation "S" => Data.toRotationSystem (graph rotation sphere)
  (data rotation sphere (NativeOctavalentExactBudget.minimum core eight degrees))
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere eight degrees in
theorem face_lower (d : (S).D) : 5 ≤ ((S).faceOrbit d).card := by
  obtain ⟨a,rfl⟩ :=
    (GoertzelV24RotationSystemPrimalGraphBacking.primalDartEquiv
      (native rotation sphere) (simple rotation sphere (low))).surjective d
  rw [graph_face_period]
  by_cases same : a.fst = core
  · rw [same,eight]
    decide
  · rcases degrees a.fst same with five | six <;> omega

include sphere eight degrees neighbours in
theorem joint_budget : BalancedFivePeeling.Budget (D) := by
  intro cut
  have cyclic := NativeOctavalentCutBalance.cyclic_five
    rotation sphere core eight degrees neighbours
  have shores := induce_both_sides_connected_of_exactSized
    (NativeTriangularDual.connected rotation sphere) cyclic cut
  exact NativeOctavalentExactBudget.perimeter rotation sphere core eight degrees neighbours
    cut shores.1 shores.2

include sphere eight degrees neighbours in
theorem size_mod_ten (cut : ExactSizedCyclicEdgeCut (H) 5)
    (opposite : 6 ≤ Nat.card {v // ¬ cut.side v}) :
    ∃ n : ℕ, Nat.card {v // cut.side v} = 5 + 10*n :=
  BalancedFivePeeling.size_mod_ten (D) (graph_geometry rotation sphere (low))
    (NativeOctavalentCutBalance.cyclic_five rotation sphere core eight degrees neighbours)
    (face_lower rotation sphere core eight degrees)
    (joint_budget rotation sphere core eight degrees neighbours) cut opposite

include sphere eight degrees neighbours in
theorem nonadjacent (cut : ExactSizedCyclicEdgeCut (H) 5)
    (large : 6 ≤ Nat.card {v // cut.side v})
    (opposite : 6 ≤ Nat.card {v // ¬ cut.side v})
    (p q : BoundaryDart (S) cut.side) : ¬ (H).Adj p.val.val.fst q.val.val.fst :=
  BalancedFivePorts.nonadjacent (D) (graph_geometry rotation sphere (low))
    (NativeOctavalentCutBalance.cyclic_five rotation sphere core eight degrees neighbours)
    (face_lower rotation sphere core eight degrees)
    (joint_budget rotation sphere core eight degrees neighbours) cut large opposite p q

end
end FourColor.NativeOctavalentFivePeeling
