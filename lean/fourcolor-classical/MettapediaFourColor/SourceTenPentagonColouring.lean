import MettapediaFourColor.SourceCurvatureRegionConnected
import MettapediaFourColor.SourceBoundedFrontierColouring

/-!
# Five pentagons and deficit at most ten colour a large source region

Connectedness is supplied geometrically or already yields a complete
source colouring. Deficit nine contradicts the twelve-vertex cap bound;
deficit ten supplies a seven-edge frontier consumed by shared peeling.
The selected region need not be supplied with a marked original star.
-/
namespace FourColor.SourceTenPentagonColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (side : V → Prop) (outside : (G.induce {v | ¬ side v}).Connected)
  (many : 20 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (budget : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + 10)
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 5)

include sphere degrees outside many opposite budget few in
theorem colourable : G.Colorable 4 := by
  rcases SourceCurvatureRegionConnected.colourable_or_connected rotation sphere degrees side
      outside (by omega) opposite (by omega) few with solved | inside
  · exact solved
  by_cases nine : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + 9
  · rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees side
        outside (by omega) opposite with solved | sparse
    · exact solved
    have tight : Nat.card (G.induce {v | side v}).edgeSet + 9 =
        3 * Nat.card {v // side v} := by omega
    rcases SourceTightFivePentagonRegion.colourable_or_bound rotation sphere degrees side inside
        outside opposite tight few with solved | small
    · exact solved
    · exact False.elim (by omega)
  have tight : Nat.card (G.induce {v | side v}).edgeSet + 10 =
      3 * Nat.card {v // side v} := by omega
  rcases SourceRegionSevenBoundary.colourable_or_count rotation sphere degrees side inside outside
      (by omega) opposite tight with solved | ⟨width,covered⟩
  · exact solved
  exact SourceBoundedFrontierColouring.colourable rotation sphere degrees side inside outside 7
    many opposite tight few (by omega) width covered

end
end FourColor.SourceTenPentagonColouring
