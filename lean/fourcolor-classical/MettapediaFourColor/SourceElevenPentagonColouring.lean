import MettapediaFourColor.SourceBridgeRegionColouring
import MettapediaFourColor.SourceFrontierPeeling
import MettapediaFourColor.SourceRegionEightBoundary

/-!
# Five pentagons and deficit at most eleven colour a large source region

A covered eight-edge frontier peels to a region of at least twenty
vertices and deficit at most ten. An uncovered edge supplies an actual
induced bridge, handled by the closed bridge reconstruction. Connected
exteriors and all pentagon bounds are supplied from original geometry.
-/
namespace FourColor.SourceElevenPentagonColouring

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
  (many : 28 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (budget : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + 11)
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 5)

include sphere degrees outside many opposite budget few in
theorem colourable : G.Colorable 4 := by
  by_cases ten : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + 10
  · exact SourceTenPentagonColouring.colourable rotation sphere degrees side outside (by omega)
      opposite ten few
  have tight : Nat.card (G.induce {v | side v}).edgeSet + 11 =
      3 * Nat.card {v // side v} := by omega
  rcases SourceCurvatureRegionConnected.colourable_or_connected rotation sphere degrees side
      outside (by omega) opposite (by omega) few with solved | inside
  · exact solved
  rcases SourceRegionEightBoundary.covered_or_bridge rotation sphere degrees side inside outside
      (by omega) opposite tight with ⟨width,covered⟩ | ⟨edge,bridge⟩
  · have peel := SourceFrontierPeeling.supplied rotation sphere degrees side inside outside 8
      (by omega) opposite tight width covered
    let J := SourceRegionFrontier.interior rotation side
    let B := SourceRegionFrontier.boundary rotation side
    let p := Finset.univ.filter (fun v => J v ∧ G.degree v = 5)
    have vertices := peel.vertices
    have boundary := peel.boundary
    have pentagons := peel.pentagons
    have account := peel.budget
    change Nat.card {v // J v} + B.card = Nat.card {v // side v} at vertices
    change B.card ≤ 8 at boundary
    change p.card ≤ (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card at pentagons
    change 3 * Nat.card {v // J v} + 3 ≤
      Nat.card (G.induce {v | J v}).edgeSet + 8 + p.card at account
    exact SourceTenPentagonColouring.colourable rotation sphere degrees J peel.outside
      (by omega) peel.opposite (by omega) (by change p.card ≤ 5; omega)
  · exact SourceBridgeRegionColouring.colourable rotation sphere degrees side (by omega)
      opposite (by omega) few inside outside edge bridge

end
end FourColor.SourceElevenPentagonColouring
