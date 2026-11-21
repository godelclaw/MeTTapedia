import MettapediaFourColor.SourceElevenPentagonColouring
import MettapediaFourColor.SourceRegionNineBoundary

/-!
# Five pentagons and deficit at most twelve colour a large source region

The nine-edge frontier peels to a region handled by the eleven-deficit
theorem. The other actual geometric alternatives supply a complete
cyclic-five-cut colouring or an induced bridge. Each reconstruction is
of the entire original graph and uses no recursive colouring premise.
-/
namespace FourColor.SourceTwelvePentagonColouring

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
  (many : 37 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (budget : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + 12)
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 5)

include sphere degrees outside many opposite budget few in
theorem colourable : G.Colorable 4 := by
  by_cases eleven : 3 * Nat.card {v // side v} ≤ Nat.card (G.induce {v | side v}).edgeSet + 11
  · exact SourceElevenPentagonColouring.colourable rotation sphere degrees side outside (by omega)
      opposite eleven few
  have tight : Nat.card (G.induce {v | side v}).edgeSet + 12 =
      3 * Nat.card {v // side v} := by omega
  rcases SourceCurvatureRegionConnected.colourable_or_connected rotation sphere degrees side
      outside (by omega) opposite budget few with solved | inside
  · exact solved
  rcases SourceRegionNineBoundary.colourable_or_frontier rotation sphere degrees side inside
      outside (by omega) opposite tight with solved | ⟨width,covered⟩ | ⟨edge,bridge⟩
  · exact solved
  · have peel := SourceFrontierPeeling.supplied rotation sphere degrees side inside outside 9
      (by omega) opposite tight width covered
    let J := SourceRegionFrontier.interior rotation side
    let B := SourceRegionFrontier.boundary rotation side
    let p := Finset.univ.filter (fun v => J v ∧ G.degree v = 5)
    have vertices := peel.vertices
    have boundary := peel.boundary
    have pentagons := peel.pentagons
    have account := peel.budget
    change Nat.card {v // J v} + B.card = Nat.card {v // side v} at vertices
    change B.card ≤ 9 at boundary
    change p.card ≤ (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card at pentagons
    change 3 * Nat.card {v // J v} + 3 ≤
      Nat.card (G.induce {v | J v}).edgeSet + 9 + p.card at account
    exact SourceElevenPentagonColouring.colourable rotation sphere degrees J peel.outside
      (by omega) peel.opposite (by omega) (by change p.card ≤ 5; omega)
  · exact SourceBridgeRegionColouring.colourable rotation sphere degrees side (by omega)
      opposite budget few inside outside edge bridge

end
end FourColor.SourceTwelvePentagonColouring
