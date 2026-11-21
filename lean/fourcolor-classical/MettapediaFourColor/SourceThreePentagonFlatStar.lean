import MettapediaFourColor.SourceFlatStarRegion

/-!
# The three-pentagon consequence of the shared flat-star region law

The seven-edge peeling argument also admits four pentagons. This
entry retains the three-pentagon interface used by the original
retained-wheel source consumer.
-/
namespace FourColor.SourceThreePentagonFlatStar

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness
open scoped BigOperators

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
  (side : V → Prop) (inside : (G.induce {v | side v}).Connected)
  (outside : (G.induce {v | ¬ side v}).Connected)
  (many : 10 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + 10 = 3 * Nat.card {v // side v})
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 3)
  (root : V) (within : side root) (six : G.degree root = 6)
  (starInside : ∀ v, G.Adj root v → side v)
  (starSix : ∀ v, G.Adj root v → G.degree v = 6)

include sphere degrees inside outside many opposite tight few within six starInside starSix in
theorem colourable : G.Colorable 4 := by
  exact SourceFlatStarRegion.at_ten rotation sphere degrees side inside outside opposite root
    within six starInside starSix (by omega) tight (by omega)

end
end FourColor.SourceThreePentagonFlatStar
