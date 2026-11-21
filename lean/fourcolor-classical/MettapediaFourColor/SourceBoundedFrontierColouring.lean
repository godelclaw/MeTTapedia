import MettapediaFourColor.SourceSmallDeficitConnected
import MettapediaFourColor.SourceTightFivePentagonRegion
import MettapediaFourColor.SourceFrontierPeeling

/-!
# Bounded source frontiers reconstruct complete original colourings

Peeling an actual frontier leaves at least thirteen vertices with
connected exterior. Its width together with the pentagon budget bounds
the inner edge deficit by nine. A denser interior already colours the
source; equality gives a connected region contradicting the twelve-vertex
bound. This covers widths seven and eight through one argument and does
not require a marked star to survive the peel.
-/
namespace FourColor.SourceBoundedFrontierColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationVertexCutProfile
open GoertzelV24CubicSmallBoundaryCycle NativeTriangularDual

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
  (b : ℕ)
  (many : b + 13 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + (b + 3) = 3 * Nat.card {v // side v})
  (few : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card ≤ 5)
  (paid : (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card + b ≤ 12)

local notation "F" => SourceRegionEuler.faces rotation side
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere

include sphere degrees inside outside many opposite tight few paid in
theorem colourable
    (width : (crossingEdgeFinset H (fun f => f ∈ F)).card = b)
    (covered : (vertexSetRegionEdges N F).card = Nat.card (G.induce {v | side v}).edgeSet) :
    G.Colorable 4 := by
  have peel := SourceFrontierPeeling.supplied rotation sphere degrees side inside outside b
    (by omega) opposite tight width covered
  let J := SourceRegionFrontier.interior rotation side
  let B := SourceRegionFrontier.boundary rotation side
  let p := Finset.univ.filter (fun v => J v ∧ G.degree v = 5)
  have vertices := peel.vertices
  have boundary := peel.boundary
  have pentagons := peel.pentagons
  have account := peel.budget
  change Nat.card {v // J v} + B.card = Nat.card {v // side v} at vertices
  change B.card ≤ b at boundary
  change p.card ≤ (Finset.univ.filter (fun v => side v ∧ G.degree v = 5)).card at pentagons
  change 3 * Nat.card {v // J v} + 3 ≤
    Nat.card (G.induce {v | J v}).edgeSet + b + p.card at account
  have lower : 13 ≤ Nat.card {v // J v} := by omega
  have countPentagons : p.card ≤ 5 := by omega
  have budget : 3 * Nat.card {v // J v} ≤
      Nat.card (G.induce {v | J v}).edgeSet + 9 := by omega
  have exterior := peel.outside
  have other := peel.opposite
  change 7 ≤ Nat.card {v // ¬ J v} at other
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere degrees J exterior
      (by omega) other with solved | sparse
  · exact solved
  have innerTight : Nat.card (G.induce {v | J v}).edgeSet + 9 =
      3 * Nat.card {v // J v} := by omega
  have connected := SourceSmallDeficitConnected.connected rotation sphere degrees J exterior
    (by omega) (by omega) budget
  rcases SourceTightFivePentagonRegion.colourable_or_bound rotation sphere degrees J connected
      exterior other innerTight (by change p.card ≤ 5; omega) with solved | small
  · exact solved
  · exact False.elim (by omega)

end
end FourColor.SourceBoundedFrontierColouring
