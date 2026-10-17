import Mettapedia.GraphTheory.FourColor.L0WiredCapPath
import Mettapedia.GraphTheory.FourColor.L0ShoreCompletion

/-! # A successful joint exchange on the original path exterior

The exact face-derived occurrence supplies the cap, complementary shore
and original six ports. Spherical separation supplies every current
matching guard. The repair history returns through the exact incidence
isomorphism, retaining the complete supplied starting colouring.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapNative

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24DeletedRegionRotationSplice
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTanglePhysicalKempeClosure PortTangleKempeHistory
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24TwoEdgeCutMinimality
open GoertzelV24HexagonPairingTargetAwareBoundary
open L0WiredCapTrace L0WiredCapDecomposition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired (P := diagram),
    ¬ (realization data root cubic closing).imageSide
      ((realization data root cubic closing).dart p.val).snd)
local instance nativeCapEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev order := L0WiredCapPath.ports data root cubic closing injective exposed

def capDart (d : L0WiredCapTangle.D) :=
  (isomorphism data root cubic closing injective exposed).darts
    (emb₁ (K := InternalDart data.toRotationSystem (QKeep data root)) (Z := Fin 3) d)

theorem ordered_map (c : Coloring (model data root cubic closing injective exposed)) :
    L0RimCoclosure.orderedWord (order data root cubic closing injective exposed)
      ((isomorphism data root cubic closing injective exposed).map c) =
        L0RimCoclosure.orderedWord L0WiredCapPhysical.nativeOrder c := by
  funext p
  have same := (isomorphism data root cubic closing injective exposed).map_dart c
    (.inr (L0WiredCapPhysical.nativeOrder p))
  have hp := congrArg (fun o => o p)
    (L0WiredCapPath.ordered_ports data root cubic closing injective exposed)
  change (isomorphism data root cubic closing injective exposed).boundary
    (L0WiredCapPhysical.nativeOrder p) = order data root cubic closing injective exposed p at hp
  change ((isomorphism data root cubic closing injective exposed).map c).color
    (.inr (order data root cubic closing injective exposed p)) =
      c.color (.inr (L0WiredCapPhysical.nativeOrder p))
  rw [← hp]
  exact same

variable (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
  (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
  (rotation : VertexRotationCyclic data.toRotationSystem)
  (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
  (space : 17 ≤ Fintype.card V)
  (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
    (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)

include sphere two connected rotation regular cyclic space dual in
/-- Successful choice is proved for the literal native field. The source
assumptions are observed alternating edges and an actual smaller-path
witness, not an accepted profile, matching or favourable future colouring. -/
theorem reaches_ready
    (c : Coloring (native data root cubic closing injective exposed)) (proper : IsProper c)
    (alternating : ∀ i, c.color (capDart data root cubic closing injective exposed
      (L0WiredCapTangle.representative (L0WiredCapSource.boundaryEdge i))) =
        L0WiredCapSource.alternating i)
    (path : FullereneL0ColourContract.OldExtension
      (L0RimCoclosure.orderedWord (order data root cubic closing injective exposed) c)
      ![purple,blue,red]) :
    ∃ d : Coloring (native data root cubic closing injective exposed),
      History (native data root cubic closing injective exposed) c d ∧ IsProper d ∧
        L0RimCoclosure.Ready
          (L0RimCoclosure.orderedWord (order data root cubic closing injective exposed) d) := by
  let e := isomorphism data root cubic closing injective exposed
  let first := e.symm.map c
  have restores : e.map first = c := e.symm.inverse c
  have firstProper := e.symm.proper c proper
  have outsideConnected := L0WiredCapBoundary.outside_connected data root cubic closing injective
    regular cyclic space
  have nc := L0WiredCapBoundary.outside_noncrossing data root cubic closing injective exposed
    sphere two connected rotation outsideConnected dual
  have boundary (i) : L0WiredCapTangle.field
      (restrict₁ L0WiredCapTangle.cap (Q data root cubic closing injective exposed) first)
      (L0WiredCapSource.boundaryEdge i) = L0WiredCapSource.alternating i := by
    have same := e.map_dart first
      (emb₁ (K := InternalDart data.toRotationSystem (QKeep data root)) (Z := Fin 3)
        (L0WiredCapTangle.representative (L0WiredCapSource.boundaryEdge i)))
    rw [restores] at same
    exact same.symm.trans (alternating i)
  have pathFirst : FullereneL0ColourContract.OldExtension
      (L0RimCoclosure.orderedWord L0WiredCapPhysical.nativeOrder first) ![purple,blue,red] := by
    rw [← ordered_map data root cubic closing injective exposed first,restores]
    exact path
  obtain ⟨last,history,properLast,ready⟩ := L0WiredCapPhysical.alternating_cap_reaches_ready
    (Q data root cubic closing injective exposed)
    (L0WiredCapBoundary.outside_cubic data root cubic closing injective exposed sphere.cubic)
    nc first firstProper boundary pathFirst
  refine ⟨e.map last,?_,e.proper last properLast,?_⟩
  · simpa only [restores] using e.history history
  · rw [ordered_map]
    exact ready

abbrev sourceOutside := L0ShoreCompletion.exterior data (pathDeleted data root)
  (L0WiredCapPath.inside data root cubic closing injective)
  (L0WiredCapPath.occurrence data root cubic closing injective exposed)

include sphere two connected rotation dual in
/-- Independent native endpoint guards finish any supplied actual
preparation into Ready, retaining its complete initial colouring. -/
theorem finish_ready
    (three : L0ShoreBoundary.ThreeConnectedSource
      (sourceOutside data root cubic closing injective exposed)
      (order data root cubic closing injective exposed).symm)
    (small : BridgelessSphericalCubicMapData
      ((sourceOutside data root cubic closing injective exposed).composeRotationSystem
        FullereneL0Geometry.tree (order data root cubic closing injective exposed).symm))
    (oldFaces : ∀ d, 5 ≤ (((sourceOutside data root cubic closing injective exposed).composeRotationSystem
      FullereneL0Geometry.tree (order data root cubic closing injective exposed).symm).faceOrbit d).card)
    (newFaces : ∀ d, (((sourceOutside data root cubic closing injective exposed).composeRotationSystem
      FullereneL0Geometry.pentagons (order data root cubic closing injective exposed).symm).faceOrbit d).card ≤ 6)
    (c : Coloring (native data root cubic closing injective exposed)) (proper : IsProper c)
    (preparation : ∃ current : Coloring (native data root cubic closing injective exposed),
      History (native data root cubic closing injective exposed) c current ∧ IsProper current ∧
        L0RimCoclosure.Ready
          (L0RimCoclosure.orderedWord (order data root cubic closing injective exposed) current)) :
    ∃ d : Coloring (native data root cubic closing injective exposed),
      History (native data root cubic closing injective exposed) c d ∧ IsProper d ∧
        Nonempty (Col FullereneL0ColourContract.expanded
          (L0RimCoclosure.orderedWord (order data root cubic closing injective exposed) d)) := by
  obtain ⟨complementConnected,boundary,ordered⟩ := L0ShoreCompletion.native_guards data
    (pathDeleted data root) (L0WiredCapPath.inside data root cubic closing injective)
    (L0WiredCapPath.occurrence data root cubic closing injective exposed) three small oldFaces newFaces
  let cubicNative := isCubic_vertexSidePortTangle data (nativeKeep data root)
    (nativeRoot data root cubic closing injective exposed) sphere.cubic
  have nc : ∀ (d : Coloring (native data root cubic closing injective exposed))
      (hd : IsProper d) pair,
      IsNoncrossingMatching (orderedPhysicalMate (order data root cubic closing injective exposed)
        (native data root cubic closing injective exposed) cubicNative d hd pair) := by
    intro d hd pair
    apply L0BoundaryNormalization.noncrossing_of_reflected_order
      (native data root cubic closing injective exposed) (order data root cubic closing injective exposed)
      cubicNative d hd pair
    rw [← ordered]
    exact orderedPhysicalMate_isNoncrossing data two dual connected sphere sphere.cubic rotation
      (nativeKeep data root) complementConnected boundary
      (nativeRoot data root cubic closing injective exposed) d hd pair
  obtain ⟨current,preparation,currentProper,ready⟩ := preparation
  exact L0RimCoclosure.prefix_ready_repair (native data root cubic closing injective exposed)
    (order data root cubic closing injective exposed) cubicNative c current proper preparation ready nc

include sphere two connected rotation regular cyclic space dual in
/-- Independently admitted native endpoints supply the final six-port
guard. The actual preparation and existing rim finishing compose into
one history of the original shore. -/
theorem rim_repair
    (three : L0ShoreBoundary.ThreeConnectedSource
      (sourceOutside data root cubic closing injective exposed)
      (order data root cubic closing injective exposed).symm)
    (small : BridgelessSphericalCubicMapData
      ((sourceOutside data root cubic closing injective exposed).composeRotationSystem
        FullereneL0Geometry.tree (order data root cubic closing injective exposed).symm))
    (oldFaces : ∀ d, 5 ≤ (((sourceOutside data root cubic closing injective exposed).composeRotationSystem
      FullereneL0Geometry.tree (order data root cubic closing injective exposed).symm).faceOrbit d).card)
    (newFaces : ∀ d, (((sourceOutside data root cubic closing injective exposed).composeRotationSystem
      FullereneL0Geometry.pentagons (order data root cubic closing injective exposed).symm).faceOrbit d).card ≤ 6)
    (c : Coloring (native data root cubic closing injective exposed)) (proper : IsProper c)
    (alternating : ∀ i, c.color (capDart data root cubic closing injective exposed
      (L0WiredCapTangle.representative (L0WiredCapSource.boundaryEdge i))) =
        L0WiredCapSource.alternating i)
    (path : FullereneL0ColourContract.OldExtension
      (L0RimCoclosure.orderedWord (order data root cubic closing injective exposed) c)
      ![purple,blue,red]) :
    ∃ d : Coloring (native data root cubic closing injective exposed),
      History (native data root cubic closing injective exposed) c d ∧ IsProper d ∧
        Nonempty (Col FullereneL0ColourContract.expanded
          (L0RimCoclosure.orderedWord (order data root cubic closing injective exposed) d)) := by
  apply finish_ready data root cubic closing injective exposed sphere two connected rotation
    dual three small oldFaces newFaces c proper
  exact reaches_ready data root cubic closing injective exposed sphere two connected rotation
    regular cyclic space dual c proper alternating path

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapNative
