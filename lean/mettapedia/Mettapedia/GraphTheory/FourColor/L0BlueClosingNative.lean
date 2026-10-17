import Mettapedia.GraphTheory.FourColor.L0BlueClosingBoundary

/-! # Native source supply of the blue core's ordered outside

The source field and facial readings supply the actual core, its ordered
complement and the source restriction. Every future proper colouring of
that same outside has a noncrossing physical matching. Successful choice
in the original six-port exterior is not a conclusion.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingNative

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCyclicOrder NestedKempeRegionExchange
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24ComplementaryShoreBoundaryOrder
open L0RedClosingTrace L0BlueClosingCore L0BlueClosingBoundary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
local instance blueNativeEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

theorem marked_pair_outside (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (component : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈ C.kempeComponentSet red blue component ↔
      Separates data.toRotationSystem (L0MarkedPentagonPair.faces data root) d)
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (small : (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (2,0))).card = 6)
    (pathPort : reading data root C (1,1) = blue)
    (pathBlue : reading data root C (8,2) = blue)
    (pathRed : reading data root C (9,2) = red)
    (lastPort : reading data root C (10,1) = purple)
    (blueEdge : reading data root C (11,2) = blue) :
    ∃ closing : Closings data root, ∃ injective : Function.Injective (vertex data root),
      ∃ exposed : ∀ p : Realization.Unpaired (P := core),
        ¬ (L0BlueClosingPatch.F data root cubic closing).imageSide
          ((L0BlueClosingPatch.F data root cubic closing).dart p.val).snd,
      (G.induce {v | outsideKeep data root v}).Connected ∧
      IsProper (initial data root cubic closing injective exposed C) ∧
      word (initial data root cubic closing injective exposed C) = sourceWord ∧
      ∀ (_dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
          (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
        (c : Coloring (outside data root cubic closing injective exposed)) (proper : IsProper c) pair,
        Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
          (physicalMate (outside data root cubic closing injective exposed)
            (outside_cubic data root cubic closing injective exposed sphere.cubic) c proper pair) := by
  obtain ⟨closing,injective,profile,exposed,tip,outsideConnected⟩ :=
    marked_pair_core data root cubic C tait component boundary regular cyclic space sphere two connected
      rotation first second small pathPort pathBlue pathRed lastPort blueEdge
  have actualConnected : (G.induce {v | outsideKeep data root v}).Connected := by
    have same : {v | outsideKeep data root v} =
        {v | ¬(L0BlueClosingPatch.F data root cubic closing).imageSide v} := by
      ext v
      change outsideKeep data root v ↔ ¬(L0BlueClosingPatch.F data root cubic closing).imageSide v
      simpa only [outsideKeep,L0BlueClosingPatch.keep,deletedSideKeep,not_not] using
        not_congr (L0BlueClosingPatch.keep_iff data root cubic closing v)
    rw [same]
    exact outsideConnected
  exact ⟨closing,injective,exposed,actualConnected,
    initial_proper data root cubic closing injective exposed C tait,
    initial_word data root cubic closing injective exposed C profile,
    fun dual => outside_noncrossing data root cubic closing injective exposed sphere two connected rotation
      actualConnected dual⟩

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingNative
