import Mettapedia.GraphTheory.FourColor.L0RedClosingExchange
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm

/-! # Native supply and reconstruction for the red closing-edge branch

Two actual marked pentagons, canonical original path readings and a red
opposite edge supply an injective local trace and two legal exchanges.
The exact original path occurrence and the literal rim witness are
conclusions. Other closing colours and general classwise supply are open.
-/
namespace Mettapedia.GraphTheory.FourColor.L0RedClosingNative

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCyclicOrder NestedKempeRegionExchange PortTangleKempeHistory
open L0RedClosingTrace L0RedClosingPath
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
local instance redNativeEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

/-- Independently inspectable source hypotheses supply the actual native
repair. No embedding, accepted profile, later matching or favourable
reachable colouring is an input. The exterior has no size bound. -/
theorem marked_pair_rim_repair
    (C : data.toRotationSystem.EdgeColoring Color)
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
    (redEdge : reading data root C (11,2) = red) :
    ∃ closing : Closings data root, ∃ injective : Function.Injective (vertex data root),
      ∃ triangles : Realization.TriangleFree (G := G),
      ∃ squares : Realization.FourCycleFree (G := G),
      ∃ last : Coloring (native data root cubic closing injective triangles squares),
        History (native data root cubic closing injective triangles squares)
          (L0RedClosingExchange.initial data root cubic closing injective triangles squares C) last ∧
        IsProper last ∧
        L0RimCoclosure.Ready
          (L0RimCoclosure.orderedWord (ports data root cubic closing injective triangles squares) last) ∧
        Nonempty (Col FullereneL0ColourContract.expanded
          (L0RimCoclosure.orderedWord (ports data root cubic closing injective triangles squares) last)) := by
  have perimeter := L0RedClosingColours.marked_perimeter data root C component boundary
    two connected sphere rotation cyclic first second cubic pathPort
  obtain ⟨closing,hexagon⟩ := L0RedClosingColours.supplied_closing data root cubic C tait
    first second small perimeter pathBlue pathRed
  have profile := L0RedClosingColours.supplied_colours data root cubic C tait closing
    perimeter pathBlue pathRed lastPort redEdge
  obtain ⟨triangles,squares⟩ := Realization.girth_of_cyclicallyFive data regular cyclic (by omega)
  have injective := L0RedClosingSeparation.vertex_injective (realization data root cubic closing)
    (fun d => C (data.toRotationSystem.edgeOf d)) profile triangles squares regular cyclic (by omega)
  obtain ⟨history,proper,rim⟩ := L0RedClosingExchange.repairs data root cubic closing injective
    triangles squares C tait profile
  refine ⟨closing,injective,triangles,squares,_,history,proper,?_,rim⟩
  rw [L0RedClosingExchange.word_last data root cubic closing injective triangles squares C profile]
  exact Or.inl ⟨L0RedClosingExchange.rimEdges,L0RedClosingExchange.literal_rim⟩

end
end Mettapedia.GraphTheory.FourColor.L0RedClosingNative
