import Mettapedia.GraphTheory.FourColor.L0BlueWindowNativeSelection
import Mettapedia.GraphTheory.FourColor.PortTangleKempeAtomicHistory

/-! # A marked pentagon pair supplies the native blue repair

The source has two marked pentagons and the canonical old path readings.
When the closing edge is blue, its actual rotations supply the complete
nine-contact window. The class-count argument then selects a finishing
field within the original exterior class, and the existing finishing law
reconstructs the literal larger rim. Every history can be refined to
single current maximal-component switches. The exterior size is arbitrary.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueNativeRepair

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCyclicOrder NestedKempeRegionExchange PortTangleKempeHistory
open L0RedClosingTrace L0RedClosingPath PortTangleKempeAtomicHistory
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
local instance blueRepairEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

/-- Source observations supply both the exact occurrence and the physical
history. No later matching, embedding or successful colouring is assumed. -/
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
    (blueEdge : reading data root C (11,2) = blue) :
    ∃ closing : Closings data root, ∃ injective : Function.Injective (vertex data root),
      ∃ triangles : Realization.TriangleFree (G := G),
      ∃ squares : Realization.FourCycleFree (G := G),
      ∃ last : Coloring (native data root cubic closing injective triangles squares),
        AtomicHistory (native data root cubic closing injective triangles squares)
          (L0RedClosingExchange.initial data root cubic closing injective triangles squares C) last ∧
        IsProper last ∧ ∃ rim : Fin 9 → Color,
          FullereneL0ColourContract.NewExtension
            (L0RimCoclosure.orderedWord (ports data root cubic closing injective triangles squares) last) rim ∧
          Nonempty (Col FullereneL0ColourContract.expanded
            (L0RimCoclosure.orderedWord (ports data root cubic closing injective triangles squares) last)) := by
  obtain ⟨closing,injective,exposed,profile,_,_,_⟩ :=
    L0BlueSourceNative.marked_pair_window data root cubic C tait component boundary regular cyclic space
      sphere two connected rotation first second small pathPort pathBlue pathRed lastPort blueEdge
  obtain ⟨triangles,squares⟩ := Realization.girth_of_cyclicallyFive data regular cyclic (by omega)
  have primal : (rotationPrimalGraph data.toRotationSystem).Connected := by
    rwa [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
  have dual := orbitFaceInteriorDual_connected data.toRotationSystem sphere.cubic primal rotation
  obtain ⟨last,history,proper,rim,extension⟩ := L0BlueWindowNativeSelection.repairs data root cubic closing
    injective exposed triangles squares C tait profile sphere two connected rotation dual
  exact ⟨closing,injective,triangles,squares,last,
    PortTangleKempeAtomicHistory.History.toAtomic _ history,proper,rim,extension,
    L0RimCoclosure.literal_rim extension⟩

end
end Mettapedia.GraphTheory.FourColor.L0BlueNativeRepair
