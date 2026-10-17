import Mettapedia.GraphTheory.FourColor.L0BlueNativeRepair
import Mettapedia.GraphTheory.FourColor.L0RedClosingNative

/-! # Both closing colours of the marked pentagon-pair source repair

The canonical original path and marked two-pentagon component force the
closing edge to be red or blue. The direct red exchange and the blue
class-count selection exhaust these cases. Both preserve the same original
exterior class and yield a literal larger-rim colouring. Recognition of
this marked source in every smaller-path class remains separate.
-/
namespace Mettapedia.GraphTheory.FourColor.L0MarkedPairNativeRepair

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
local instance markedRepairEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

include cubic in
theorem closing_colour_cases (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (perimeter : ∀ i, reading data root C (L0RedClosingColours.perimeterSlot i) =
      L0WiredCapSource.alternating i) :
    reading data root C (11,2)=red ∨ reading data root C (11,2)=blue := by
  have twoZero : reading data root C (2,0) = blue :=
    (congrArg C (data.toRotationSystem.edge_alpha (dart data root (1,1)))).trans (perimeter 1)
  have two := L0RedClosingColours.star_of_two data root cubic C tait 2 0 1 (by decide) twoZero (perimeter 2)
  have purpleZero : reading data root C (11,0)=purple :=
    (congrArg C (data.toRotationSystem.edge_alpha (dart data root (2,2)))).trans (two 2)
  have different : reading data root C (11,2)≠purple := by
    intro same
    exact (by decide : (2 : Fin 3)≠0)
      (L0RedClosingColours.reading_injective data root cubic C 11 (same.trans purpleZero.symm))
  have finite : ∀ x : Color, x≠0 → x≠purple → x=red ∨ x=blue := by decide +kernel
  exact finite _ (tait _) different

/-- Every source field in this geometric and canonical-path subclass
admits a genuine component history and compatible larger-rim witness.
No closing-colour choice or future matching is an input. -/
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
    (lastPort : reading data root C (10,1) = purple) :
    ∃ closing : Closings data root, ∃ injective : Function.Injective (vertex data root),
      ∃ triangles : Realization.TriangleFree (G := G),
      ∃ squares : Realization.FourCycleFree (G := G),
      ∃ last : Coloring (native data root cubic closing injective triangles squares),
        AtomicHistory (native data root cubic closing injective triangles squares)
          (L0RedClosingExchange.initial data root cubic closing injective triangles squares C) last ∧
        IsProper last ∧ L0RimCoclosure.Ready
          (L0RimCoclosure.orderedWord (ports data root cubic closing injective triangles squares) last) ∧
        Nonempty (Col FullereneL0ColourContract.expanded
          (L0RimCoclosure.orderedWord (ports data root cubic closing injective triangles squares) last)) := by
  have perimeter := L0RedClosingColours.marked_perimeter data root C component boundary
    two connected sphere rotation cyclic first second cubic pathPort
  rcases closing_colour_cases data root cubic C tait perimeter with redEdge | blueEdge
  · obtain ⟨closing,inj,triangles,squares,last,history,proper,ready,rim⟩ :=
      L0RedClosingNative.marked_pair_rim_repair data root cubic C tait component boundary regular cyclic space
        sphere two connected rotation first second small pathPort pathBlue pathRed lastPort redEdge
    exact ⟨closing,inj,triangles,squares,last,
      PortTangleKempeAtomicHistory.History.toAtomic _ history,proper,ready,rim⟩
  · obtain ⟨closing,inj,triangles,squares,last,history,proper,rim,extension,coloured⟩ :=
      L0BlueNativeRepair.marked_pair_rim_repair data root cubic C tait component boundary regular cyclic space
        sphere two connected rotation first second small pathPort pathBlue pathRed lastPort blueEdge
    exact ⟨closing,inj,triangles,squares,last,history,proper,Or.inl ⟨rim,extension⟩,coloured⟩

end
end Mettapedia.GraphTheory.FourColor.L0MarkedPairNativeRepair
