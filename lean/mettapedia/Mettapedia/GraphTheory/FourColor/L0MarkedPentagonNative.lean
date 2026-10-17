import Mettapedia.GraphTheory.FourColor.L0MarkedPentagonPair
import Mettapedia.GraphTheory.FourColor.L0WiredCapNativeRecognition

/-! # The marked two-pentagon source supplies an actual native repair

The initial exterior is the literal restriction of the supplied complete
source colouring. The marked pair and canonical original path readings
supply the alternating boundary and smaller-path witness consumed by the
joint repair. No accepted profile or future colouring is a hypothesis.
-/
namespace Mettapedia.GraphTheory.FourColor.L0MarkedPentagonNative

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open L0WiredCapTrace L0WiredCapDecomposition
open VertexShoreKempeTransport L0MarkedPentagonPair
open NestedKempeRegionExchange PortTangleKempeHistory GoertzelV24TwoEdgeCutMinimality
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
local instance nativeMarkedPairEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev initial (C : data.toRotationSystem.EdgeColoring Color) :=
  sourceView data (nativeKeep data root) (nativeRoot data root cubic closing injective exposed) C

def pathReading (C : data.toRotationSystem.EdgeColoring Color)
    (d : FullereneL0ColourContract.OldD) : Color :=
  C (data.toRotationSystem.edgeOf (dart data root (L0WiredCapPath.pathSlot d)))

include cubic closing injective exposed in
theorem model_read (C : data.toRotationSystem.EdgeColoring Color) (d : ModelD data root) :
    (initial data root cubic closing injective exposed C).color
      ((isomorphism data root cubic closing injective exposed).darts d) =
        C (data.toRotationSystem.edgeOf (ambient data root cubic closing injective exposed d)) := by
  have coord : (isomorphism data root cubic closing injective exposed).darts d =
      retainedDartEquivInternalSumBoundary data.toRotationSystem (nativeKeep data root)
        (nativeDarts data root cubic closing injective exposed d) := by
    dsimp only [PortTangleKempeIsomorphism.Iso.darts,isomorphism,
      PortTangleKempeIsomorphism.ofRetainedDarts]
    exact OpenTangleIsomorphism.sumCoordinate _ _ _ _ _ d
  change C (originalEdge data (nativeKeep data root)
    ((isomorphism data root cubic closing injective exposed).darts d)) = _
  unfold originalEdge
  rw [coord]
  unfold ambientDart
  rw [Equiv.symm_apply_apply]
  rfl

include cubic closing injective exposed in
theorem cap_read (C : data.toRotationSystem.EdgeColoring Color) (d : L0WiredCapTangle.D) :
    (initial data root cubic closing injective exposed C).color
      (L0WiredCapNative.capDart data root cubic closing injective exposed d) =
        C (data.toRotationSystem.edgeOf (dart data root (capSlot d))) := by
  have read := model_read data root cubic closing injective exposed C
    (emb₁ (K := InternalDart data.toRotationSystem (QKeep data root)) (Z := Fin 3) d)
  have actual : ambient data root cubic closing injective exposed
      (emb₁ (K := InternalDart data.toRotationSystem (QKeep data root)) (Z := Fin 3) d) =
        dart data root (capSlot d) := by
    rcases d with ⟨e,b⟩ | (x|j)
    · cases b <;> rfl
    · rfl
    · rfl
  exact read.trans (congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d)) actual)

include cubic closing injective exposed in
theorem ordered_source_read (C : data.toRotationSystem.EdgeColoring Color) (p : Fin 6) :
    L0RimCoclosure.orderedWord (L0WiredCapNative.order data root cubic closing injective exposed)
      (initial data root cubic closing injective exposed C) p = pathReading data root C (.inr p) := by
  change C (data.toRotationSystem.edgeOf
      (L0WiredCapPath.ports data root cubic closing injective exposed p).val.val) = _
  have read := congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d))
    (L0WiredCapPath.ports_val data root cubic closing injective exposed p)
  exact read.trans (congrArg C (data.toRotationSystem.edge_alpha _))

include cubic closing in
theorem path_halves (C : data.toRotationSystem.EdgeColoring Color)
    (path : ∀ e : Fin 3, pathReading data root C (.inl (e,false)) = ![purple,blue,red] e)
    (i : FullereneL0ColourContract.OldI) :
    pathReading data root C (.inl i) = ![purple,blue,red] i.1 := by
  rcases i with ⟨e,b⟩
  cases b with
  | false => exact path e
  | true =>
    have reverse := dart_flip data root cubic closing _ _
      (L0WiredCapPath.pathSlot_flip (e,false))
    have read := congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d)) reverse
    change C (data.toRotationSystem.edgeOf
      (data.toRotationSystem.alpha (dart data root (L0WiredCapPath.pathSlot (.inl (e,false)))))) =
        pathReading data root C (.inl (e,true)) at read
    rw [data.toRotationSystem.edge_alpha] at read
    exact read.symm.trans (path e)

include cubic in
theorem source_star (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C) (v : Vertex)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ProperColorTriple (C (data.toRotationSystem.edgeOf (dart data root (v,i))))
      (C (data.toRotationSystem.edgeOf (dart data root (v,j))))
      (C (data.toRotationSystem.edgeOf (dart data root (v,k)))) :=
  ⟨tait _,tait _,tait _,(colour_injective_at data root cubic C v).ne ij,
    (colour_injective_at data root cubic C v).ne ik,(colour_injective_at data root cubic C v).ne jk⟩

include cubic closing injective exposed in
/-- The supplied original three path-edge colours and full source
properness derive the literal smaller-path extension for its restriction. -/
theorem old_extension (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (path : ∀ e : Fin 3, pathReading data root C (.inl (e,false)) = ![purple,blue,red] e) :
    FullereneL0ColourContract.OldExtension
      (L0RimCoclosure.orderedWord (L0WiredCapNative.order data root cubic closing injective exposed)
        (initial data root cubic closing injective exposed C)) ![purple,blue,red] := by
  let w := L0RimCoclosure.orderedWord (L0WiredCapNative.order data root cubic closing injective exposed)
    (initial data root cubic closing injective exposed C)
  have read (p : Fin 6) : w p = pathReading data root C (.inr p) :=
    ordered_source_read data root cubic closing injective exposed C p
  have half := path_halves data root cubic closing C path
  change FullereneL0ColourContract.OldExtension w ![purple,blue,red]
  unfold FullereneL0ColourContract.OldExtension
  refine ⟨?_,?_,?_,?_⟩
  · change ProperColorTriple (w 0) (![purple,blue,red] 0) (w 5)
    rw [read 0,read 5,← half (0,false)]
    exact source_star data root cubic C tait 3 1 2 0 (by decide) (by decide) (by decide)
  · change ProperColorTriple (![purple,blue,red] 0) (![purple,blue,red] 1) (w 4)
    rw [read 4,← half (0,true),← half (1,false)]
    exact source_star data root cubic C tait 8 1 2 0 (by decide) (by decide) (by decide)
  · change ProperColorTriple (![purple,blue,red] 1) (w 1) (![purple,blue,red] 2)
    rw [read 1,← half (1,true),← half (2,false)]
    exact source_star data root cubic C tait 9 0 1 2 (by decide) (by decide) (by decide)
  · change ProperColorTriple (![purple,blue,red] 2) (w 2) (w 3)
    rw [read 2,read 3,← half (2,true)]
    exact source_star data root cubic C tait 10 0 1 2 (by decide) (by decide) (by decide)

private theorem perimeter_slot : ∀ i : Fin 8,
    capSlot (L0WiredCapTangle.representative (L0WiredCapSource.boundaryEdge i)) = perimeterSlot i := by
  decide +kernel

omit closing injective exposed in
/-- An actual marked pair in this original path placement supplies the
repair input. The initial field is the restriction of this same source
colouring. No alternating colouring, profile or reachable future field
is assumed. Other placements and larger marked sides are not classified. -/
theorem marked_pair_reaches_ready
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
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (small : (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 6)
    (path : ∀ e : Fin 3, pathReading data root C (.inl (e,false)) = ![purple,blue,red] e)
    (pathPort : C (data.toRotationSystem.edgeOf (dart data root (3,0))) = red) :
    ∃ closing : Closings data root, ∃ injective : Function.Injective (vertex data root),
      ∃ exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired (P := diagram),
        ¬ (realization data root cubic closing).imageSide
          ((realization data root cubic closing).dart p.val).snd,
      ∃ last : Coloring (native data root cubic closing injective exposed),
        History (native data root cubic closing injective exposed)
          (initial data root cubic closing injective exposed C) last ∧
        IsProper last ∧ L0RimCoclosure.Ready
          (L0RimCoclosure.orderedWord (L0WiredCapNative.order data root cubic closing injective exposed) last) := by
  have pathBlue : C (data.toRotationSystem.edgeOf (dart data root (9,0))) = blue := by
    have reversed := data.toRotationSystem.edge_alpha (dart data root (8,2))
    change data.toRotationSystem.edgeOf (dart data root (9,0)) =
      data.toRotationSystem.edgeOf (dart data root (8,2)) at reversed
    exact (congrArg C reversed).trans (path 1)
  have pathRed : C (data.toRotationSystem.edgeOf (dart data root (9,2))) = red := path 2
  obtain ⟨readings,alternating⟩ := face_readings_of_marked_pair data root cubic C component
    boundary two connected sphere rotation cyclic first second small pathPort pathBlue pathRed
  obtain ⟨closing,injective,exposed⟩ := L0WiredCapCyclicFiveExposure.face_geometry
    data root cubic C tait readings regular cyclic space sphere two connected rotation
  refine ⟨closing,injective,exposed,?_⟩
  have proper := sourceView_proper data (nativeKeep data root)
    (nativeRoot data root cubic closing injective exposed) C tait
  have boundaryColour (i : Fin 8) :
      (initial data root cubic closing injective exposed C).color
        (L0WiredCapNative.capDart data root cubic closing injective exposed
          (L0WiredCapTangle.representative (L0WiredCapSource.boundaryEdge i))) =
        L0WiredCapSource.alternating i := by
    have read := cap_read data root cubic closing injective exposed C
      (L0WiredCapTangle.representative (L0WiredCapSource.boundaryEdge i))
    rw [perimeter_slot] at read
    exact read.trans (congrFun alternating i)
  exact L0WiredCapNative.reaches_ready data root cubic closing injective exposed sphere two connected
    rotation regular cyclic space dual (initial data root cubic closing injective exposed C) proper
    boundaryColour (old_extension data root cubic closing injective exposed C tait path)

omit closing injective exposed in
/-- The same supplied marked source field reconstructs the literal larger
rim under the independently admitted native endpoint hypotheses. -/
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
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card = 5)
    (second : (data.toRotationSystem.faceOrbit root).card = 5)
    (small : (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 5 ∨
      (data.toRotationSystem.faceOrbit (dart data root (5,0))).card = 6)
    (path : ∀ e : Fin 3, pathReading data root C (.inl (e,false)) = ![purple,blue,red] e)
    (pathPort : C (data.toRotationSystem.edgeOf (dart data root (3,0))) = red) :
    ∃ closing : Closings data root, ∃ injective : Function.Injective (vertex data root),
      ∃ exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired (P := diagram),
        ¬ (realization data root cubic closing).imageSide
          ((realization data root cubic closing).dart p.val).snd,
      ∀ (_three : L0ShoreBoundary.ThreeConnectedSource
          (L0WiredCapNative.sourceOutside data root cubic closing injective exposed)
          (L0WiredCapNative.order data root cubic closing injective exposed).symm)
        (_smallSource : BridgelessSphericalCubicMapData
          ((L0WiredCapNative.sourceOutside data root cubic closing injective exposed).composeRotationSystem
            FullereneL0Geometry.tree (L0WiredCapNative.order data root cubic closing injective exposed).symm))
        (_oldFaces : ∀ d, 5 ≤
          (((L0WiredCapNative.sourceOutside data root cubic closing injective exposed).composeRotationSystem
            FullereneL0Geometry.tree (L0WiredCapNative.order data root cubic closing injective exposed).symm).faceOrbit d).card)
        (_newFaces : ∀ d,
          (((L0WiredCapNative.sourceOutside data root cubic closing injective exposed).composeRotationSystem
            FullereneL0Geometry.pentagons (L0WiredCapNative.order data root cubic closing injective exposed).symm).faceOrbit d).card ≤ 6),
      ∃ last : Coloring (native data root cubic closing injective exposed),
        History (native data root cubic closing injective exposed)
          (initial data root cubic closing injective exposed C) last ∧
        IsProper last ∧ Nonempty (Col FullereneL0ColourContract.expanded
          (L0RimCoclosure.orderedWord (L0WiredCapNative.order data root cubic closing injective exposed) last)) := by
  obtain ⟨closing,injective,exposed,last,history,properLast,ready⟩ := marked_pair_reaches_ready
    data root cubic C tait component boundary regular cyclic space sphere two connected rotation dual
    first second small path pathPort
  refine ⟨closing,injective,exposed,?_⟩
  intro three smallSource oldFaces newFaces
  exact L0WiredCapNative.finish_ready data root cubic closing injective exposed sphere two connected
    rotation dual three smallSource oldFaces newFaces
    (initial data root cubic closing injective exposed C)
    (sourceView_proper data (nativeKeep data root)
      (nativeRoot data root cubic closing injective exposed) C tait)
    ⟨last,history,properLast,ready⟩

end
end Mettapedia.GraphTheory.FourColor.L0MarkedPentagonNative
