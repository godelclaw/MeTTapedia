import Mettapedia.GraphTheory.FourColor.L0FarPairNativeIso
import Mettapedia.GraphTheory.FourColor.L0FarPairRepair
import Mettapedia.GraphTheory.FourColor.L0FarPairColours
import Mettapedia.GraphTheory.FourColor.PartialCubicDartNormalForm
import Mettapedia.GraphTheory.FourColor.L0FarPairExposure

/-! # Direct native repair at the far pentagon-pair placement

Actual pentagonal periods and the marked source field determine the
local stars. Their colours and girth separate eleven source vertices.
Shared face potentials and cyclic-five facial incidence exclude returning
contacts. Spherical geometry then supplies the one outside matching, and
the direct plan chooses compatible exchanges and a literal rim witness.

The final source theorem derives vertex separation and all contact exposure.
Universal supply of this marked source remains separate.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairNativeRepair

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open PortTangleKempeHistory VertexShoreKempeTransport
open L0FarPairTrace L0FarPairNativeIso
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root) (injective : Function.Injective (vertex data root))
  (exposed : ∀ p : Realization.Unpaired (P := diagram),
    ¬ (L0FarPairSourcePatch.F data root cubic closing).imageSide
      ((L0FarPairSourcePatch.F data root cubic closing).dart p.val).snd)
  (triangles : Realization.TriangleFree (G := G)) (squares : Realization.FourCycleFree (G := G))
local instance nativeSelectionEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev e := iso data root cubic closing injective exposed triangles squares
abbrev T := Model data root cubic closing injective exposed
abbrev N := native data root cubic closing injective triangles squares
abbrev order := nativeOrder data root cubic closing injective triangles squares

def original (C : data.toRotationSystem.EdgeColoring Color) : Coloring (N data root cubic closing injective triangles squares) :=
  L0FarPairSourceField.initial data root cubic closing injective triangles squares C

def pulled (C : data.toRotationSystem.EdgeColoring Color) : Coloring (T data root cubic closing injective exposed) :=
  (e data root cubic closing injective exposed triangles squares).symm.map
    (original data root cubic closing injective triangles squares C)

theorem pulled_colour (C : data.toRotationSystem.EdgeColoring Color) (d : ModelDart data root) :
    (pulled data root cubic closing injective exposed triangles squares C).color d =
      C (data.toRotationSystem.edgeOf (raw data root cubic closing injective exposed d)) := by
  have value : (pulled data root cubic closing injective exposed triangles squares C).color d =
      (original data root cubic closing injective triangles squares C).color
        ((e data root cubic closing injective exposed triangles squares).darts d) := by cases d <;> rfl
  rw [value]
  change C (data.toRotationSystem.edgeOf (ambientDart data (nativeKeep data root)
    ((e data root cubic closing injective exposed triangles squares).darts d))) = _
  rw [iso_dart]

theorem map_pulled (C : data.toRotationSystem.EdgeColoring Color) :
    (e data root cubic closing injective exposed triangles squares).map
      (pulled data root cubic closing injective exposed triangles squares C) =
        original data root cubic closing injective triangles squares C := by
  apply Coloring.ext'
  funext d
  cases d <;> simp [pulled,PortTangleKempeIsomorphism.Iso.map,PortTangleKempeIsomorphism.Iso.darts,
    PortTangleKempeIsomorphism.Iso.symm]

variable (C : data.toRotationSystem.EdgeColoring Color)
  (tait : data.toRotationSystem.IsTaitEdgeColoring C)
  (profile : ∀ s, reading data root C s=L0FarPairTrace.colours s)

include profile in
theorem pulled_local : restrict₁ L0FarPairWindow.patch (R data root cubic closing injective exposed)
    (pulled data root cubic closing injective exposed triangles squares C)=L0FarPairWindow.profile false := by
  apply Coloring.ext'
  funext d
  change (pulled data root cubic closing injective exposed triangles squares C).color (emb₁ d)=_
  rw [pulled_colour,raw_left]
  change reading data root C (localSlot d)=_
  rw [profile]
  have finite : ∀ d : L0FarPairWindow.LocalDart, L0FarPairTrace.colours (localSlot d)=
      (L0FarPairWindow.profile false).color d := by decide +kernel
  exact finite d

include profile in
theorem pulled_word : word (restrict₂ L0FarPairWindow.patch (R data root cubic closing injective exposed)
    (pulled data root cubic closing injective exposed triangles squares C))=L0FarPairWindow.outsideWord := by
  funext p
  change (pulled data root cubic closing injective exposed triangles squares C).color (emb₂ (.inr p))=_
  rw [pulled_colour,raw_right]
  change C (data.toRotationSystem.edgeOf
    (L0FarPairSourceNative.ports data root cubic closing injective exposed (L0FarPairWindow.contactOrder p)).val.val)=_
  rw [L0FarPairSourceNative.ports_val]
  have reverse : data.toRotationSystem.edgeOf
      (L0FarPairSourcePatch.rawDart data root cubic closing
        (.inr (L0FarPairWindow.contactOrder p))).symm =
      data.toRotationSystem.edgeOf
        (L0FarPairSourcePatch.rawDart data root cubic closing
          (.inr (L0FarPairWindow.contactOrder p))) := data.toRotationSystem.edge_alpha _
  rw [reverse]
  change reading data root C (L0FarPairSourcePatch.coordinates (.inr (L0FarPairWindow.contactOrder p)))=_
  rw [profile]
  have finite : ∀ p : L0FarPairWindow.Contact,
      L0FarPairTrace.colours (L0FarPairSourcePatch.coordinates (.inr (L0FarPairWindow.contactOrder p)))=
        L0FarPairWindow.outsideWord p := by decide +kernel
  exact finite p

variable (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
  (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
  (rotation : VertexRotationCyclic data.toRotationSystem)
  (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
    (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)

include exposed tait profile sphere two connected rotation dual in
theorem repairs :
    ∃ last : Coloring (N data root cubic closing injective triangles squares),
      PortTangleKempeAtomicHistory.AtomicHistory (N data root cubic closing injective triangles squares)
        (original data root cubic closing injective triangles squares C) last ∧ IsProper last ∧
      Nonempty (Col FullereneL0ColourContract.expanded
        (L0RimCoclosure.orderedWord (order data root cubic closing injective triangles squares) last)) := by
  let iso := e data root cubic closing injective exposed triangles squares
  let start := pulled data root cubic closing injective exposed triangles squares C
  have properStart : IsProper start := iso.symm.proper _
    (VertexShoreKempeTransport.sourceView_proper data (nativeKeep data root)
      (L0FarPairPath.outer data root cubic closing injective triangles squares) C tait)
  have nc := L0FarPairSourceNative.outside_noncrossing data root cubic closing injective exposed
    sphere two connected rotation dual
    (restrict₂ L0FarPairWindow.patch (R data root cubic closing injective exposed) start)
    (isProper_restrict₂ _ _ properStart) .redPurple
  obtain ⟨last,history,proper,rim⟩ := L0FarPairRepair.reconstructs
    (R data root cubic closing injective exposed)
    (L0FarPairSourceNative.outside_cubic data root cubic closing injective exposed sphere.cubic)
    start properStart (pulled_local data root cubic closing injective exposed triangles squares C profile)
    (pulled_word data root cubic closing injective exposed triangles squares C profile) nc
  have mapped := iso.history history.toHistory
  rw [map_pulled] at mapped
  refine ⟨iso.map last,PortTangleKempeAtomicHistory.History.toAtomic _ mapped,iso.proper last proper,?_⟩
  rw [iso_ordered_word]
  exact rim

omit closing injective exposed triangles squares tait profile sphere two connected rotation dual in
/-- The clean-source scope is stated entirely by the original source's
vertices, contacts, two faces and marked component. No future matching
or successful field is a premise. -/
theorem clean_marked_pair_rim_repair
    (component : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈ C.kempeComponentSet red blue component ↔
      NestedKempeRegionExchange.Separates data.toRotationSystem (L0MarkedPentagonPair.faces data root) d)
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card=5)
    (second : (data.toRotationSystem.faceOrbit root).card=5)
    (separated : Function.Injective (vertex data root))
    (clean : ∀ p : Realization.Unpaired (P := diagram),
      ∀ v, (dart data root p.val).snd≠vertex data root v)
    (sourceTait : data.toRotationSystem.IsTaitEdgeColoring C)
    (pathPort : reading data root C (6,1)=blue)
    (pathBlue : reading data root C (8,2)=blue)
    (pathRed : reading data root C (9,2)=red)
    (lastPort : reading data root C (10,1)=purple) :
    ∃ closing : Closings data root,
    ∃ triangles : Realization.TriangleFree (G := G),
    ∃ squares : Realization.FourCycleFree (G := G),
    ∃ last : Coloring (L0FarPairPath.native data root cubic closing separated triangles squares),
      PortTangleKempeAtomicHistory.AtomicHistory
        (L0FarPairPath.native data root cubic closing separated triangles squares)
        (L0FarPairSourceField.initial data root cubic closing separated triangles squares C) last ∧ IsProper last ∧
      Nonempty (Col FullereneL0ColourContract.expanded
        (L0RimCoclosure.orderedWord (L0FarPairPath.ports data root cubic closing separated triangles squares) last)) := by
  let closing : Closings data root := pentagonal_closings data root cubic
    (L0MarkedPentagonPair.period_five data _ first)
    (L0MarkedPentagonPair.period_five data _ second)
  have exposure : ∀ p : Realization.Unpaired (P := diagram),
      ¬(L0FarPairSourcePatch.F data root cubic closing).imageSide
        ((L0FarPairSourcePatch.F data root cubic closing).dart p.val).snd := by
    rintro p ⟨v,same⟩
    exact clean p v same.symm
  have perimeter := L0FarPairColours.marked_perimeter data root C component boundary two connected sphere
    rotation cyclic first second cubic pathPort
  have colours := L0FarPairColours.supplied_colours data root cubic C sourceTait closing
    perimeter pathBlue pathRed lastPort
  obtain ⟨triangles,squares⟩ := Realization.girth_of_cyclicallyFive data regular cyclic (by omega)
  have primal : (rotationPrimalGraph data.toRotationSystem).Connected := by
    rwa [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
  have dual := orbitFaceInteriorDual_connected data.toRotationSystem sphere.cubic primal rotation
  obtain ⟨last,history,proper,rim⟩ := repairs data root cubic closing separated exposure triangles squares
    C sourceTait colours sphere two connected rotation dual
  exact ⟨closing,triangles,squares,last,history,proper,rim⟩

omit closing injective exposed triangles squares tait profile sphere two connected rotation dual in
/-- Actual source geometry and the same marked field supply every guard.
There is no source-injection, exposure, future-matching or repair premise. -/
theorem marked_pair_rim_repair
    (component : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, data.toRotationSystem.edgeOf d ∈ C.kempeComponentSet red blue component ↔
      NestedKempeRegionExchange.Separates data.toRotationSystem (L0MarkedPentagonPair.faces data root) d)
    (regular : G.IsRegularOfDegree 3) (cyclic : CyclicallyFiveEdgeConnected G)
    (space : 17 ≤ Fintype.card V)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (first : (data.toRotationSystem.faceOrbit (data.vertexRotation root)).card=5)
    (second : (data.toRotationSystem.faceOrbit root).card=5)
    (sourceTait : data.toRotationSystem.IsTaitEdgeColoring C)
    (pathPort : reading data root C (6,1)=blue)
    (pathBlue : reading data root C (8,2)=blue)
    (pathRed : reading data root C (9,2)=red)
    (lastPort : reading data root C (10,1)=purple) :
    ∃ closing : Closings data root,
    ∃ separated : Function.Injective (vertex data root),
    ∃ triangles : Realization.TriangleFree (G := G),
    ∃ squares : Realization.FourCycleFree (G := G),
    ∃ last : Coloring (L0FarPairPath.native data root cubic closing separated triangles squares),
      PortTangleKempeAtomicHistory.AtomicHistory
        (L0FarPairPath.native data root cubic closing separated triangles squares)
        (L0FarPairSourceField.initial data root cubic closing separated triangles squares C) last ∧ IsProper last ∧
      Nonempty (Col FullereneL0ColourContract.expanded
        (L0RimCoclosure.orderedWord (L0FarPairPath.ports data root cubic closing separated triangles squares) last)) := by
  let closing : Closings data root := pentagonal_closings data root cubic
    (L0MarkedPentagonPair.period_five data _ first)
    (L0MarkedPentagonPair.period_five data _ second)
  have perimeter := L0FarPairColours.marked_perimeter data root C component boundary two connected sphere
    rotation cyclic first second cubic pathPort
  have colours := L0FarPairColours.supplied_colours data root cubic C sourceTait closing
    perimeter pathBlue pathRed lastPort
  obtain ⟨triangles,squares⟩ := Realization.girth_of_cyclicallyFive data regular cyclic (by omega)
  have separated : Function.Injective (vertex data root) :=
    L0FarPairSeparation.vertex_injective (realization data root cubic closing)
      (fun d => C (data.toRotationSystem.edgeOf d)) colours triangles squares
  obtain ⟨potential,hp⟩ := L0FarPairCornerPotential.exists_potential data sphere two connected rotation C sourceTait
  have exposure := L0FarPairExposure.nine_ports_leave data root cubic closing separated triangles squares
    cyclic sphere two connected rotation C potential hp colours regular
  have primal : (rotationPrimalGraph data.toRotationSystem).Connected := by
    rwa [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
  have dual := orbitFaceInteriorDual_connected data.toRotationSystem sphere.cubic primal rotation
  obtain ⟨last,history,proper,rim⟩ := repairs data root cubic closing separated exposure triangles squares
    C sourceTait colours sphere two connected rotation dual
  exact ⟨closing,separated,triangles,squares,last,history,proper,rim⟩

end
end Mettapedia.GraphTheory.FourColor.L0FarPairNativeRepair
