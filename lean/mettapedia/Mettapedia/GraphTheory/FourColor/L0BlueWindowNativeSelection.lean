import Mettapedia.GraphTheory.FourColor.L0BlueWindowNativeIso
import Mettapedia.GraphTheory.FourColor.L0BlueWindowSelection

/-! # A native blue window selects a compatible rim repair

The exact occurrence supplies the sewn representation and noncrossing
for every actual current outside field. Palette changes and the count
exchange history stay in the original native class. The final witness
colours the literal larger rim and shares the complete repaired exterior.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueWindowNativeSelection

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open PortTangleKempeHistory VertexShoreKempeTransport
open L0RedClosingTrace L0BlueWindowNativeIso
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
    ¬ (L0BlueSourcePatch.F data root cubic closing).imageSide
      ((L0BlueSourcePatch.F data root cubic closing).dart p.val).snd)
  (triangles : Realization.TriangleFree (G := G)) (squares : Realization.FourCycleFree (G := G))
local instance nativeSelectionEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev e := iso data root cubic closing injective exposed triangles squares
abbrev T := Model data root cubic closing injective exposed
abbrev N := native data root cubic closing injective triangles squares
abbrev order := nativeOrder data root cubic closing injective triangles squares

def original (C : data.toRotationSystem.EdgeColoring Color) : Coloring (N data root cubic closing injective triangles squares) :=
  L0RedClosingExchange.initial data root cubic closing injective triangles squares C

def pulled (C : data.toRotationSystem.EdgeColoring Color) : Coloring (T data root cubic closing injective exposed) :=
  (e data root cubic closing injective exposed triangles squares).symm.map
    (original data root cubic closing injective triangles squares C)

def normalColour (x : Color) : Color := Color.swap blue purple (Color.swap red blue x)
def normalised (C : data.toRotationSystem.EdgeColoring Color) : Coloring (T data root cubic closing injective exposed) :=
  globalSwitch (T data root cubic closing injective exposed)
    (globalSwitch (T data root cubic closing injective exposed)
      (pulled data root cubic closing injective exposed triangles squares C) .redBlue) .bluePurple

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

theorem normalised_history (C : data.toRotationSystem.EdgeColoring Color) :
    History (T data root cubic closing injective exposed)
      (pulled data root cubic closing injective exposed triangles squares C)
      (normalised data root cubic closing injective exposed triangles squares C) :=
  (globalSwitch_history _ _ .redBlue).trans _ (globalSwitch_history _ _ .bluePurple)

theorem normalised_colour (C : data.toRotationSystem.EdgeColoring Color) (d : ModelDart data root) :
    (normalised data root cubic closing injective exposed triangles squares C).color d =
      normalColour (C (data.toRotationSystem.edgeOf (raw data root cubic closing injective exposed d))) := by
  rw [normalised,globalSwitch_color,globalSwitch_color,pulled_colour]
  rfl

variable (C : data.toRotationSystem.EdgeColoring Color)
  (tait : data.toRotationSystem.IsTaitEdgeColoring C)
  (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)

include profile in
theorem normalised_local : restrict₁ L0BlueWindow.patch (R data root cubic closing injective exposed)
    (normalised data root cubic closing injective exposed triangles squares C) = L0BlueWindow.profile 9 := by
  apply Coloring.ext'
  funext d
  change (normalised data root cubic closing injective exposed triangles squares C).color (emb₁ d) = _
  rw [normalised_colour,raw_left]
  change normalColour (reading data root C (localSlot d)) = _
  rw [profile]
  have finite : ∀ d : L0BlueWindow.LocalDart, normalColour (L0BlueClosingGeometry.colours (localSlot d)) =
      (L0BlueWindow.profile 9).color d := by decide +kernel
  exact finite d

include profile in
theorem normalised_word : word (restrict₂ L0BlueWindow.patch (R data root cubic closing injective exposed)
    (normalised data root cubic closing injective exposed triangles squares C)) = L0BlueWindow.outsideWord 9 := by
  funext p
  change (normalised data root cubic closing injective exposed triangles squares C).color (emb₂ (.inr p)) = _
  rw [normalised_colour,raw_right]
  change normalColour (C (data.toRotationSystem.edgeOf
    (L0BlueSourceNative.ports data root cubic closing injective exposed (L0BlueWindow.contactOrder p)).val.val)) = _
  rw [L0BlueSourceNative.ports_val]
  have reverse : data.toRotationSystem.edgeOf
      (L0BlueSourcePatch.rawDart data root cubic closing (.inr (L0BlueWindow.contactOrder p))).symm =
        data.toRotationSystem.edgeOf
          (L0BlueSourcePatch.rawDart data root cubic closing (.inr (L0BlueWindow.contactOrder p))) :=
    data.toRotationSystem.edge_alpha _
  rw [reverse]
  change normalColour (reading data root C (L0BlueSourcePatch.coordinates (.inr (L0BlueWindow.contactOrder p)))) = _
  rw [profile]
  have finite : ∀ p : L0BlueWindow.Contact,
      normalColour (L0BlueClosingGeometry.colours (L0BlueSourcePatch.coordinates (.inr (L0BlueWindow.contactOrder p)))) =
        L0BlueWindow.outsideWord 9 p := by decide +kernel
  exact finite p

variable (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
  (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
  (rotation : VertexRotationCyclic data.toRotationSystem)
  (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
    (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)

include exposed tait profile sphere two connected rotation dual in
/-- Every blue source field in the stated native geometric scope reaches
finishing within its own actual exterior Kempe class. -/
theorem reachable_ready :
    ∃ current : Coloring (N data root cubic closing injective triangles squares),
      History (N data root cubic closing injective triangles squares)
        (original data root cubic closing injective triangles squares C) current ∧
      IsProper current ∧ L0RimCoclosure.Ready (L0RimCoclosure.orderedWord
        (order data root cubic closing injective triangles squares) current) := by
  let iso := e data root cubic closing injective exposed triangles squares
  let start := normalised data root cubic closing injective exposed triangles squares C
  have pulledProper := iso.symm.proper (original data root cubic closing injective triangles squares C)
    (VertexShoreKempeTransport.sourceView_proper data (nativeKeep data root)
      (L0RedClosingPath.outer data root cubic closing injective triangles squares) C tait)
  have properStart : IsProper start := (normalised_history data root cubic closing injective exposed triangles squares C).isProper _ pulledProper
  obtain ⟨current,history,proper,ready⟩ := L0BlueWindowSelection.reachable_ready
    (R data root cubic closing injective exposed)
    (L0BlueSourceNative.outside_cubic data root cubic closing injective exposed sphere.cubic) start
    (fun c hc j => L0BlueSourceNative.outside_noncrossing data root cubic closing injective exposed sphere two connected rotation dual
      c hc (L0BlueWindow.pair j)) properStart
    (normalised_local data root cubic closing injective exposed triangles squares C profile)
    (normalised_word data root cubic closing injective exposed triangles squares C profile)
  have allHistory := (normalised_history data root cubic closing injective exposed triangles squares C).trans _ history
  have mapped := iso.history allHistory
  rw [map_pulled] at mapped
  refine ⟨iso.map current,mapped,iso.proper current proper,?_⟩
  rw [iso_ordered_word]
  exact ready

include exposed tait profile sphere two connected rotation dual in
/-- The ready field and existing finishing law share the same complete
intermediate exterior. The reconstructed rim is a literal colouring. -/
theorem repairs :
    ∃ current : Coloring (N data root cubic closing injective triangles squares),
      History (N data root cubic closing injective triangles squares)
        (original data root cubic closing injective triangles squares C) current ∧
      IsProper current ∧ ∃ rim : Fin 9 → Color,
        FullereneL0ColourContract.NewExtension
          (L0RimCoclosure.orderedWord (order data root cubic closing injective triangles squares) current) rim := by
  obtain ⟨current,history,proper,ready⟩ := reachable_ready data root cubic closing injective exposed triangles squares
    C tait profile sphere two connected rotation dual
  obtain ⟨last,finish,properLast,rim,extension⟩ := L0RimCoclosure.physical_ready_repair
    (N data root cubic closing injective triangles squares) (order data root cubic closing injective triangles squares)
    (Compositional.CyclicBoundaryMatching.isCubic_vertexSidePortTangle data (nativeKeep data root)
      (L0RedClosingPath.outer data root cubic closing injective triangles squares) sphere.cubic)
    current proper ready (native_noncrossing data root cubic closing injective triangles squares sphere two connected rotation dual current proper)
  exact ⟨last,history.trans _ finish,properLast,rim,extension⟩

end
end Mettapedia.GraphTheory.FourColor.L0BlueWindowNativeSelection
