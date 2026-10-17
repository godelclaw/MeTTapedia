import Mettapedia.GraphTheory.FourColor.L0BlueClosingComponent
import Mettapedia.GraphTheory.FourColor.RotationShoreKempeLift

/-! # Whole source components of the native blue exchange

The marked component is the original eight-edge cap cycle. The supplied
boundary-free exterior component lifts to a whole component of the same
complete source colouring, with every edge incident to the old path fixed.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueSourceComponents

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open VertexShoreKempeTransport PortTangleKempeHistory
open L0RedClosingTrace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def markedMask (s : Slot) : Prop := s.1.val < 8 ∧
  (L0BlueClosingGeometry.colours s = red ∨ L0BlueClosingGeometry.colours s = blue)
  deriving Decidable
def markedChain : Fin 16 → Slot :=
  ![(2,1),(3,0),(3,1),(4,0),(4,2),(5,0),(5,1),(6,0),
    (6,1),(7,0),(7,1),(0,0),(0,2),(1,0),(1,1),(2,0)]

private theorem marked_active : ∀ s, markedMask s → pairActiveColor .redBlue (L0BlueClosingGeometry.colours s) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem marked_edges : ∀ s, markedMask s → ∃ t, flip s = some t ∧ markedMask t := by decide +kernel
private theorem marked_stars : ∀ s t, markedMask s →
    pairActiveColor .redBlue (L0BlueClosingGeometry.colours (s.1,t)) → markedMask (s.1,t) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem marked_covers : ∀ s, markedMask s ↔ ∃ i, markedChain i = s := by decide +kernel
private theorem marked_steps : ∀ i : Fin 15,
    (markedChain i.castSucc).1 = (markedChain i.succ).1 ∨
      flip (markedChain i.castSucc) = some (markedChain i.succ) := by decide +kernel
private theorem first_of_marked : ∀ s, markedMask s → L0RedClosingExchange.slotKeep s.1 →
    L0BlueClosingExchange.firstMask s := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
local instance sourceComponentsEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def edge (s : Slot) : G.edgeSet := data.toRotationSystem.edgeOf (dart data root s)

include cubic closing in
theorem edge_flip (s t : Slot) (known : flip s = some t) : edge data root s = edge data root t :=
  ((congrArg data.toRotationSystem.edgeOf (dart_flip data root cubic closing s t known)).symm.trans
    (data.toRotationSystem.edge_alpha _)).symm

include cubic closing in
theorem edge_eq_iff (injective : Function.Injective (vertex data root)) (s t : Slot)
    (recorded : ∃ u, flip s = some u) :
    edge data root s = edge data root t ↔ s = t ∨ flip s = some t := by
  constructor
  · intro same
    rcases data.toRotationSystem.edge_fiber_two_cases rfl same.symm with same | reverse
    · exact Or.inl (((realization data root cubic closing).dart_injective injective same).symm)
    · obtain ⟨u,known⟩ := recorded
      have actual : dart data root u = dart data root t :=
        (dart_flip data root cubic closing s u known).symm.trans reverse.symm
      have ut := (realization data root cubic closing).dart_injective injective actual
      exact Or.inr (ut ▸ known)
  · rintro (rfl | known)
    · rfl
    · exact edge_flip data root cubic closing s t known

variable (C : data.toRotationSystem.EdgeColoring Color)
  (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
include profile

theorem contact_colour : C (edge data root (2,1)) = red := profile (2,1)

def X : (C.bicoloredSubgraph red blue).ConnectedComponent :=
  (C.bicoloredSubgraph red blue).connectedComponentMk
    ⟨edge data root (2,1),Or.inl (contact_colour data root C profile)⟩
def Y : (C.bicoloredSubgraph red purple).ConnectedComponent :=
  (C.bicoloredSubgraph red purple).connectedComponentMk
    ⟨edge data root (2,1),Or.inl (contact_colour data root C profile)⟩

abbrev fullKeep : V → Prop := fun _ => True
def fullOuter : RetainedDart data.toRotationSystem (fullKeep (V := V)) := ⟨dart data root (2,1),trivial⟩
abbrev full := vertexSidePortTangle data (fullKeep (V := V)) (fullOuter data root)
abbrev fullField := sourceView data (fullKeep (V := V)) (fullOuter data root) C
def fullRoot : ShoreD data (fullKeep (V := V)) :=
  PartialCubicShoreRegion.slot data (fullKeep (V := V)) (realization data root cubic closing) (2,1) trivial
abbrev markedSelected := PartialCubicShoreRegion.selected data (fullKeep (V := V))
  (realization data root cubic closing) markedMask

theorem full_read (d : ShoreD data (fullKeep (V := V))) (s : Slot)
    (same : ambientDart data (fullKeep (V := V)) d = dart data root s) :
    (fullField data root C).color d = L0BlueClosingGeometry.colours s := by
  change C (data.toRotationSystem.edgeOf (ambientDart data (fullKeep (V := V)) d)) = _
  rw [same]
  exact profile s

theorem marked_region : KempeRegion (full data root) (fullField data root C) .redBlue
    (markedSelected data root cubic closing) := by
  apply PartialCubicShoreRegion.region data (fullKeep (V := V)) (fullOuter data root)
    (realization data root cubic closing) _ .redBlue markedMask L0BlueClosingGeometry.colours
    (full_read data root C profile) marked_active
  · intro s hs
    obtain ⟨t,known,closed⟩ := marked_edges s hs
    exact ⟨t,known,fun _ => closed⟩
  · exact marked_stars

theorem marked_connected (d : ShoreD data (fullKeep (V := V))) :
    markedSelected data root cubic closing d ↔
      KempeConnected (full data root) (fullField data root C) .redBlue
        (fullRoot data root cubic closing) d := by
  apply PartialCubicShoreRegion.chain_component data (fullKeep (V := V)) (fullOuter data root)
    (realization data root cubic closing) _ .redBlue markedMask
    (marked_region data root cubic closing C profile) markedChain (fun _ => trivial) marked_covers marked_steps
  exact PartialCubicShoreRegion.ambient_slot data (fullKeep (V := V)) _ _ _

include cubic closing in
theorem marked_component (e : G.edgeSet) :
    e ∈ C.kempeComponentSet red blue (X data root C profile) ↔
      ∃ s, markedMask s ∧ edge data root s = e := by
  have active : pairActiveDart (fullField data root C) .redBlue (fullRoot data root cubic closing) := by
    have chosen : markedSelected data root cubic closing (fullRoot data root cubic closing) :=
      ⟨(2,1),by decide,PartialCubicShoreRegion.ambient_slot data (fullKeep (V := V)) _ _ _⟩
    exact (marked_region data root cubic closing C profile).active _ chosen
  have noPort (p : BoundaryDart data.toRotationSystem (fullKeep (V := V))) :
      ¬ KempeConnected (full data root) (fullField data root C) .redBlue
        (fullRoot data root cubic closing) (.inr p) := fun _ => p.property trivial
  obtain ⟨image,members,kept⟩ := RotationShoreKempeLift.closed_component data.toRotationSystem
    (fullKeep (V := V)) (fullOuter data root) C .redBlue (fullRoot data root cubic closing) active noPort
  have rootEdge : RotationShoreKempeLift.edge data.toRotationSystem (fullKeep (V := V))
      (fullRoot data root cubic closing) = edge data root (2,1) :=
    congrArg data.toRotationSystem.edgeOf
      (PartialCubicShoreRegion.ambient_slot data (fullKeep (V := V)) _ _ _)
  have sameK : (C.bicoloredSubgraph red blue).connectedComponentMk
      ⟨RotationShoreKempeLift.edge data.toRotationSystem (fullKeep (V := V)) (fullRoot data root cubic closing),active⟩ =
      X data root C profile := congrArg _ (Subtype.ext rootEdge)
  simp only [TaitColorPair.colors] at image
  rw [sameK] at image
  constructor
  · intro h
    obtain ⟨d,connected,original⟩ := (image e).mp h
    obtain ⟨s,hs,same⟩ := (marked_connected data root cubic closing C profile d).mpr connected
    exact ⟨s,hs,(congrArg data.toRotationSystem.edgeOf same).symm.trans original⟩
  · rintro ⟨s,hs,rfl⟩
    let d := PartialCubicShoreRegion.slot data (fullKeep (V := V)) (realization data root cubic closing) s trivial
    have selected : markedSelected data root cubic closing d :=
      ⟨s,hs,PartialCubicShoreRegion.ambient_slot data (fullKeep (V := V)) _ _ _⟩
    exact (image _).mpr ⟨d,(marked_connected data root cubic closing C profile d).mp selected,
      congrArg data.toRotationSystem.edgeOf (PartialCubicShoreRegion.ambient_slot data (fullKeep (V := V)) _ _ _)⟩

variable (injective : Function.Injective (vertex data root))
  (triangles : Realization.TriangleFree (G := G))
  (squares : Realization.FourCycleFree (G := G))

/-- The boundary-free native component is exactly the whole source
component at the same original edge. Its switch commutes pointwise. -/
theorem cross_lift
    (noPort : ∀ p, ¬ L0BlueClosingComponent.selected data root cubic closing injective triangles squares C profile
      (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p))) :
    (∀ e, e ∈ C.kempeComponentSet red purple (Y data root C profile) ↔
      ∃ d, L0BlueClosingComponent.selected data root cubic closing injective triangles squares C profile d ∧
        originalEdge data (L0RedClosingPath.keep data root) d = e) ∧
    (∀ d, originalEdge data (L0RedClosingPath.keep data root) d ∈
        C.kempeComponentSet red purple (Y data root C profile) ↔
      L0BlueClosingComponent.selected data root cubic closing injective triangles squares C profile d) ∧
    (∀ e, e ∈ C.kempeComponentSet red purple (Y data root C profile) →
      ∀ v ∈ data.toRotationSystem.endpoints e, L0RedClosingPath.keep data root v) ∧
    sourceView data (L0RedClosingPath.keep data root)
      (L0RedClosingPath.outer data root cubic closing injective triangles squares)
      (C.swapOnKempeComponent red purple (Y data root C profile)) =
        L0BlueClosingComponent.exchanged data root cubic closing injective triangles squares C profile ∧
    (∀ e v, v ∈ data.toRotationSystem.endpoints e → ¬ L0RedClosingPath.keep data root v →
      C.swapOnKempeComponent red purple (Y data root C profile) e = C e) := by
  have noPorts (p : BoundaryDart data.toRotationSystem (L0RedClosingPath.keep data root)) :
      ¬ L0BlueClosingComponent.selected data root cubic closing injective triangles squares C profile (.inr p) := by
    obtain ⟨q,rfl⟩ := (L0BlueClosingExchange.order data root cubic closing injective triangles squares).surjective p
    exact noPort q
  let r := L0BlueClosingComponent.crossRoot data root cubic closing injective
  let active := L0BlueClosingComponent.root_active data root cubic closing injective triangles squares C profile
  let o := L0RedClosingPath.outer data root cubic closing injective triangles squares
  obtain ⟨image,members,kept⟩ := RotationShoreKempeLift.closed_component data.toRotationSystem
    (L0RedClosingPath.keep data root) o C .redPurple r active noPorts
  have changed := RotationShoreKempeLift.switch_commutes data.toRotationSystem
    (L0RedClosingPath.keep data root) o C .redPurple r active noPorts
  have rootEdge : RotationShoreKempeLift.edge data.toRotationSystem (L0RedClosingPath.keep data root) r =
      edge data root (2,1) := congrArg data.toRotationSystem.edgeOf
        (L0BlueClosingComponent.root_dart data root cubic closing injective)
  have sameK : (C.bicoloredSubgraph red purple).connectedComponentMk
      ⟨RotationShoreKempeLift.edge data.toRotationSystem (L0RedClosingPath.keep data root) r,active⟩ =
      Y data root C profile := congrArg _ (Subtype.ext rootEdge)
  simp only [TaitColorPair.colors] at image members kept changed
  rw [sameK] at image members kept changed
  exact ⟨image,members,kept,changed⟩

/-- The two source components have exactly the original contact edge.
This transports the native dart statement without identifying ports. -/
theorem only_contact
    (noPort : ∀ p, ¬ L0BlueClosingComponent.selected data root cubic closing injective triangles squares C profile
      (.inr (L0BlueClosingExchange.order data root cubic closing injective triangles squares p)))
    (contact : ∀ d, L0BlueClosingExchange.firstSelected data root cubic closing d ∧
      L0BlueClosingComponent.selected data root cubic closing injective triangles squares C profile d ↔
      ambientDart data (L0RedClosingPath.keep data root) d = dart data root (2,1) ∨
        ambientDart data (L0RedClosingPath.keep data root) d = dart data root (3,0)) :
    ∀ e, e ∈ C.kempeComponentSet red blue (X data root C profile) →
      e ∈ C.kempeComponentSet red purple (Y data root C profile) → e = edge data root (2,1) := by
  obtain ⟨image,members,kept,changed,fixed⟩ := cross_lift data root cubic closing C profile injective triangles squares noPort
  intro e hx hy
  obtain ⟨s,hs,same⟩ := (marked_component data root cubic closing C profile e).mp hx
  have atVertex : vertex data root s.1 ∈ data.toRotationSystem.endpoints e := by
    apply data.toRotationSystem.mem_endpoints_iff.mpr
    exact ⟨dart data root s,data.toRotationSystem.mem_dartsOn.mpr same,dart_fst data root s⟩
  have retained := kept e hy _ atVertex
  let d := PartialCubicShoreRegion.slot data (L0RedClosingPath.keep data root)
    (realization data root cubic closing) s retained
  have observed : ambientDart data (L0RedClosingPath.keep data root) d = dart data root s :=
    PartialCubicShoreRegion.ambient_slot data (L0RedClosingPath.keep data root) _ _ _
  have first : L0BlueClosingExchange.firstSelected data root cubic closing d := by
    have hk := (L0RedClosingExchange.kept data root injective s.1).mp retained
    exact ⟨s,first_of_marked s hs hk,observed⟩
  have oldEdge : originalEdge data (L0RedClosingPath.keep data root) d = e :=
    (congrArg data.toRotationSystem.edgeOf observed).trans same
  have second := (members d).mp (oldEdge.symm ▸ hy)
  rcases (contact d).mp ⟨first,second⟩ with raw | raw
  · exact oldEdge.symm.trans (congrArg data.toRotationSystem.edgeOf raw)
  · exact oldEdge.symm.trans ((congrArg data.toRotationSystem.edgeOf raw).trans
      (edge_flip data root cubic closing (2,1) (3,0) (by decide)).symm)

end
end Mettapedia.GraphTheory.FourColor.L0BlueSourceComponents
