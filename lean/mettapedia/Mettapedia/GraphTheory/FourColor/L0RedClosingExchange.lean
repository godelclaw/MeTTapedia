import Mettapedia.GraphTheory.FourColor.L0RedClosingPath
import Mettapedia.GraphTheory.FourColor.L0RedClosingColours
import Mettapedia.GraphTheory.FourColor.PartialCubicShoreRegion
import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction

/-! # Two local exchanges finish the red closing-edge case

The first switch follows the marked eight-edge perimeter. In the same
intermediate field the red closing hexagon supplies a four-edge
red/purple path. Both masks are saturated in the entire actual exterior.
Their final six-port word has an explicit literal larger-rim witness.
-/
namespace Mettapedia.GraphTheory.FourColor.L0RedClosingExchange

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open VertexShoreKempeTransport PortTangleKempeHistory
open L0RedClosingTrace L0RedClosingPath
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def slotKeep (v : Vertex) : Prop := v ≠ 1 ∧ v ≠ 8 ∧ v ≠ 9 ∧ v ≠ 10
  deriving Decidable
def firstMask (s : Slot) : Prop := s.1.val < 8 ∧ s.1 ≠ 1 ∧
  (colours s = red ∨ colours s = blue)
  deriving Decidable
def secondMask (s : Slot) : Prop :=
  s ∈ ({(2,0),(2,2),(11,0),(11,2),(12,1),(12,0)} : Finset Slot)
  deriving Decidable
def afterFirst (s : Slot) : Color :=
  if firstMask s then Color.swap red blue (colours s) else colours s
def finalWord : Fin 6 → Color := ![purple,red,purple,blue,red,blue]
def rimEdges : Fin 9 → Color := ![blue,purple,blue,red,purple,blue,purple,red,red]
def firstChain : Fin 14 → Slot :=
  ![(2,0),(2,1),(3,0),(3,1),(4,0),(4,2),(5,0),
    (5,1),(6,0),(6,1),(7,0),(7,1),(0,0),(0,2)]
def secondChain : Fin 6 → Slot := ![(2,0),(2,2),(11,0),(11,2),(12,1),(12,0)]

private theorem first_chain_kept : ∀ i, slotKeep (firstChain i).1 := by decide +kernel
private theorem second_chain_kept : ∀ i, slotKeep (secondChain i).1 := by decide +kernel
private theorem first_chain_covers : ∀ s, firstMask s ↔ ∃ i, firstChain i = s := by decide +kernel
private theorem second_chain_covers : ∀ s, secondMask s ↔ ∃ i, secondChain i = s := by decide +kernel
private theorem first_chain_steps : ∀ i : Fin 13,
    (firstChain i.castSucc).1 = (firstChain i.succ).1 ∨
      flip (firstChain i.castSucc) = some (firstChain i.succ) := by decide +kernel
private theorem second_chain_steps : ∀ i : Fin 5,
    (secondChain i.castSucc).1 = (secondChain i.succ).1 ∨
      flip (secondChain i.castSucc) = some (secondChain i.succ) := by decide +kernel

private theorem range_keep : ∀ v, slotKeep v ↔ v ∉ Set.range pathVertex := by
  simp only [Set.mem_range]
  decide +kernel
private theorem first_active : ∀ s, firstMask s → pairActiveColor .redBlue (colours s) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem second_active : ∀ s, secondMask s → pairActiveColor .redPurple (afterFirst s) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem first_edges : ∀ s, firstMask s → ∃ t,
    flip s = some t ∧ (slotKeep t.1 → firstMask t) := by decide +kernel
private theorem second_edges : ∀ s, secondMask s → ∃ t,
    flip s = some t ∧ (slotKeep t.1 → secondMask t) := by decide +kernel
private theorem first_stars : ∀ s t, firstMask s →
    pairActiveColor .redBlue (colours (s.1,t)) → firstMask (s.1,t) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem second_stars : ∀ s t, secondMask s →
    pairActiveColor .redPurple (afterFirst (s.1,t)) → secondMask (s.1,t) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

theorem literal_rim : FullereneL0ColourContract.NewExtension finalWord rimEdges := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (triangles : Realization.TriangleFree (G := G))
  (squares : Realization.FourCycleFree (G := G))
local instance redExchangeEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev T := native data root cubic closing injective triangles squares
abbrev F := realization data root cubic closing
abbrev order := ports data root cubic closing injective triangles squares
abbrev outsideRoot := outer data root cubic closing injective triangles squares

def initial (C : data.toRotationSystem.EdgeColoring Color) : Coloring (T data root cubic closing injective triangles squares) :=
  sourceView data (keep data root) (outsideRoot data root cubic closing injective triangles squares) C
abbrev selected (mask : Slot → Prop) := PartialCubicShoreRegion.selected data (keep data root)
  (F data root cubic closing) mask

include injective in
theorem kept (v : Vertex) : keep data root (vertex data root v) ↔ slotKeep v :=
  (keep_iff data root injective v).trans (range_keep v).symm

include cubic closing injective triangles squares in
theorem initial_read (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s)
    (d : ShoreD data (keep data root)) (s : Slot)
    (same : ambientDart data (keep data root) d = dart data root s) :
    (initial data root cubic closing injective triangles squares C).color d = colours s := by
  change C (data.toRotationSystem.edgeOf (ambientDart data (keep data root) d)) = _
  rw [same]
  exact profile s

include cubic closing injective triangles squares in
theorem first_region (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s) :
    KempeRegion (T data root cubic closing injective triangles squares)
      (initial data root cubic closing injective triangles squares C) .redBlue
      (selected data root cubic closing firstMask) := by
  apply PartialCubicShoreRegion.region data (keep data root)
    (outsideRoot data root cubic closing injective triangles squares)
    (F data root cubic closing) _ .redBlue firstMask colours
    (initial_read data root cubic closing injective triangles squares C profile) first_active
  · intro s hs
    obtain ⟨t,known,closed⟩ := first_edges s hs
    exact ⟨t,known,fun h => closed ((kept data root injective t.1).mp h)⟩
  · exact first_stars

def first (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s) : Coloring (T data root cubic closing injective triangles squares) :=
  switchRegion _ (initial data root cubic closing injective triangles squares C) .redBlue
    (selected data root cubic closing firstMask)
    (first_region data root cubic closing injective triangles squares C profile)

include cubic closing injective triangles squares in
theorem first_read (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s)
    (d : ShoreD data (keep data root)) (s : Slot)
    (same : ambientDart data (keep data root) d = dart data root s) :
    (first data root cubic closing injective triangles squares C profile).color d = afterFirst s := by
  have selectedSame := PartialCubicShoreRegion.selected_slot data (keep data root)
    (F data root cubic closing) injective firstMask d s same
  change selected data root cubic closing firstMask d ↔ firstMask s at selectedSame
  change (if selected data root cubic closing firstMask d then
    Color.swap red blue ((initial data root cubic closing injective triangles squares C).color d)
    else (initial data root cubic closing injective triangles squares C).color d) = _
  simp only [selectedSame,initial_read data root cubic closing injective triangles squares C profile d s same,
    afterFirst]

include cubic closing injective triangles squares in
theorem second_region (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s) :
    KempeRegion (T data root cubic closing injective triangles squares)
      (first data root cubic closing injective triangles squares C profile) .redPurple
      (selected data root cubic closing secondMask) := by
  apply PartialCubicShoreRegion.region data (keep data root)
    (outsideRoot data root cubic closing injective triangles squares)
    (F data root cubic closing) _ .redPurple secondMask afterFirst
    (first_read data root cubic closing injective triangles squares C profile) second_active
  · intro s hs
    obtain ⟨t,known,closed⟩ := second_edges s hs
    exact ⟨t,known,fun h => closed ((kept data root injective t.1).mp h)⟩
  · exact second_stars

def last (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s) : Coloring (T data root cubic closing injective triangles squares) :=
  switchRegion _ (first data root cubic closing injective triangles squares C profile) .redPurple
    (selected data root cubic closing secondMask)
    (second_region data root cubic closing injective triangles squares C profile)

include cubic closing injective triangles squares in
theorem first_component (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s)
    (d : ShoreD data (keep data root)) :
    selected data root cubic closing firstMask d ↔
      KempeConnected (T data root cubic closing injective triangles squares)
        (initial data root cubic closing injective triangles squares C) .redBlue
        (.inr (order data root cubic closing injective triangles squares 0)) d := by
  apply PartialCubicShoreRegion.chain_component data (keep data root)
    (outsideRoot data root cubic closing injective triangles squares) (F data root cubic closing)
    _ .redBlue firstMask (first_region data root cubic closing injective triangles squares C profile)
    firstChain (fun i => (kept data root injective _).mpr (first_chain_kept i))
    first_chain_covers first_chain_steps
  exact (ports_val data root cubic closing injective triangles squares 0).trans
    (dart_flip data root cubic closing (1,1) (2,0) (by decide))

include cubic closing injective triangles squares in
theorem second_component (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s)
    (d : ShoreD data (keep data root)) :
    selected data root cubic closing secondMask d ↔
      KempeConnected (T data root cubic closing injective triangles squares)
        (first data root cubic closing injective triangles squares C profile) .redPurple
        (.inr (order data root cubic closing injective triangles squares 0)) d := by
  apply PartialCubicShoreRegion.chain_component data (keep data root)
    (outsideRoot data root cubic closing injective triangles squares) (F data root cubic closing)
    _ .redPurple secondMask (second_region data root cubic closing injective triangles squares C profile)
    secondChain (fun i => (kept data root injective _).mpr (second_chain_kept i))
    second_chain_covers second_chain_steps
  exact (ports_val data root cubic closing injective triangles squares 0).trans
    (dart_flip data root cubic closing (1,1) (2,0) (by decide))

include cubic closing injective triangles squares in
theorem port_selected (mask : Slot → Prop)
    (edge : ∀ s, mask s → ∃ t, flip s = some t)
    (p : Fin 6) :
    selected data root cubic closing mask (.inr (order data root cubic closing injective triangles squares p)) ↔
      ∃ s, mask s ∧ flip s = some (pathSlot (.inr p)) := by
  have port : ambientDart data (keep data root)
      (.inr (order data root cubic closing injective triangles squares p)) =
        (dart data root (pathSlot (.inr p))).symm :=
    ports_val data root cubic closing injective triangles squares p
  constructor
  · rintro ⟨s,hs,same⟩
    obtain ⟨t,known⟩ := edge s hs
    have actual : dart data root t = dart data root (pathSlot (.inr p)) := by
      have backwards := congrArg SimpleGraph.Dart.symm (port.symm.trans same)
      change dart data root (pathSlot (.inr p)) = (dart data root s).symm at backwards
      rw [dart_flip data root cubic closing s t known] at backwards
      exact backwards.symm
    have equal := (realization data root cubic closing).dart_injective injective actual
    exact ⟨s,hs,equal ▸ known⟩
  · rintro ⟨s,hs,known⟩
    refine ⟨s,hs,port.trans ?_⟩
    exact (congrArg SimpleGraph.Dart.symm (dart_flip data root cubic closing s _ known)).symm

private theorem first_boundary : ∀ p : Fin 6,
    (∃ s, firstMask s ∧ flip s = some (pathSlot (.inr p))) ↔ p = 0 ∨ p = 5 := by decide +kernel
private theorem second_boundary : ∀ p : Fin 6,
    (∃ s, secondMask s ∧ flip s = some (pathSlot (.inr p))) ↔ p = 0 ∨ p = 1 := by decide +kernel

include cubic closing injective triangles squares in
theorem initial_path_witness (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s) :
    FullereneL0ColourContract.OldExtension
      (L0RimCoclosure.orderedWord (order data root cubic closing injective triangles squares)
        (initial data root cubic closing injective triangles squares C)) ![purple,blue,red] := by
  have word : L0RimCoclosure.orderedWord (order data root cubic closing injective triangles squares)
      (initial data root cubic closing injective triangles squares C) = ![blue,purple,purple,blue,red,red] := by
    funext p
    change C (data.toRotationSystem.edgeOf
      (order data root cubic closing injective triangles squares p).val.val) = _
    have value := (congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d))
      (ports_val data root cubic closing injective triangles squares p)).trans
      ((congrArg C (data.toRotationSystem.edge_alpha _)).trans (profile (pathSlot (.inr p))))
    exact value.trans (by fin_cases p <;> rfl)
  rw [word]
  decide +kernel

include cubic closing injective triangles squares in
theorem outside_fixed (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s) (d : ShoreD data (keep data root))
    (outsideFirst : ¬ selected data root cubic closing firstMask d)
    (outsideSecond : ¬ selected data root cubic closing secondMask d) :
    (last data root cubic closing injective triangles squares C profile).color d =
      (initial data root cubic closing injective triangles squares C).color d := by
  simp only [last,first,switchRegion,outsideFirst,outsideSecond,↓reduceIte]

include cubic closing injective triangles squares in
theorem word_last (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = colours s) :
    L0RimCoclosure.orderedWord (order data root cubic closing injective triangles squares)
      (last data root cubic closing injective triangles squares C profile) = finalWord := by
  have x p := (port_selected data root cubic closing injective triangles squares firstMask
    (fun s hs => let ⟨t,h,_⟩ := first_edges s hs; ⟨t,h⟩) p).trans (first_boundary p)
  have y p := (port_selected data root cubic closing injective triangles squares secondMask
    (fun s hs => let ⟨t,h,_⟩ := second_edges s hs; ⟨t,h⟩) p).trans (second_boundary p)
  have source p : (initial data root cubic closing injective triangles squares C).color
      (.inr (order data root cubic closing injective triangles squares p)) = colours (pathSlot (.inr p)) := by
    change C (data.toRotationSystem.edgeOf
      (order data root cubic closing injective triangles squares p).val.val) = _
    exact (congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d))
      (ports_val data root cubic closing injective triangles squares p)).trans
      ((congrArg C (data.toRotationSystem.edge_alpha _)).trans (profile (pathSlot (.inr p))))
  funext p
  change (if selected data root cubic closing secondMask (.inr (order data root cubic closing injective triangles squares p)) then
    Color.swap red purple (if selected data root cubic closing firstMask (.inr (order data root cubic closing injective triangles squares p)) then
      Color.swap red blue ((initial data root cubic closing injective triangles squares C).color (.inr (order data root cubic closing injective triangles squares p)))
      else (initial data root cubic closing injective triangles squares C).color (.inr (order data root cubic closing injective triangles squares p)))
    else (if selected data root cubic closing firstMask (.inr (order data root cubic closing injective triangles squares p)) then
      Color.swap red blue ((initial data root cubic closing injective triangles squares C).color (.inr (order data root cubic closing injective triangles squares p)))
      else (initial data root cubic closing injective triangles squares C).color (.inr (order data root cubic closing injective triangles squares p)))) = finalWord p
  simp only [x p,y p,source p]
  fin_cases p <;> decide +kernel

include cubic closing injective triangles squares in
/-- This actual two-switch history retains the supplied initial field and
reconstructs an explicit larger rim, uniformly in the unobserved exterior. -/
theorem repairs (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (profile : ∀ s, reading data root C s = colours s) :
    History (T data root cubic closing injective triangles squares)
      (initial data root cubic closing injective triangles squares C)
      (last data root cubic closing injective triangles squares C profile) ∧
    IsProper (last data root cubic closing injective triangles squares C profile) ∧
    Nonempty (Col FullereneL0ColourContract.expanded
      (L0RimCoclosure.orderedWord (order data root cubic closing injective triangles squares)
        (last data root cubic closing injective triangles squares C profile))) := by
  have history : History (T data root cubic closing injective triangles squares)
      (initial data root cubic closing injective triangles squares C)
      (last data root cubic closing injective triangles squares C profile) :=
    .step (.step (.nil _) .redBlue _
      (first_region data root cubic closing injective triangles squares C profile)) .redPurple _
      (second_region data root cubic closing injective triangles squares C profile)
  refine ⟨history,History.isProper _ history (sourceView_proper data (keep data root)
    (outsideRoot data root cubic closing injective triangles squares) C tait),?_⟩
  rw [word_last data root cubic closing injective triangles squares C profile]
  exact L0RimCoclosure.literal_rim literal_rim

end
end Mettapedia.GraphTheory.FourColor.L0RedClosingExchange
