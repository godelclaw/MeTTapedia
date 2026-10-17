import Mettapedia.GraphTheory.FourColor.L0BlueClosingBoundary
import Mettapedia.GraphTheory.FourColor.L0RedClosingExchange
import Mettapedia.GraphTheory.FourColor.PortTangleKempeIsomorphism
import Mettapedia.GraphTheory.FourColor.L0CanonicalExchangeLocks

/-! # The two actual native fields at a blue closing

The first phase switches the complete marked component of the original
six-port exterior. The eight-port outside is unchanged on every dart.
All local readings below refer to these complete fields on the same map.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingExchange

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open VertexShoreKempeTransport PortTangleKempeHistory PortTangleKempeRestriction
open L0RedClosingTrace L0RedClosingPath
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev firstMask := L0RedClosingExchange.firstMask
abbrev slotKeep := L0RedClosingExchange.slotKeep
abbrev chain := L0RedClosingExchange.firstChain
def localColour (after : Bool) (s : Slot) : Color :=
  if after ∧ firstMask s then Color.swap red blue (L0BlueClosingGeometry.colours s)
  else L0BlueClosingGeometry.colours s

private theorem mask_active : ∀ s, firstMask s →
    pairActiveColor .redBlue (L0BlueClosingGeometry.colours s) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem mask_edges : ∀ s, firstMask s → ∃ t,
    flip s = some t ∧ (slotKeep t.1 → firstMask t) := by decide +kernel
private theorem mask_stars : ∀ s t, firstMask s →
    pairActiveColor .redBlue (L0BlueClosingGeometry.colours (s.1,t)) → firstMask (s.1,t) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem chain_kept : ∀ i, slotKeep (chain i).1 := by decide +kernel
private theorem chain_covers : ∀ s, firstMask s ↔ ∃ i, chain i = s := by decide +kernel
private theorem chain_steps : ∀ i : Fin 13,
    (chain i.castSucc).1 = (chain i.succ).1 ∨
      flip (chain i.castSucc) = some (chain i.succ) := by decide +kernel

/-- A coordinate change retains complete fields and actual histories. -/
def indexing {W I P Q : Type} (T : PortTangle W I P) (ports : Q ≃ P) :
    PortTangleKempeIsomorphism.Iso T (reindexed T ports) where
  vertex := Equiv.refl _
  interior := Equiv.refl _
  boundary := ports.symm
  alpha _ := rfl
  vert d := by cases d <;> simp [reindexed]

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (triangles : Realization.TriangleFree (G := G))
  (squares : Realization.FourCycleFree (G := G))
local instance blueExchangeEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

abbrev native := L0RedClosingPath.native data root cubic closing injective triangles squares
abbrev order := L0RedClosingPath.ports data root cubic closing injective triangles squares
abbrev firstSelected := L0RedClosingExchange.selected data root cubic closing firstMask
abbrev initial := L0RedClosingExchange.initial data root cubic closing injective triangles squares

theorem initial_read (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
    (d : ShoreD data (L0RedClosingPath.keep data root)) (s : Slot)
    (same : ambientDart data (L0RedClosingPath.keep data root) d = dart data root s) :
    (initial data root cubic closing injective triangles squares C).color d =
      L0BlueClosingGeometry.colours s := by
  change C (data.toRotationSystem.edgeOf (ambientDart data (L0RedClosingPath.keep data root) d)) = _
  rw [same]
  exact profile s

theorem first_region (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) :
    KempeRegion (native data root cubic closing injective triangles squares)
      (initial data root cubic closing injective triangles squares C) .redBlue
      (firstSelected data root cubic closing) := by
  apply PartialCubicShoreRegion.region data (L0RedClosingPath.keep data root)
    (outer data root cubic closing injective triangles squares)
    (realization data root cubic closing) _ .redBlue firstMask L0BlueClosingGeometry.colours
    (initial_read data root cubic closing injective triangles squares C profile) mask_active
  · intro s hs
    obtain ⟨t,known,closed⟩ := mask_edges s hs
    exact ⟨t,known,fun h => closed ((L0RedClosingExchange.kept data root injective t.1).mp h)⟩
  · exact mask_stars

def current (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
    (after : Bool) : Coloring (native data root cubic closing injective triangles squares) :=
  if after then switchRegion _ (initial data root cubic closing injective triangles squares C)
    .redBlue (firstSelected data root cubic closing)
    (first_region data root cubic closing injective triangles squares C profile)
  else initial data root cubic closing injective triangles squares C

abbrev six := reindexed (native data root cubic closing injective triangles squares)
  (order data root cubic closing injective triangles squares)
def indexed (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool) :
    Coloring (six data root cubic closing injective triangles squares) :=
  (indexing (native data root cubic closing injective triangles squares)
    (order data root cubic closing injective triangles squares)).map
      (current data root cubic closing injective triangles squares C profile after)

theorem indexed_unindex (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool) :
    unindex (native data root cubic closing injective triangles squares)
      (order data root cubic closing injective triangles squares)
      (indexed data root cubic closing injective triangles squares C profile after) =
        current data root cubic closing injective triangles squares C profile after := by
  apply Coloring.ext'
  funext d
  cases d <;> simp [indexed,indexing,PortTangleKempeIsomorphism.Iso.map,
    PortTangleKempeIsomorphism.Iso.darts,unindex]

theorem current_history (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool) :
    History (native data root cubic closing injective triangles squares)
      (initial data root cubic closing injective triangles squares C)
      (current data root cubic closing injective triangles squares C profile after) := by
  cases after
  · exact .nil _
  · exact .step (.nil _) .redBlue _ (first_region data root cubic closing injective triangles squares C profile)

theorem indexed_history (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool) :
    History (six data root cubic closing injective triangles squares)
      (indexed data root cubic closing injective triangles squares C profile false)
      (indexed data root cubic closing injective triangles squares C profile after) :=
  (indexing (native data root cubic closing injective triangles squares)
    (order data root cubic closing injective triangles squares)).history
      (current_history data root cubic closing injective triangles squares C profile after)

theorem indexed_proper (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool) :
    IsProper (indexed data root cubic closing injective triangles squares C profile after) :=
  (indexing (native data root cubic closing injective triangles squares)
    (order data root cubic closing injective triangles squares)).proper _
      (History.isProper _ (current_history data root cubic closing injective triangles squares C profile after)
        (sourceView_proper data (L0RedClosingPath.keep data root)
          (outer data root cubic closing injective triangles squares) C tait))

theorem current_read (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool)
    (d : ShoreD data (L0RedClosingPath.keep data root)) (s : Slot)
    (same : ambientDart data (L0RedClosingPath.keep data root) d = dart data root s) :
    (current data root cubic closing injective triangles squares C profile after).color d = localColour after s := by
  have chosen := PartialCubicShoreRegion.selected_slot data (L0RedClosingPath.keep data root)
    (realization data root cubic closing) injective firstMask d s same
  cases after
  · exact initial_read data root cubic closing injective triangles squares C profile d s same
  · change (if firstSelected data root cubic closing d then
      Color.swap red blue ((initial data root cubic closing injective triangles squares C).color d)
      else (initial data root cubic closing injective triangles squares C).color d) = _
    simp only [chosen,initial_read data root cubic closing injective triangles squares C profile d s same,
      localColour,true_and]

theorem first_component (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
    (d : ShoreD data (L0RedClosingPath.keep data root)) :
    firstSelected data root cubic closing d ↔
      KempeConnected (native data root cubic closing injective triangles squares)
        (initial data root cubic closing injective triangles squares C) .redBlue
        (.inr (order data root cubic closing injective triangles squares 0)) d := by
  apply PartialCubicShoreRegion.chain_component data (L0RedClosingPath.keep data root)
    (outer data root cubic closing injective triangles squares) (realization data root cubic closing)
    _ .redBlue firstMask (first_region data root cubic closing injective triangles squares C profile)
    chain (fun i => (L0RedClosingExchange.kept data root injective _).mpr (chain_kept i))
    chain_covers chain_steps
  exact (ports_val data root cubic closing injective triangles squares 0).trans
    (dart_flip data root cubic closing (1,1) (2,0) (by decide))

theorem current_outside_fixed (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool)
    (d : ShoreD data (L0RedClosingPath.keep data root))
    (outside : L0BlueClosingBoundary.outsideKeep data root
      (ambientDart data (L0RedClosingPath.keep data root) d).fst) :
    (current data root cubic closing injective triangles squares C profile after).color d =
      C (data.toRotationSystem.edgeOf (ambientDart data (L0RedClosingPath.keep data root) d)) := by
  have absent : ¬ firstSelected data root cubic closing d := by
    rintro ⟨s,hs,same⟩
    have bound : s.1.val < 8 := hs.1
    let v : L0BlueClosingCore.CoreVertex := ⟨s.1.val,by omega⟩
    have sv : L0BlueClosingCore.coreVertex v = s.1 := by
      have finite : ∀ i : Fin 8, L0BlueClosingCore.coreVertex (i.castLE (by decide)) = i.castLE (by decide) := by
        decide +kernel
      exact finite ⟨s.1.val,bound⟩
    apply outside
    apply Classical.not_not.mp
    change L0BlueClosingPatch.keep data root
      (ambientDart data (L0RedClosingPath.keep data root) d).fst
    change ambientDart data (L0RedClosingPath.keep data root) d = dart data root s at same
    rw [same,dart_fst,← sv]
    exact L0BlueClosingPatch.vertex_kept data root v
  cases after
  · rfl
  · change (if firstSelected data root cubic closing d then _ else _) = _
    rw [ite_eq_right absent]
    rfl

theorem indexed_word (C : data.toRotationSystem.EdgeColoring Color)
    (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s) (after : Bool) :
    word (indexed data root cubic closing injective triangles squares C profile after) =
      if after then L0CanonicalExchangeLocks.exchangeWord false else L0CanonicalObstruction.exteriorWord false := by
  have boundary : ∀ p : Fin 6,
      (∃ s, firstMask s ∧ flip s = some (pathSlot (.inr p))) ↔ p = 0 ∨ p = 5 := by decide +kernel
  have selected (p : Fin 6) :=
    (L0RedClosingExchange.port_selected data root cubic closing injective triangles squares firstMask
      (fun s hs => let ⟨t,h,_⟩ := mask_edges s hs; ⟨t,h⟩) p).trans (boundary p)
  have start (p : Fin 6) :
      (initial data root cubic closing injective triangles squares C).color
        (.inr (order data root cubic closing injective triangles squares p)) =
          L0BlueClosingGeometry.colours (pathSlot (.inr p)) := by
    change C (data.toRotationSystem.edgeOf (order data root cubic closing injective triangles squares p).val.val) = _
    rw [ports_val]
    exact (congrArg C (data.toRotationSystem.edge_alpha _)).trans (profile _)
  funext p
  change (current data root cubic closing injective triangles squares C profile after).color
    (.inr (order data root cubic closing injective triangles squares p)) = _
  cases after
  · rw [show current data root cubic closing injective triangles squares C profile false =
        initial data root cubic closing injective triangles squares C from rfl,start]
    fin_cases p <;> rfl
  · change (if firstSelected data root cubic closing (.inr (order data root cubic closing injective triangles squares p)) then
      Color.swap red blue ((initial data root cubic closing injective triangles squares C).color
        (.inr (order data root cubic closing injective triangles squares p)))
      else (initial data root cubic closing injective triangles squares C).color
        (.inr (order data root cubic closing injective triangles squares p))) = _
    simp only [selected,start]
    fin_cases p <;> decide +kernel

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingExchange
