import Mettapedia.GraphTheory.FourColor.L0BlueSourceGrowth
import Mettapedia.GraphTheory.FourColor.L0RedClosingExchange

/-! # A closing-cycle exchange transports the blue profile to the red repair

The closing red/blue component is determined by the current source field.
If it misses the middle edge of the old path, its native component has no
ports. Its whole switch fixes the old cap and path and gives exactly the
red closing profile, consumed by the existing reconstruction theorem.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueClosingPreparation

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeHistory VertexShoreKempeTransport
open L0RedClosingTrace L0BlueSourceComponents
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem marked_misses_closing : ∀ s, markedMask s →
    (∃ t, flip s = some t) ∧ s ≠ (11,2) ∧ flip s ≠ some (11,2) := by decide +kernel
private theorem blue_star_injective : ∀ v, Function.Injective (fun s => L0BlueClosingGeometry.colours (v,s)) := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (C : data.toRotationSystem.EdgeColoring Color)
  (profile : ∀ s, reading data root C s = L0BlueClosingGeometry.colours s)
  (injective : Function.Injective (vertex data root))
local instance preparationEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq
include profile

def K : (C.bicoloredSubgraph red blue).ConnectedComponent :=
  (C.bicoloredSubgraph red blue).connectedComponentMk ⟨edge data root (11,2),Or.inr (profile (11,2))⟩
abbrev chosen := C.kempeComponentSet red blue (K data root C profile)
def prepared := C.swapOnKempeComponent red blue (K data root C profile)

theorem closing_member : edge data root (11,2) ∈ chosen data root C profile :=
  C.mem_kempeComponentSet_self (Or.inr (profile (11,2)))

include cubic closing injective in
theorem cap_not_chosen (s : Slot) (cap : s.1.val < 8) : edge data root s ∉ chosen data root C profile := by
  intro selected
  have active := C.mem_bicoloredSet_of_mem_kempeComponentSet selected
  change reading data root C s = red ∨ reading data root C s = blue at active
  rw [profile s] at active
  have marked : markedMask s := ⟨cap,active⟩
  have old := (marked_component data root cubic closing C profile _).mpr ⟨s,marked,rfl⟩
  have same : K data root C profile = X data root C profile := selected.choose_spec.symm.trans old.choose_spec
  have closingOld : edge data root (11,2) ∈ C.kempeComponentSet red blue (X data root C profile) := by
    rw [← same]
    exact closing_member data root C profile
  obtain ⟨t,ht,equal⟩ := (marked_component data root cubic closing C profile _).mp closingOld
  have info := marked_misses_closing t ht
  rcases (edge_eq_iff data root cubic closing injective t (11,2) info.1).mp equal with equal | equal
  · exact info.2.1 equal
  · exact info.2.2 equal

theorem chosen_star {v : Vertex} {s t : Fin 3}
    (selected : edge data root (v,s) ∈ chosen data root C profile)
    (active : C (edge data root (v,t)) = red ∨ C (edge data root (v,t)) = blue) :
    edge data root (v,t) ∈ chosen data root C profile := by
  by_cases same : s = t
  · exact same ▸ selected
  have colours : L0BlueClosingGeometry.colours (v,s) ≠ L0BlueClosingGeometry.colours (v,t) :=
    fun h => same (blue_star_injective v h)
  exact C.mem_kempeComponentSet_of_adj selected
    (L0BlueSourceGrowth.adjacent_slots data root C profile (v,s) (v,t) rfl colours) active

variable (triangles : Realization.TriangleFree (G := G))
  (squares : Realization.FourCycleFree (G := G))

abbrev T := L0BlueClosingExchange.native data root cubic closing injective triangles squares
abbrev order := L0BlueClosingExchange.order data root cubic closing injective triangles squares
abbrev original := L0BlueClosingExchange.initial data root cubic closing injective triangles squares C

def nativeRoot : ShoreD data (L0RedClosingPath.keep data root) :=
  PartialCubicShoreRegion.slot data (L0RedClosingPath.keep data root)
    (realization data root cubic closing) (11,2)
    ((L0RedClosingExchange.kept data root injective 11).mpr (by decide))

omit profile in
theorem native_root_edge : originalEdge data (L0RedClosingPath.keep data root)
    (nativeRoot data root cubic closing injective) = edge data root (11,2) :=
  congrArg data.toRotationSystem.edgeOf (PartialCubicShoreRegion.ambient_slot data (L0RedClosingPath.keep data root) _ _ _)

theorem root_active : pairActiveDart (original data root cubic closing C injective triangles squares)
    .redBlue (nativeRoot data root cubic closing injective) := by
  change C (originalEdge data (L0RedClosingPath.keep data root) _) = red ∨ C (originalEdge data (L0RedClosingPath.keep data root) _) = blue
  rw [native_root_edge]
  exact Or.inr (profile (11,2))

abbrev nativeChosen := fun d => KempeConnected (T data root cubic closing injective triangles squares)
  (original data root cubic closing C injective triangles squares) .redBlue
  (nativeRoot data root cubic closing injective) d

/-- Native connectedness is read in exactly the same whole source component. -/
theorem native_to_source (d : ShoreD data (L0RedClosingPath.keep data root))
    (selected : nativeChosen data root cubic closing C injective triangles squares d) :
    originalEdge data (L0RedClosingPath.keep data root) d ∈ chosen data root C profile := by
  have source := RotationShoreKempeLift.connected_maps_to_source data.toRotationSystem
    (L0RedClosingPath.keep data root) (L0RedClosingPath.outer data root cubic closing injective triangles squares)
    C .redBlue (nativeRoot data root cubic closing injective)
    (root_active data root cubic closing C profile injective triangles squares) d selected
  have sameK : (C.bicoloredSubgraph red blue).connectedComponentMk
      ⟨RotationShoreKempeLift.edge data.toRotationSystem (L0RedClosingPath.keep data root) (nativeRoot data root cubic closing injective),
        root_active data root cubic closing C profile injective triangles squares⟩ = K data root C profile :=
    congrArg _ (Subtype.ext (native_root_edge data root cubic closing injective))
  simp only [TaitColorPair.colors] at source
  rw [sameK] at source
  exact source

/-- Avoiding the middle source edge excludes every original native port. -/
theorem no_port (separate : edge data root (8,2) ∉ chosen data root C profile)
    (p : Fin 6) : ¬ nativeChosen data root cubic closing C injective triangles squares
      (.inr (order data root cubic closing injective triangles squares p)) := by
  intro selected
  have source := native_to_source data root cubic closing C profile injective triangles squares _ selected
  have same : originalEdge data (L0RedClosingPath.keep data root)
      (.inr (order data root cubic closing injective triangles squares p)) =
        edge data root (L0RedClosingPath.pathSlot (.inr p)) :=
    (congrArg data.toRotationSystem.edgeOf (L0RedClosingPath.ports_val data root cubic closing injective triangles squares p)).trans
      (data.toRotationSystem.edge_alpha _)
  rw [same] at source
  fin_cases p
  · exact cap_not_chosen data root cubic closing C profile injective (1,1) (by decide) source
  · have active := C.mem_bicoloredSet_of_mem_kempeComponentSet source
    change reading data root C (9,1) = red ∨ reading data root C (9,1) = blue at active
    rw [profile (9,1)] at active
    exact (by decide : ¬ (purple = red ∨ purple = blue)) active
  · have active := C.mem_bicoloredSet_of_mem_kempeComponentSet source
    change reading data root C (10,1) = red ∨ reading data root C (10,1) = blue at active
    rw [profile (10,1)] at active
    exact (by decide : ¬ (purple = red ∨ purple = blue)) active
  · have h10 := chosen_star data root C profile source (Or.inl (profile (10,0)))
    rw [(edge_flip data root cubic closing (9,2) (10,0) (by decide)).symm] at h10
    have h9 := chosen_star data root C profile h10 (Or.inr (profile (9,0)))
    exact separate ((edge_flip data root cubic closing (8,2) (9,0) (by decide)).symm ▸ h9)
  · exact separate (chosen_star data root C profile source (Or.inr (profile (8,2))))
  · exact cap_not_chosen data root cubic closing C profile injective (1,0) (by decide) source

/-- The preparatory source switch is exactly one boundary-free native
component switch and fixes every source edge touching the deleted path. -/
theorem transport (separate : edge data root (8,2) ∉ chosen data root C profile) :
    History (T data root cubic closing injective triangles squares)
      (original data root cubic closing C injective triangles squares)
      (sourceView data (L0RedClosingPath.keep data root)
        (L0RedClosingPath.outer data root cubic closing injective triangles squares) (prepared data root C profile)) ∧
    (∀ e v, v ∈ data.toRotationSystem.endpoints e → ¬ L0RedClosingPath.keep data root v →
      prepared data root C profile e = C e) := by
  classical
  have noPorts (p : BoundaryDart data.toRotationSystem (L0RedClosingPath.keep data root)) :
      ¬ nativeChosen data root cubic closing C injective triangles squares (.inr p) := by
    obtain ⟨q,rfl⟩ := (order data root cubic closing injective triangles squares).surjective p
    exact no_port data root cubic closing C profile injective triangles squares separate q
  have changed := RotationShoreKempeLift.switch_commutes data.toRotationSystem (L0RedClosingPath.keep data root)
    (L0RedClosingPath.outer data root cubic closing injective triangles squares) C .redBlue
    (nativeRoot data root cubic closing injective) (root_active data root cubic closing C profile injective triangles squares) noPorts
  have sameK : (C.bicoloredSubgraph red blue).connectedComponentMk
      ⟨RotationShoreKempeLift.edge data.toRotationSystem (L0RedClosingPath.keep data root) (nativeRoot data root cubic closing injective),
        root_active data root cubic closing C profile injective triangles squares⟩ = K data root C profile :=
    congrArg _ (Subtype.ext (native_root_edge data root cubic closing injective))
  simp only [TaitColorPair.colors] at changed
  rw [sameK] at changed
  refine ⟨?_,changed.2⟩
  change History (T data root cubic closing injective triangles squares)
    (original data root cubic closing C injective triangles squares)
    (RotationShoreKempeLift.view data.toRotationSystem (L0RedClosingPath.keep data root)
      (L0RedClosingPath.outer data root cubic closing injective triangles squares)
      (C.swapOnKempeComponent red blue (K data root C profile)))
  rw [changed.1]
  exact .step (.nil _) .redBlue _ (component_kempeRegion _ _ .redBlue _
    (root_active data root cubic closing C profile injective triangles squares))


theorem prepared_tait (tait : data.toRotationSystem.IsTaitEdgeColoring C) :
    data.toRotationSystem.IsTaitEdgeColoring (prepared data root C profile) := by
  intro e
  by_cases member : e ∈ chosen data root C profile
  · rw [prepared,C.swapOnKempeComponent_apply_of_mem member]
    rcases C.mem_bicoloredSet_of_mem_kempeComponentSet member with col | col
    · rw [col,Equiv.swap_apply_left];decide
    · rw [col,Equiv.swap_apply_right];decide
  · rw [prepared,C.swapOnKempeComponent_apply_of_not_mem member]
    exact tait e

theorem selected_read (s : Slot) (h : edge data root s ∈ chosen data root C profile) :
    reading data root (prepared data root C profile) s =
      Equiv.swap red blue (L0BlueClosingGeometry.colours s) := by
  change (C.swapOnKempeComponent red blue (K data root C profile)) (edge data root s) = _
  rw [C.swapOnKempeComponent_apply_of_mem h]
  exact congrArg _ (profile s)

theorem unselected_read (s : Slot) (h : edge data root s ∉ chosen data root C profile) :
    reading data root (prepared data root C profile) s = L0BlueClosingGeometry.colours s := by
  change (C.swapOnKempeComponent red blue (K data root C profile)) (edge data root s) = _
  rw [C.swapOnKempeComponent_apply_of_not_mem h]
  exact profile s

theorem purple_not_chosen (s : Slot) (colour : L0BlueClosingGeometry.colours s = purple) :
    edge data root s ∉ chosen data root C profile := by
  intro member
  have active := C.mem_bicoloredSet_of_mem_kempeComponentSet member
  change reading data root C s = red ∨ reading data root C s = blue at active
  rw [profile s,colour] at active
  exact (by decide : ¬ (purple = red ∨ purple = blue)) active

include cubic closing injective triangles squares in
/-- The same complete source switch supplies every red-profile reading.
Neither a later colouring nor an independent marginal witness is chosen. -/
theorem prepared_profile (separate : edge data root (8,2) ∉ chosen data root C profile) :
    ∀ s, reading data root (prepared data root C profile) s = L0RedClosingTrace.colours s := by
  have capRead (s : Slot) (cap : s.1.val < 8) :=
    unselected_read data root C profile s (cap_not_chosen data root cubic closing C profile injective s cap)
  have fixed := (transport data root cubic closing C profile injective triangles squares separate).2
  have pathRead (v : Vertex) (hv : v = 8 ∨ v = 9 ∨ v = 10) (s : Fin 3) :
      reading data root (prepared data root C profile) (v,s) = L0BlueClosingGeometry.colours (v,s) := by
    have endpoint : vertex data root v ∈ data.toRotationSystem.endpoints (edge data root (v,s)) :=
      data.toRotationSystem.mem_endpoints_iff.mpr
        ⟨dart data root (v,s),data.toRotationSystem.mem_dartsOn.mpr rfl,dart_fst data root (v,s)⟩
    have outside : ¬ L0RedClosingPath.keep data root (vertex data root v) := by
      rw [L0RedClosingExchange.kept data root injective v]
      rcases hv with rfl | rfl | rfl <;> decide
    exact (fixed _ _ endpoint outside).trans (profile (v,s))
  have closingHit := closing_member data root C profile
  have at11 := chosen_star data root C profile closingHit (Or.inl (profile (11,1)))
  have at12 : edge data root (12,1) ∈ chosen data root C profile :=
    (edge_flip data root cubic closing (11,2) (12,1) (by decide)) ▸ closingHit
  have at12red := chosen_star data root C profile at12 (Or.inl (profile (12,2)))
  rintro ⟨v,s⟩
  fin_cases v
  · exact capRead (0,s) (by change (0 : Nat) < 8; decide)
  · exact capRead (1,s) (by change (1 : Nat) < 8; decide)
  · exact capRead (2,s) (by change (2 : Nat) < 8; decide)
  · exact capRead (3,s) (by change (3 : Nat) < 8; decide)
  · exact capRead (4,s) (by change (4 : Nat) < 8; decide)
  · exact capRead (5,s) (by change (5 : Nat) < 8; decide)
  · exact capRead (6,s) (by change (6 : Nat) < 8; decide)
  · exact capRead (7,s) (by change (7 : Nat) < 8; decide)
  · exact pathRead 8 (Or.inl rfl) s
  · exact pathRead 9 (Or.inr (Or.inl rfl)) s
  · exact pathRead 10 (Or.inr (Or.inr rfl)) s
  · fin_cases s
    · exact unselected_read data root C profile (11,0) (purple_not_chosen data root C profile _ rfl)
    · simpa [L0BlueClosingGeometry.colours,L0RedClosingTrace.colours] using selected_read data root C profile (11,1) at11
    · simpa [L0BlueClosingGeometry.colours,L0RedClosingTrace.colours] using selected_read data root C profile (11,2) closingHit
  · fin_cases s
    · exact unselected_read data root C profile (12,0) (purple_not_chosen data root C profile _ rfl)
    · simpa [L0BlueClosingGeometry.colours,L0RedClosingTrace.colours] using selected_read data root C profile (12,1) at12
    · simpa [L0BlueClosingGeometry.colours,L0RedClosingTrace.colours] using selected_read data root C profile (12,2) at12red


/-- The closed closing-cycle branch has a concrete preparation followed
by the already proved red repair, through the identical full native field. -/
theorem repairs_of_separate (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (separate : edge data root (8,2) ∉ chosen data root C profile) :
    ∃ last : Coloring (T data root cubic closing injective triangles squares),
      History (T data root cubic closing injective triangles squares)
        (original data root cubic closing C injective triangles squares) last ∧
      IsProper last ∧ Nonempty (Col FullereneL0ColourContract.expanded
        (L0RimCoclosure.orderedWord (order data root cubic closing injective triangles squares) last)) := by
  have preparation := (transport data root cubic closing C profile injective triangles squares separate).1
  have redProfile := prepared_profile data root cubic closing C profile injective triangles squares separate
  obtain ⟨history,proper,rim⟩ := L0RedClosingExchange.repairs data root cubic closing injective triangles squares
    (prepared data root C profile) (prepared_tait data root C profile tait) redProfile
  exact ⟨_,History.trans _ preparation history,proper,rim⟩

/-- Every current blue reading either repairs or exhibits the specified
joint source connection. No component or successful future field is input. -/
theorem repairs_or_middle (tait : data.toRotationSystem.IsTaitEdgeColoring C) :
    edge data root (8,2) ∈ chosen data root C profile ∨
    ∃ last : Coloring (T data root cubic closing injective triangles squares),
      History (T data root cubic closing injective triangles squares)
        (original data root cubic closing C injective triangles squares) last ∧
      IsProper last ∧ Nonempty (Col FullereneL0ColourContract.expanded
        (L0RimCoclosure.orderedWord (order data root cubic closing injective triangles squares) last)) := by
  classical
  by_cases same : edge data root (8,2) ∈ chosen data root C profile
  · exact Or.inl same
  · exact Or.inr (repairs_of_separate data root cubic closing C profile injective triangles squares tait same)

/-- Permanent blocking forces the closing hexagon edge and the old
path's middle edge into the same actual red/blue source component. -/
theorem trapped_forces_middle (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (trapped : ∀ last, History (T data root cubic closing injective triangles squares)
      (original data root cubic closing C injective triangles squares) last →
        ¬ L0RimCoclosure.Ready (L0RimCoclosure.orderedWord
          (order data root cubic closing injective triangles squares) last)) :
    edge data root (8,2) ∈ chosen data root C profile := by
  classical
  by_contra separate
  obtain ⟨last,history,_,⟨rim⟩⟩ := repairs_of_separate data root cubic closing C profile injective triangles squares tait separate
  exact trapped last history (Or.inl ⟨_,FullereneL0ColourContract.extension_of_new_col rim⟩)


/-- The same necessary source connection, with the original ordered
six-port class contract used by the native joint-exchange consumer. -/
theorem indexed_trapped_forces_middle (tait : data.toRotationSystem.IsTaitEdgeColoring C)
    (trapped : ∀ last, History (L0BlueClosingExchange.six data root cubic closing injective triangles squares)
      (L0BlueClosingExchange.indexed data root cubic closing injective triangles squares C profile false) last →
        ¬ L0RimCoclosure.Ready (word last)) :
    edge data root (8,2) ∈ chosen data root C profile := by
  apply trapped_forces_middle data root cubic closing C profile injective triangles squares tait
  intro last history ready
  let coordinate := L0BlueClosingExchange.indexing (T data root cubic closing injective triangles squares)
    (order data root cubic closing injective triangles squares)
  have mapped := coordinate.history history
  have blocked := trapped (coordinate.map last) mapped
  apply blocked
  have sameWord : word (coordinate.map last) = L0RimCoclosure.orderedWord
      (order data root cubic closing injective triangles squares) last := by
    funext p
    simp [coordinate,L0BlueClosingExchange.indexing,PortTangleKempeIsomorphism.Iso.map,
      PortTangleKempeIsomorphism.Iso.darts,word,L0RimCoclosure.orderedWord]
  exact sameWord.symm ▸ ready

end
end Mettapedia.GraphTheory.FourColor.L0BlueClosingPreparation
