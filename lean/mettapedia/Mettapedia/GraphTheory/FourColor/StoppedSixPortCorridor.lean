import Mettapedia.GraphTheory.FourColor.StoppedRowC32Geometry
import Mettapedia.GraphTheory.FourColor.OpenTangleLeftReindexGeometry
import Mettapedia.GraphTheory.FourColor.SerialTwoRowDeletion

/-!
# Six-port corridors between the literal stopping caps

The caps are the actual retained complement of the certified stopping ring.
Their geometry supplies the spherical cubic class at every height and
attachment phase. The last two original rows have a literal deletion,
strict vertex loss and universal reconstruction, with one shared middle
colouring over successive operations. The phase-zero terminal repair is
available; repair at the other terminal phases remains a separate task.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedSixPortCorridor

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer ZigzagRing
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OpenTangleBoundaryReindexColor
open GoertzelV24DeletedRegionRotationSplice GoertzelV24RotationCutDartDecomposition
open SerialTwoRowDeletion TwoSidedBoundaryReindex
open CubicRotationByteCertificate StoppedRowCommandCheck
open StoppedRowCommandConsumers.ChordedC32

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype appendRingVertexFintype appendRingInteriorFintype
set_option backward.isDefEq.respectTransparency false

abbrev CapVertex := {v : Fin 32 // deletedRegionKeep StoppedRowC32RingOccurrence.deleted v}
abbrev CapInterior := InternalDart RS (deletedRegionKeep StoppedRowC32RingOccurrence.deleted)

/-- Reindex only the twelve original exposed cap darts. -/
def caps : OpenTangleData CapVertex CapInterior (Fin 6 ⊕ Fin 6) :=
  StoppedRowC32RingOccurrence.outside.reindexBoundary StoppedRowC32RingOccurrence.matching

abbrev map (phase : Fin 6) (n : Nat) := phaseClosed 6 caps (Equiv.refl _) phase n

theorem cap_vertex_count : Fintype.card CapVertex = 20 := by
  have h := OpenTangleVertexOccurrence.vertex_count RS StoppedRowC32RingOccurrence.deleted
    StoppedRowC32RingOccurrence.root StoppedRowC32RingOccurrence.piece
    StoppedRowC32RingOccurrence.occurrence
  change Fintype.card CapVertex + Fintype.card (Vtx 6) = Fintype.card (Fin 32) at h
  simp only [Vtx, Fintype.card_sum, Fintype.card_fin] at h
  omega

private theorem matching_undo :
    StoppedRowC32RingOccurrence.matching.trans StoppedRowC32RingOccurrence.matching.symm =
      Equiv.refl _ := by
  ext b
  simp

theorem base_piece : asOpen (phasedTube 6 0 0) = StoppedRowC32RingOccurrence.piece := by
  rw [phasedTube_zero]
  rfl

/-- The actual source supplies the family base geometry through exact coordinates. -/
theorem base_class : BridgelessSphericalCubicMapData (map 0 0) := by
  have h := reindexedLeftComposite_class StoppedRowC32RingOccurrence.outside
    StoppedRowC32RingOccurrence.piece StoppedRowC32RingOccurrence.matching.symm
    StoppedRowC32RingOccurrence.matching.symm StoppedRowC32Geometry.assembled_class
  change BridgelessSphericalCubicMapData (caps.composeRotationSystem
    StoppedRowC32RingOccurrence.piece
    (StoppedRowC32RingOccurrence.matching.trans StoppedRowC32RingOccurrence.matching.symm)) at h
  rw [matching_undo] at h
  change BridgelessSphericalCubicMapData
    (caps.composeRotationSystem (asOpen (phasedTube 6 0 0)) (Equiv.refl _))
  rw [base_piece]
  convert h using 1 <;> congr!

/-- Unbounded geometric class preservation requires no supplied family geometry. -/
theorem map_class (phase : Fin 6) (n : Nat) : BridgelessSphericalCubicMapData (map phase n) :=
  phaseClosed_class 6 caps (Equiv.refl _) (by decide) 0 phase 0 n base_class

theorem vertex_count (_phase : Fin 6) (n : Nat) :
    Fintype.card (CapVertex ⊕ (tube 6 n).V) = 32 + 12 * n := by
  rw [Fintype.card_sum, cap_vertex_count, ← Nat.card_eq_fintype_card, tube_vertex_card]
  ring

theorem strict_decrease (n : Nat) :
    Fintype.card (CapVertex ⊕ (tube 6 n).V) <
      Fintype.card (CapVertex ⊕ (tube 6 (n + 2)).V) := by
  rw [vertex_count 0, vertex_count 0]
  omega

theorem literal_append_two (n : Nat) :
    tube 6 (n + 2) = HiddenTangle.appendRing 6 (HiddenTangle.appendRing 6 (tube 6 n)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, tube_succ, tube_succ]

private theorem hidden_stars_congr (T U : HiddenTangle (Fin 6) (Fin 6))
    [Fintype T.V] [DecidableEq T.V] [Fintype T.I] [DecidableEq T.I]
    [Fintype U.V] [DecidableEq U.V] [Fintype U.I] [DecidableEq U.I]
    (h : T = U) (phase : Fin 6)
    {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (next : RotationSystem W E) :
    Nonempty (RetainedStars (caps.composeRotationSystem
      (asOpen (reindex T.data (phasePorts 6 phase))) (Equiv.refl _)) next) ↔
    Nonempty (RetainedStars (caps.composeRotationSystem
      (asOpen (reindex U.data (phasePorts 6 phase))) (Equiv.refl _)) next) := by
  subst U
  congr!

/-- The two deleted rows are literal original vertices, with every surviving star intact. -/
theorem local_deletion (phase : Fin 6) (n : Nat) :
    Nonempty (RetainedStars (map phase (n + 2)) (map (phase + 1) n)) := by
  apply (hidden_stars_congr (tube 6 (n + 2))
    (HiddenTangle.appendRing 6 (HiddenTangle.appendRing 6 (tube 6 n)))
    (literal_append_two n) phase (map (phase + 1) n)).mpr
  convert (show Nonempty (RetainedStars
    (larger 6 caps (tube 6 n).data phase) (smaller 6 caps (tube 6 n).data phase)) from
    ⟨retainedStars 6 caps (tube 6 n).data phase⟩) using 1
  congr!

/-- Strict local surgery, class preservation and universal compatible lift use the same maps. -/
theorem local_reduction (phase : Fin 6) (n : Nat) :
    Nonempty (RetainedStars (map phase (n + 2)) (map (phase + 1) n)) ∧
    BridgelessSphericalCubicMapData (map (phase + 1) n) ∧
    Fintype.card (CapVertex ⊕ (tube 6 n).V) <
      Fintype.card (CapVertex ⊕ (tube 6 (n + 2)).V) ∧
    (∀ c : (map (phase + 1) n).EdgeColoring Color,
      (map (phase + 1) n).IsTaitEdgeColoring c →
      ∃ old : (map phase (n + 2)).EdgeColoring Color,
        (map phase (n + 2)).IsTaitEdgeColoring old ∧
        ∀ d, old ((map phase (n + 2)).edgeOf (composeDartEquiv (.inl d))) =
          c ((map (phase + 1) n).edgeOf (composeDartEquiv (.inl d)))) :=
  ⟨local_deletion phase n, map_class (phase + 1) n, strict_decrease n,
    phaseClosed_reconstruct 6 caps (Equiv.refl _) phase n⟩

theorem two_deletions (phase : Fin 6) (n : Nat) :
    Nonempty (RetainedStars (map phase ((n + 2) + 2)) (map ((phase + 1) + 1) n)) := by
  obtain ⟨first⟩ := local_deletion phase (n + 2)
  obtain ⟨second⟩ := local_deletion (phase + 1) n
  exact ⟨first.comp second⟩

/-- Both reconstructions share their literal intermediate map and colouring. -/
theorem two_reconstructions (phase : Fin 6) (n : Nat)
    (c : (map ((phase + 1) + 1) n).EdgeColoring Color)
    (hc : (map ((phase + 1) + 1) n).IsTaitEdgeColoring c) :
    ∃ middle : (map (phase + 1) (n + 2)).EdgeColoring Color,
    ∃ old : (map phase ((n + 2) + 2)).EdgeColoring Color,
      (map (phase + 1) (n + 2)).IsTaitEdgeColoring middle ∧
      (map phase ((n + 2) + 2)).IsTaitEdgeColoring old ∧
      (∀ d, middle ((map (phase + 1) (n + 2)).edgeOf (composeDartEquiv (.inl d))) =
        c ((map ((phase + 1) + 1) n).edgeOf (composeDartEquiv (.inl d)))) ∧
      (∀ d, old ((map phase ((n + 2) + 2)).edgeOf (composeDartEquiv (.inl d))) =
        middle ((map (phase + 1) (n + 2)).edgeOf (composeDartEquiv (.inl d)))) :=
  phaseClosed_reconstruct_twice 6 caps (Equiv.refl _) phase n c hc

/-- The first terminal phase consumes the universal actual stopping-map theorem. -/
theorem terminal_from_smaller
    (f : (small.rotation small_valid).EdgeColoring Color)
    (hf : (small.rotation small_valid).IsTaitEdgeColoring f) :
    RotationSystemTaitColorable (map 0 0) := by
  have h := (rotationSystemTaitColorable_reindexedLeftComposite_iff
    StoppedRowC32RingOccurrence.outside StoppedRowC32RingOccurrence.piece
    StoppedRowC32RingOccurrence.matching.symm StoppedRowC32RingOccurrence.matching.symm).mpr
    (StoppedRowC32RingOccurrence.terminal_from_smaller f hf)
  change RotationSystemTaitColorable (caps.composeRotationSystem
    StoppedRowC32RingOccurrence.piece
    (StoppedRowC32RingOccurrence.matching.trans StoppedRowC32RingOccurrence.matching.symm)) at h
  rw [matching_undo] at h
  change RotationSystemTaitColorable
    (caps.composeRotationSystem (asOpen (phasedTube 6 0 0)) (Equiv.refl _))
  rw [base_piece]
  convert h using 1 <;> congr!

end
end Mettapedia.GraphTheory.FourColor.StoppedSixPortCorridor
