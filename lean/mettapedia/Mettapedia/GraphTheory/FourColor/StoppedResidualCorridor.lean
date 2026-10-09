import Mettapedia.GraphTheory.FourColor.StoppedResidualRingOccurrence
import Mettapedia.GraphTheory.FourColor.OpenTangleLeftReindexGeometry
import Mettapedia.GraphTheory.FourColor.LiteralCapSlab
import Mettapedia.GraphTheory.FourColor.ZigzagTubeLiteralReduction

/-! # Whole-ring induction between the actual residual caps

The literal residual source supplies the two cap interiors and all ordered
attachments. The corridor may contain arbitrarily many original rings.
Two-row deletion preserves complete surviving stars and every intact edge;
every smaller colouring reconstructs while fixing the actual cap colours.
The native terminal target is one existing checked source witness. No target
colourability is assumed for larger members of the family.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedResidualCorridor

open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open SerialTangleSmallCutTransfer ZigzagRing GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OpenTangleBoundaryReindexColor GoertzelV24DeletedRegionRotationSplice
open GoertzelV24RotationCutDartDecomposition SerialTwoRowDeletion TwoSidedBoundaryReindex
open CubicRotationByteCertificate StoppedRowCommandConsumers.Residual228
open StoppedRowResidualGeometry

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

abbrev CapVertex := {v : Fin 228 // deletedRegionKeep StoppedResidualRingOccurrence.deleted v}
abbrev CapInterior := InternalDart RS (deletedRegionKeep StoppedResidualRingOccurrence.deleted)

def caps : OpenTangleData CapVertex CapInterior (Fin 18 ⊕ Fin 18) :=
  StoppedResidualRingOccurrence.outside.reindexBoundary StoppedResidualRingOccurrence.matching

abbrev map (phase : Fin 18) (n : Nat) := phaseClosed 18 caps (Equiv.refl _) phase n

theorem cap_vertex_count : Fintype.card CapVertex = 192 := by
  have h := OpenTangleVertexOccurrence.vertex_count RS StoppedResidualRingOccurrence.deleted
    StoppedResidualRingOccurrence.root StoppedResidualRingOccurrence.piece
    StoppedResidualRingOccurrence.occurrence
  change Fintype.card CapVertex + Fintype.card (Vtx 18) = Fintype.card (Fin 228) at h
  simp only [Vtx, Fintype.card_sum, Fintype.card_fin] at h
  omega

private theorem matching_undo :
    StoppedResidualRingOccurrence.matching.trans StoppedResidualRingOccurrence.matching.symm =
      Equiv.refl _ := by
  ext b
  simp

theorem base_piece : asOpen (phasedTube 18 0 0) = StoppedResidualRingOccurrence.piece := by
  rw [phasedTube_zero]
  rfl

/-- Literal source geometry supplies every family class field. -/
theorem base_class : BridgelessSphericalCubicMapData (map 0 0) := by
  have h := reindexedLeftComposite_class StoppedResidualRingOccurrence.outside
    StoppedResidualRingOccurrence.piece StoppedResidualRingOccurrence.matching.symm
    StoppedResidualRingOccurrence.matching.symm
    (StoppedResidualRingOccurrence.assembly_class Source.map_class)
  change BridgelessSphericalCubicMapData (caps.composeRotationSystem
    StoppedResidualRingOccurrence.piece
    (StoppedResidualRingOccurrence.matching.trans StoppedResidualRingOccurrence.matching.symm)) at h
  rw [matching_undo] at h
  change BridgelessSphericalCubicMapData
    (caps.composeRotationSystem (asOpen (phasedTube 18 0 0)) (Equiv.refl _))
  rw [base_piece]
  convert h using 1 <;> congr!

theorem map_class (phase : Fin 18) (n : Nat) : BridgelessSphericalCubicMapData (map phase n) :=
  phaseClosed_class 18 caps (Equiv.refl _) (by decide) 0 phase 0 n base_class

theorem vertex_count (n : Nat) : Fintype.card (CapVertex ⊕ (tube 18 n).V) = 228 + 36*n := by
  rw [Fintype.card_sum, cap_vertex_count, ← Nat.card_eq_fintype_card, tube_vertex_card]
  ring

theorem strict_decrease (n : Nat) :
    Fintype.card (CapVertex ⊕ (tube 18 n).V) <
      Fintype.card (CapVertex ⊕ (tube 18 (n+2)).V) := by
  rw [vertex_count, vertex_count]
  omega

theorem local_deletion (phase : Fin 18) (n : Nat) :
    Nonempty (RetainedStars (map phase (n+2)) (map (phase+1) n)) :=
  phaseClosed_retainedStars 18 caps phase n

/-- The whole-ring law handles every induction input and deletes 72 vertices. -/
theorem local_reduction (phase : Fin 18) (n : Nat) :
    Nonempty (RetainedStars (map phase (n+2)) (map (phase+1) n)) ∧
    BridgelessSphericalCubicMapData (map (phase+1) n) ∧
    Fintype.card (CapVertex ⊕ (tube 18 n).V) <
      Fintype.card (CapVertex ⊕ (tube 18 (n+2)).V) ∧
    (∀ c : (map (phase+1) n).EdgeColoring Color,
      (map (phase+1) n).IsTaitEdgeColoring c →
      ∃ old : (map phase (n+2)).EdgeColoring Color,
        (map phase (n+2)).IsTaitEdgeColoring old ∧
        ∀ d, old ((map phase (n+2)).edgeOf (composeDartEquiv (.inl d))) =
          c ((map (phase+1) n).edgeOf (composeDartEquiv (.inl d)))) := by
  have h := phaseClosed_literal_reduction 18 caps (by decide) base_class phase n
  exact ⟨h.1, h.2.1, strict_decrease n, h.2.2.2⟩

theorem two_deletions (phase : Fin 18) (n : Nat) :
    Nonempty (RetainedStars (map phase ((n+2)+2)) (map ((phase+1)+1) n)) := by
  obtain ⟨first⟩ := local_deletion phase (n+2)
  obtain ⟨second⟩ := local_deletion (phase+1) n
  exact ⟨first.comp second⟩

theorem two_reconstructions (phase : Fin 18) (n : Nat)
    (c : (map ((phase+1)+1) n).EdgeColoring Color)
    (hc : (map ((phase+1)+1) n).IsTaitEdgeColoring c) :
    ∃ middle : (map (phase+1) (n+2)).EdgeColoring Color,
    ∃ old : (map phase ((n+2)+2)).EdgeColoring Color,
      (map (phase+1) (n+2)).IsTaitEdgeColoring middle ∧
      (map phase ((n+2)+2)).IsTaitEdgeColoring old ∧
      (∀ d, middle ((map (phase+1) (n+2)).edgeOf (composeDartEquiv (.inl d))) =
        c ((map ((phase+1)+1) n).edgeOf (composeDartEquiv (.inl d)))) ∧
      (∀ d, old ((map phase ((n+2)+2)).edgeOf (composeDartEquiv (.inl d))) =
        middle ((map (phase+1) (n+2)).edgeOf (composeDartEquiv (.inl d)))) :=
  phaseClosed_reconstruct_twice 18 caps (Equiv.refl _) phase n c hc

/-- Native source witnesses are used only at the terminal map. -/
theorem terminal_transport (col : RotationSystemTaitColorable RS) :
    RotationSystemTaitColorable (map 0 0) := by
  have assembled := (OpenTangleVertexOccurrence.colorable_iff RS
    StoppedResidualRingOccurrence.deleted StoppedResidualRingOccurrence.root
    StoppedResidualRingOccurrence.piece StoppedResidualRingOccurrence.occurrence (.inl 0)).mpr col
  have h := (rotationSystemTaitColorable_reindexedLeftComposite_iff
    StoppedResidualRingOccurrence.outside StoppedResidualRingOccurrence.piece
    StoppedResidualRingOccurrence.matching.symm StoppedResidualRingOccurrence.matching.symm).mpr assembled
  change RotationSystemTaitColorable (caps.composeRotationSystem
    StoppedResidualRingOccurrence.piece
    (StoppedResidualRingOccurrence.matching.trans StoppedResidualRingOccurrence.matching.symm)) at h
  rw [matching_undo] at h
  change RotationSystemTaitColorable
    (caps.composeRotationSystem (asOpen (phasedTube 18 0 0)) (Equiv.refl _))
  rw [base_piece]
  convert h using 1 <;> congr!

/-- One fixed checked base, with no source-colourability premise for larger maps. -/
theorem terminal_colorable : RotationSystemTaitColorable (map 0 0) :=
  terminal_transport ⟨reconstructed, reconstructed_tait⟩

/-- The literal 192-to-228 universal repair reaches the same sewn base. -/
theorem terminal_from_smaller (c : Smaller.RS.EdgeColoring Color)
    (hc : Smaller.RS.IsTaitEdgeColoring c) : RotationSystemTaitColorable (map 0 0) := by
  obtain ⟨_, full, _, _, _, hf⟩ := StoppedCapUniversalRepair.every_smaller_colouring c hc
  exact terminal_transport ⟨full, hf⟩

end
end Mettapedia.GraphTheory.FourColor.StoppedResidualCorridor
