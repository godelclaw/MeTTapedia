import Mettapedia.GraphTheory.FourColor.ResidualInteriorStopGeometry

/-! # Corridors on an actual changed residual interior

The original ring occurs in the changed source with all of its darts and
rotations retained. Cutting that occurrence gives caps with different
internal attachments and the original ordered seam. Source geometry and
short returns are derived before invoking the universal stopping law.
-/

namespace Mettapedia.GraphTheory.FourColor.ResidualInteriorCorridor

open CubicRotationByteCertificate StoppedRowCommandConsumers.Residual228
open ResidualInteriorStopGeometry GoertzelV24OpenTangleComposition OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSideReassembly
open GoertzelV24DeletedRegionRotationSplice GoertzelV24ComplementaryShoreBoundaryOrder
open GoertzelV24TwoEdgeCutMinimality SerialTangleSmallCutTransfer ZigzagRing
open TwoSidedBoundaryReindex GoertzelV24OpenTangleBoundaryReindexColor

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev removed := StoppedResidualRingOccurrence.deleted
abbrev insideKeep := StoppedResidualRingOccurrence.insideKeep
abbrev retained := deletedRegionKeep removed
abbrev ringPiece := StoppedResidualRingOccurrence.piece

theorem inside_original (d : RS.D) : insideKeep (realized.vertOf d) ↔ insideKeep (RS.vertOf d) := by
  change StoppedResidualRingOccurrence.insideKeep (realized.vertOf d) ↔
    StoppedResidualRingOccurrence.insideKeep (RS.vertOf d)
  rw [StoppedResidualRingOccurrence.inside_iff,StoppedResidualRingOccurrence.inside_iff]
  exact (kept_original d).not

theorem ring_outside_exchange (d : RS.D) (hd : insideKeep (RS.vertOf d)) :
    ResidualInteriorExchange.outsideKeep (RS.vertOf d) := by
  have hk := (StoppedResidualRingOccurrence.inside_iff _).mp hd
  rw [ResidualInteriorExchange.outside_iff]
  constructor
  · intro hv
    apply hk
    exact hv ▸ exchanged_vertices_kept false
  · intro hv
    apply hk
    exact hv ▸ exchanged_vertices_kept true

def darts : ZigzagRing.AllDart 18 ≃ RetainedDart realized insideKeep :=
  Equiv.ofBijective (fun d => ⟨StoppedResidualRingOccurrence.rawDart d,
    (inside_original _).mpr (StoppedResidualRingOccurrence.darts_checked.1 d)⟩) ⟨by
    intro d e h
    exact StoppedResidualRingOccurrence.dart_left_inverse.injective (congrArg Subtype.val h), by
    intro d
    refine ⟨StoppedResidualRingOccurrence.inverseDart d.val,Subtype.ext ?_⟩
    exact StoppedResidualRingOccurrence.dart_right_inverse d.val
      ((StoppedResidualRingOccurrence.inside_iff _).mp ((inside_original _).mp d.property))⟩

def root : RetainedDart realized insideKeep :=
  ⟨StoppedResidualRingOccurrence.rawDart (.inr (.inl 0)),
    (inside_original _).mpr (StoppedResidualRingOccurrence.darts_checked.1 _)⟩

/-- The full original ring, rather than a selected boundary pattern. -/
def occurrence : OpenTangleIsomorphism.Iso ringPiece (ofVertexSide realized insideKeep root) := by
  apply OpenTangleIsomorphism.ofRetainedDarts ringPiece realized insideKeep root
    StoppedResidualRingOccurrence.vertices darts
  · intro i
    exact (inside_original _).mpr (StoppedResidualRingOccurrence.incidence_checked.1 i)
  · intro p
    exact fun h => StoppedResidualRingOccurrence.incidence_checked.2.1 p
      ((inside_original _).mp h)
  · intro i
    exact StoppedResidualRingOccurrence.incidence_checked.2.2.1 i
  · intro d
    apply Subtype.ext
    have fix := vertex_fixed (StoppedResidualRingOccurrence.rawDart d)
      (ring_outside_exchange _ (StoppedResidualRingOccurrence.darts_checked.1 d))
    exact (StoppedResidualRingOccurrence.incidence_checked.2.2.2.1 d).trans fix.symm
  · intro d
    apply Subtype.ext
    have fix := rotation_fixed (StoppedResidualRingOccurrence.rawDart d)
      (ring_outside_exchange _ (StoppedResidualRingOccurrence.darts_checked.1 d))
    exact (StoppedResidualRingOccurrence.incidence_checked.2.2.2.2 d).trans fix.symm

abbrev matching := OpenTangleVertexOccurrence.ports realized removed root ringPiece occurrence
abbrev outside := OpenTangleVertexOccurrence.outside realized removed root ringPiece occurrence (.inl 0)

theorem matching_literal (b : Fin 18 ⊕ Fin 18) : (matching b).1.1 = sourcePort b := by
  change ((complementBoundaryAlphaEquiv realized removed).symm (occurrence.boundary b)).1.1 = _
  rw [complementBoundaryAlphaEquiv_symm_val]
  exact StoppedResidualRingOccurrence.raw_port_checked b

abbrev CapVertex := {v : Fin 228 // retained v}
abbrev CapInterior := InternalDart realized retained

def caps : OpenTangleData CapVertex CapInterior (Fin 18 ⊕ Fin 18) :=
  outside.reindexBoundary matching

abbrev map (phase : Fin 18) (n : Nat) := phaseClosed 18 caps (Equiv.refl _) phase n

theorem cap_vertex_count : Fintype.card CapVertex = 192 := StoppedResidualCorridor.cap_vertex_count

theorem base_class : BridgelessSphericalCubicMapData (map 0 0) := by
  have h := reindexedLeftComposite_class outside ringPiece matching.symm matching.symm
    (OpenTangleVertexOccurrence.assembled_class realized removed root ringPiece occurrence
      (.inl 0) realized_class)
  have undo : matching.trans matching.symm = Equiv.refl _ := by ext b; simp
  change BridgelessSphericalCubicMapData
    (caps.composeRotationSystem ringPiece (matching.trans matching.symm)) at h
  rw [undo] at h
  change BridgelessSphericalCubicMapData
    (caps.composeRotationSystem (asOpen (phasedTube 18 0 0)) (Equiv.refl _))
  rw [phasedTube_zero]
  convert h using 1 <;> congr!

theorem map_class (phase : Fin 18) (n : Nat) : BridgelessSphericalCubicMapData (map phase n) :=
  phaseClosed_class 18 caps (Equiv.refl _) (by decide) 0 phase 0 n base_class

theorem port_return : ∀ b, JointStoppingSeamReduction.PortReturn 18 caps b := by
  apply OriginalCapShortReturns.port_return
  intro b
  have h := raw_returns b
  simpa only [OriginalCapShortReturns.RawReturn,StoppedResidualCorridor.retained_iff,
    matching_literal] using h

theorem cap_boundary_vertex (b : Fin 18 ⊕ Fin 18) :
    (caps.boundaryVert b).val = RS.vertOf (sourcePort b) := by
  change realized.vertOf ((matching b).1.1) = _
  rw [matching_literal]
  exact vertex_fixed _ (protected_paths b).1

def shore : LiteralCapSlab.Shore caps where
  inside := fun v => StoppedCapDuals.inside 0 v.val
  edge := by
    intro i
    change StoppedCapDuals.inside 0 (realized.vertOf i.1.1) ↔
      StoppedCapDuals.inside 0 (realized.vertOf (realized.alpha i.1.1))
    rw [shore_original,shore_original]
    apply StoppedResidualCorridor.cap_edges
    · apply (StoppedResidualCorridor.retained_iff _).mpr
      apply (kept_original _).mp
      exact (StoppedResidualCorridor.retained_iff _).mp i.1.2
    · apply (StoppedResidualCorridor.retained_iff _).mpr
      apply (kept_original _).mp
      exact (StoppedResidualCorridor.retained_iff _).mp i.2
  left := by
    intro i
    rw [cap_boundary_vertex]
    exact (StoppedResidualCorridor.cap_ports_checked i).1
  right := by
    intro i
    rw [cap_boundary_vertex]
    exact (StoppedResidualCorridor.cap_ports_checked i).2

abbrev leftCapSide {W : Type} : CapVertex ⊕ W → Prop := LiteralCapSlab.inner caps shore

/-- The changed cap geometry supplies every corridor occurrence. -/
def slab (phase : Fin 18) (n : Nat) :
    TubeSlab.SlabOf (map phase n) (phasedTube 18 phase n) leftCapSide :=
  LiteralCapSlab.occurrence caps shore (phasedTube 18 phase n)

theorem slab_rotation (phase : Fin 18) (n : Nat) : (slab phase n).RotationCompatible :=
  LiteralCapSlab.occurrence_rotation caps shore (phasedTube 18 phase n)

end
end Mettapedia.GraphTheory.FourColor.ResidualInteriorCorridor
