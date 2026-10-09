import Mettapedia.GraphTheory.FourColor.JointStoppingSeamReduction
import Mettapedia.GraphTheory.FourColor.OriginalCapShortReturns
import Mettapedia.GraphTheory.FourColor.StoppedResidualOccurrence
import Mettapedia.GraphTheory.FourColor.StoppedSixPortOccurrence

/-! # The joint stopping law on the original residual caps

The bounded observations follow original cap darts rather than a projected
boundary relation. They supply the actual two-row wiring law, which keeps
every retained cap star and reconstructs every proper smaller colouring.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedJointSeam

open GoertzelV24OpenTangleComposition ZigzagRing ShiftedWiring.Geometry
open JointStoppingSeamReduction GoertzelV24TwoEdgeCutMinimality
open CubicRotationByteCertificate GoertzelV24DeletedRegionRotationSplice
open SerialTangleSmallCutTransfer SerialTangleFaceCode SerialTwoRowDeletion Fin.NatCast

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem residual_raw_returns : ∀ b : Fin 18 ⊕ Fin 18,
    OriginalCapShortReturns.RawReturn StoppedRowCommandConsumers.Residual228.RS
      StoppedRowCommandConsumers.Residual228.keep
      (fun b => position 228 (StoppedRowCommandConsumers.Residual228.ports.read
        (StoppedResidualRingOccurrence.portIndex b))) b := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem residual_ports : ∀ b, PortReturn 18 StoppedResidualCorridor.caps b := by
  apply OriginalCapShortReturns.port_return
  intro b
  simpa only [OriginalCapShortReturns.RawReturn, StoppedResidualCorridor.retained_iff,
    StoppedResidualRingOccurrence.matching_literal] using residual_raw_returns b

theorem chorded_raw_returns : ∀ b : Fin 6 ⊕ Fin 6,
    OriginalCapShortReturns.RawReturn StoppedRowCommandConsumers.ChordedC32.RS
      StoppedRowCommandConsumers.ChordedC32.keep
      (fun b => position 32 (StoppedRowCommandConsumers.ChordedC32.ports.read
        (StoppedRowC32RingOccurrence.portIndex b))) b := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem chorded_ports : ∀ b, PortReturn 6 StoppedSixPortCorridor.caps b := by
  apply OriginalCapShortReturns.port_return
  intro b
  have retained (v : Fin 32) :
      deletedRegionKeep StoppedRowC32RingOccurrence.deleted v ↔
        StoppedRowCommandConsumers.ChordedC32.keep v := by
    simp [deletedRegionKeep, StoppedRowC32RingOccurrence.deleted]
  simpa only [OriginalCapShortReturns.RawReturn, retained,
    StoppedRowC32RingOccurrence.matching_literal] using chorded_raw_returns b

/-- Only six existing original-edge equalities are checked at this base. -/
theorem chorded_native_joint : ∀ i : Fin 6,
    StoppedRowCommandCheck.field StoppedRowCommandConsumers.ChordedC32.reconstructedWord
      (StoppedRowCommandConsumers.ChordedC32.source.edge
        (position 32 (StoppedRowCommandConsumers.ChordedC32.ports.read
          (StoppedRowC32RingOccurrence.portIndex (.inr i))))) =
    StoppedRowCommandCheck.field StoppedRowCommandConsumers.ChordedC32.reconstructedWord
      (StoppedRowCommandConsumers.ChordedC32.source.edge
        (position 32 (StoppedRowCommandConsumers.ChordedC32.ports.read
          (StoppedRowC32RingOccurrence.portIndex (.inl (i+1)))))) := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

/-- Changing the presentation of the intermediate tangle transports the
entire reconstruction statement, including its actual retained colours. -/
private theorem input_data_congr
    {V I W J A E : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    {k : Nat} [NeZero k] (caps : OpenTangleData V I (Fin k ⊕ Fin k))
    (T U : TwoSidedOpenTangleData W J (Fin k) (Fin k)) (same : T = U)
    (old : RotationSystem A E) (oldAt : I ⊕ (Fin k ⊕ Fin k) → old.D)
    (h : ∀ c : (OpenTangleClosedWitness.sewn caps T (Equiv.refl _)).EdgeColoring Color,
      (OpenTangleClosedWitness.sewn caps T (Equiv.refl _)).IsTaitEdgeColoring c →
        ∃ full : old.EdgeColoring Color, old.IsTaitEdgeColoring full ∧
          ∀ d, full (old.edgeOf (oldAt d)) =
            c ((OpenTangleClosedWitness.sewn caps T (Equiv.refl _)).edgeOf
              (composeDartEquiv (.inl d)))) :
    ∀ c : (OpenTangleClosedWitness.sewn caps U (Equiv.refl _)).EdgeColoring Color,
      (OpenTangleClosedWitness.sewn caps U (Equiv.refl _)).IsTaitEdgeColoring c →
        ∃ full : old.EdgeColoring Color, old.IsTaitEdgeColoring full ∧
          ∀ d, full (old.edgeOf (oldAt d)) =
            c ((OpenTangleClosedWitness.sewn caps U (Equiv.refl _)).edgeOf
              (composeDartEquiv (.inl d))) := by
  subst U
  exact h

namespace Residual

abbrev source := original 18 StoppedResidualCorridor.caps

theorem source_eq : source = StoppedResidualCorridor.map 0 1 := by
  unfold source original StoppedResidualCorridor.map phaseClosed OpenTangleClosedWitness.sewn
  congr!; simp only [phasedTube_zero]

theorem source_class : BridgelessSphericalCubicMapData source := by
  have h := StoppedResidualCorridor.map_class 0 1
  change BridgelessSphericalCubicMapData (StoppedResidualCorridor.caps.composeRotationSystem
    (asOpen (phasedTube 18 0 1)) (Equiv.refl _)) at h
  rw [phasedTube_zero] at h
  exact h

abbrev smaller := JointStoppingSeamReduction.smaller 18 StoppedResidualCorridor.caps
  StoppedResidualCorridor.shore residual_ports source_class

theorem source_vertices :
    Fintype.card (StoppedResidualCorridor.CapVertex ⊕ (tube 18 1).V) = 264 := by
  simpa using StoppedResidualCorridor.vertex_count 1

theorem smaller_vertices : Fintype.card StoppedResidualCorridor.CapVertex = 192 :=
  StoppedResidualCorridor.cap_vertex_count

/-- Both whole rows disappear; every surviving original cap star remains. -/
theorem reducing_stop :
    Nonempty (RetainedStars source smaller) ∧
    BridgelessSphericalCubicMapData smaller ∧
    Fintype.card StoppedResidualCorridor.CapVertex <
      Fintype.card (StoppedResidualCorridor.CapVertex ⊕ (tube 18 1).V) ∧
    (∀ c : smaller.EdgeColoring Color, smaller.IsTaitEdgeColoring c →
      ∃ full : source.EdgeColoring Color, source.IsTaitEdgeColoring full ∧
        ∀ d, full (source.edgeOf (oldExterior 18 StoppedResidualCorridor.caps d)) =
          c (smaller.edgeOf d)) :=
  JointStoppingSeamReduction.reducing_stop 18 StoppedResidualCorridor.caps
    (by decide) StoppedResidualCorridor.shore residual_ports source_class

/-- The first deletion and the stopping deletion share their actual intermediate map. -/
theorem two_deletions :
    Nonempty (RetainedStars (StoppedResidualCorridor.map (-1) 3) smaller) := by
  have h := StoppedResidualCorridor.local_deletion (-1) 1
  have phase : (-1 : Fin 18) + 1 = 0 := by decide
  rw [phase] at h
  rw [← source_eq] at h
  obtain ⟨first⟩ := h
  obtain ⟨last⟩ := reducing_stop.1
  exact ⟨first.comp last⟩

/-- Universal reconstruction uses one common intermediate colouring. -/
theorem two_reconstructions (c : smaller.EdgeColoring Color)
    (hc : smaller.IsTaitEdgeColoring c) :
    ∃ middle : source.EdgeColoring Color,
    ∃ full : (StoppedResidualCorridor.map (-1) 3).EdgeColoring Color,
      source.IsTaitEdgeColoring middle ∧
      (StoppedResidualCorridor.map (-1) 3).IsTaitEdgeColoring full ∧
      (∀ d, middle (source.edgeOf (oldExterior 18 StoppedResidualCorridor.caps d)) =
        c (smaller.edgeOf d)) ∧
      (∀ d, full ((StoppedResidualCorridor.map (-1) 3).edgeOf (composeDartEquiv (.inl d))) =
        middle (source.edgeOf (oldExterior 18 StoppedResidualCorridor.caps d))) := by
  obtain ⟨middle,hmiddle,hcap⟩ := reducing_stop.2.2.2 c hc
  have h := StoppedResidualCorridor.local_reduction (-1) 1
  have phase : (-1 : Fin 18) + 1 = 0 := by decide
  rw [phase] at h
  have lift : ∀ middle : source.EdgeColoring Color, source.IsTaitEdgeColoring middle →
      ∃ full : (StoppedResidualCorridor.map (-1) 3).EdgeColoring Color,
        (StoppedResidualCorridor.map (-1) 3).IsTaitEdgeColoring full ∧
          ∀ d, full ((StoppedResidualCorridor.map (-1) 3).edgeOf (composeDartEquiv (.inl d))) =
            middle (source.edgeOf (oldExterior 18 StoppedResidualCorridor.caps d)) := by
    exact input_data_congr StoppedResidualCorridor.caps (phasedTube 18 0 1)
      (tube 18 1).data (phasedTube_zero 18 1) (StoppedResidualCorridor.map (-1) 3)
      (fun d => composeDartEquiv (.inl d)) h.2.2.2
  obtain ⟨full,hfull,hret⟩ := lift middle hmiddle
  exact ⟨middle,full,hmiddle,hfull,hcap,hret⟩

end Residual

namespace Chorded

def shore : LiteralCapSlab.Shore StoppedSixPortCorridor.caps where
  inside := fun v => StoppedSixPortCorridor.inLeftCap v.val
  edge := StoppedSixPortCorridor.cap_internal_shore
  left := by
    intro i
    rw [StoppedSixPortCorridor.cap_boundary_vertex]
    exact (StoppedSixPortCorridor.cap_ports_checked i).1
  right := by
    intro i
    rw [StoppedSixPortCorridor.cap_boundary_vertex]
    exact (StoppedSixPortCorridor.cap_ports_checked i).2

abbrev source := original 6 StoppedSixPortCorridor.caps

theorem source_eq : source = StoppedSixPortCorridor.map 0 1 := by
  unfold source original StoppedSixPortCorridor.map phaseClosed OpenTangleClosedWitness.sewn
  congr!; simp only [phasedTube_zero]

theorem source_class : BridgelessSphericalCubicMapData source := by
  have h := StoppedSixPortCorridor.map_class 0 1
  change BridgelessSphericalCubicMapData (StoppedSixPortCorridor.caps.composeRotationSystem
    (asOpen (phasedTube 6 0 1)) (Equiv.refl _)) at h
  rw [phasedTube_zero] at h
  exact h

abbrev smaller := JointStoppingSeamReduction.smaller 6 StoppedSixPortCorridor.caps
  shore chorded_ports source_class

theorem source_vertices :
    Fintype.card (StoppedSixPortCorridor.CapVertex ⊕ (tube 6 1).V) = 44 := by
  simpa using StoppedSixPortCorridor.vertex_count 0 1

theorem smaller_vertices : Fintype.card StoppedSixPortCorridor.CapVertex = 20 :=
  StoppedSixPortCorridor.cap_vertex_count

theorem reducing_stop :
    Nonempty (RetainedStars source smaller) ∧
    BridgelessSphericalCubicMapData smaller ∧
    Fintype.card StoppedSixPortCorridor.CapVertex <
      Fintype.card (StoppedSixPortCorridor.CapVertex ⊕ (tube 6 1).V) ∧
    (∀ c : smaller.EdgeColoring Color, smaller.IsTaitEdgeColoring c →
      ∃ full : source.EdgeColoring Color, source.IsTaitEdgeColoring full ∧
        ∀ d, full (source.edgeOf (oldExterior 6 StoppedSixPortCorridor.caps d)) =
          c (smaller.edgeOf d)) :=
  JointStoppingSeamReduction.reducing_stop 6 StoppedSixPortCorridor.caps
    (by decide) shore chorded_ports source_class

/-- The native terminal reuses an existing source witness; no new colour
word or complete Four Colour theorem is introduced. -/
theorem terminal_colorable : RotationSystemTaitColorable smaller := by
  let col := StoppedRowCommandConsumers.ChordedC32.reconstructed
  let capColour := fun d => col (StoppedRowCommandConsumers.ChordedC32.RS.edgeOf
    (OriginalCapShortReturns.reading StoppedRowCommandConsumers.ChordedC32.RS
      (deletedRegionKeep StoppedRowC32RingOccurrence.deleted)
      StoppedRowC32RingOccurrence.matching d))
  apply JointStoppingSeamReduction.terminal_colour 6 StoppedSixPortCorridor.caps
    shore chorded_ports source_class capColour
  · exact OriginalCapShortReturns.open_colour _ _ _ _ col
      StoppedRowCommandConsumers.ChordedC32.reconstructed_tait
  · intro i
    have port (b : Fin 6 ⊕ Fin 6) : capColour (.inr b) =
        col (StoppedRowCommandConsumers.ChordedC32.RS.edgeOf
          (position 32 (StoppedRowCommandConsumers.ChordedC32.ports.read
            (StoppedRowC32RingOccurrence.portIndex b)))) := by
      change col (StoppedRowCommandConsumers.ChordedC32.RS.edgeOf
        (StoppedRowC32RingOccurrence.matching b).1.1) = _
      rw [StoppedRowC32RingOccurrence.matching_literal]
    rw [port, port]
    exact chorded_native_joint i

/-- The first deletion and the stopping deletion share their actual intermediate map. -/
theorem two_deletions :
    Nonempty (RetainedStars (StoppedSixPortCorridor.map (-1) 3) smaller) := by
  have h := StoppedSixPortCorridor.local_deletion (-1) 1
  have phase : (-1 : Fin 6) + 1 = 0 := by decide
  rw [phase] at h
  rw [← source_eq] at h
  obtain ⟨first⟩ := h
  obtain ⟨last⟩ := reducing_stop.1
  exact ⟨first.comp last⟩

/-- Universal reconstruction uses one common intermediate colouring. -/
theorem two_reconstructions (c : smaller.EdgeColoring Color)
    (hc : smaller.IsTaitEdgeColoring c) :
    ∃ middle : source.EdgeColoring Color,
    ∃ full : (StoppedSixPortCorridor.map (-1) 3).EdgeColoring Color,
      source.IsTaitEdgeColoring middle ∧
      (StoppedSixPortCorridor.map (-1) 3).IsTaitEdgeColoring full ∧
      (∀ d, middle (source.edgeOf (oldExterior 6 StoppedSixPortCorridor.caps d)) =
        c (smaller.edgeOf d)) ∧
      (∀ d, full ((StoppedSixPortCorridor.map (-1) 3).edgeOf (composeDartEquiv (.inl d))) =
        middle (source.edgeOf (oldExterior 6 StoppedSixPortCorridor.caps d))) := by
  obtain ⟨middle,hmiddle,hcap⟩ := reducing_stop.2.2.2 c hc
  have h := StoppedSixPortCorridor.local_reduction (-1) 1
  have phase : (-1 : Fin 6) + 1 = 0 := by decide
  rw [phase] at h
  have lift : ∀ middle : source.EdgeColoring Color, source.IsTaitEdgeColoring middle →
      ∃ full : (StoppedSixPortCorridor.map (-1) 3).EdgeColoring Color,
        (StoppedSixPortCorridor.map (-1) 3).IsTaitEdgeColoring full ∧
          ∀ d, full ((StoppedSixPortCorridor.map (-1) 3).edgeOf (composeDartEquiv (.inl d))) =
            middle (source.edgeOf (oldExterior 6 StoppedSixPortCorridor.caps d)) := by
    exact input_data_congr StoppedSixPortCorridor.caps (phasedTube 6 0 1)
      (tube 6 1).data (phasedTube_zero 6 1) (StoppedSixPortCorridor.map (-1) 3)
      (fun d => composeDartEquiv (.inl d)) h.2.2.2
  obtain ⟨full,hfull,hret⟩ := lift middle hmiddle
  exact ⟨middle,full,hmiddle,hfull,hcap,hret⟩


theorem source_colorable : RotationSystemTaitColorable source := by
  obtain ⟨c,hc⟩ := terminal_colorable
  obtain ⟨full,hfull,_⟩ := reducing_stop.2.2.2 c hc
  exact ⟨full,hfull⟩

theorem phase_zero_one_colorable :
    RotationSystemTaitColorable (StoppedSixPortCorridor.map 0 1) := by
  change RotationSystemTaitColorable (StoppedSixPortCorridor.caps.composeRotationSystem
    (asOpen (phasedTube 6 0 1)) (Equiv.refl _))
  rw [phasedTube_zero]
  exact source_colorable

set_option maxHeartbeats 200000

/-- Repeated literal shortening ends at the native stopping map. -/
theorem aligned_odd_height_colorable (phase : Fin 6) (r : Nat)
    (aligned : phase + (r : Fin 6) = 0) :
    RotationSystemTaitColorable (StoppedSixPortCorridor.map phase (1+2*r)) := by
  have base : RotationSystemTaitColorable
      (StoppedSixPortCorridor.map (phase + (r : Fin 6)) 1) := by
    rw [aligned]
    exact phase_zero_one_colorable
  obtain ⟨c,hc⟩ := base
  obtain ⟨full,hfull,_⟩ := phaseClosed_reconstruct_many 6 StoppedSixPortCorridor.caps
    (Equiv.refl _) phase 1 r c hc
  exact ⟨full,hfull⟩

/-- Geometry supplies the actual occurrence at every height in this named branch. -/
theorem recognized_odd_branch (phase : Fin 6) (r : Nat)
    (aligned : phase + (r : Fin 6) = 0) :
    BridgelessSphericalCubicMapData (StoppedSixPortCorridor.map phase (1+2*r)) ∧
      Nonempty (TubeSlab.SlabOf (StoppedSixPortCorridor.map phase (1+2*r))
        (phasedTube 6 phase (1+2*r)) StoppedSixPortCorridor.leftCapSide) ∧
      (StoppedSixPortCorridor.occurrence phase (1+2*r)).RotationCompatible ∧
      RotationSystemTaitColorable (StoppedSixPortCorridor.map phase (1+2*r)) :=
  ⟨StoppedSixPortCorridor.map_class phase (1+2*r),
    ⟨StoppedSixPortCorridor.occurrence phase (1+2*r)⟩,
    StoppedSixPortCorridor.occurrence_rotation phase (1+2*r),
    aligned_odd_height_colorable phase r aligned⟩

theorem odd_branch_vertices (r : Nat) :
    Fintype.card (StoppedSixPortCorridor.CapVertex ⊕ (tube 6 (1+2*r)).V) = 44+24*r := by
  rw [StoppedSixPortCorridor.vertex_count 0]
  ring

end Chorded
end

end Mettapedia.GraphTheory.FourColor.StoppedJointSeam
