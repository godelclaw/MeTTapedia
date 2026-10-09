import Mettapedia.GraphTheory.FourColor.ResidualInteriorCorridor

/-! # Stopping after an actual interior exchange

The changed residual caps satisfy the stopping law with the original
ordered ports. Every smaller colouring reconstructs while keeping every
retained cap star. The native terminal witness uses the existing common
repair history and the proved equality of the exchanged leg colours.
-/

namespace Mettapedia.GraphTheory.FourColor.ResidualInteriorStopping

open GoertzelV24OpenTangleComposition OpenTangleData
open GoertzelV24TwoEdgeCutMinimality GoertzelV24DeletedRegionRotationSplice
open CubicRotationByteCertificate StoppedRowCommandConsumers.Residual228
open ResidualInteriorCorridor ResidualInteriorStopGeometry ZigzagRing
open JointStoppingSeamReduction SerialTangleSmallCutTransfer
open ShiftedWiring.Geometry SerialTwoRowDeletion Fin.NatCast

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev source := original 18 caps

theorem source_eq : source = map 0 1 := by
  unfold source original map phaseClosed OpenTangleClosedWitness.sewn
  congr!; simp only [phasedTube_zero]

theorem source_class : BridgelessSphericalCubicMapData source := by
  have h := map_class 0 1
  change BridgelessSphericalCubicMapData
    (caps.composeRotationSystem (asOpen (phasedTube 18 0 1)) (Equiv.refl _)) at h
  rw [phasedTube_zero] at h
  exact h

abbrev smaller := JointStoppingSeamReduction.smaller 18 caps shore port_return source_class

theorem vertex_count (n : Nat) : Fintype.card (CapVertex ⊕ (tube 18 n).V) = 192+36*(n+1) := by
  rw [Fintype.card_sum,cap_vertex_count,← Nat.card_eq_fintype_card,tube_vertex_card]

theorem source_vertices : Fintype.card (CapVertex ⊕ (tube 18 1).V) = 264 := by
  simpa using vertex_count 1

/-- Strict stopping is universal in the smaller colouring, including joint readback. -/
theorem reducing_stop :
    Nonempty (RetainedStars source smaller) ∧
    BridgelessSphericalCubicMapData smaller ∧
    Fintype.card CapVertex < Fintype.card (CapVertex ⊕ (tube 18 1).V) ∧
    (∀ c : smaller.EdgeColoring Color, smaller.IsTaitEdgeColoring c →
      ∃ full : source.EdgeColoring Color, source.IsTaitEdgeColoring full ∧
        ∀ d, full (source.edgeOf (oldExterior 18 caps d)) = c (smaller.edgeOf d)) :=
  JointStoppingSeamReduction.reducing_stop 18 caps (by decide) shore port_return source_class

theorem local_deletion (phase : Fin 18) (n : Nat) :
    Nonempty (RetainedStars (map phase (n+2)) (map (phase+1) n)) :=
  phaseClosed_retainedStars 18 caps phase n

theorem local_reduction (phase : Fin 18) (n : Nat) :
    Nonempty (RetainedStars (map phase (n+2)) (map (phase+1) n)) ∧
    BridgelessSphericalCubicMapData (map (phase+1) n) ∧
    Fintype.card (CapVertex ⊕ (tube 18 n).V) <
      Fintype.card (CapVertex ⊕ (tube 18 (n+2)).V) ∧
    (∀ c : (map (phase+1) n).EdgeColoring Color, (map (phase+1) n).IsTaitEdgeColoring c →
      ∃ full : (map phase (n+2)).EdgeColoring Color,
        (map phase (n+2)).IsTaitEdgeColoring full ∧
        ∀ d, full ((map phase (n+2)).edgeOf (composeDartEquiv (.inl d))) =
          c ((map (phase+1) n).edgeOf (composeDartEquiv (.inl d)))) := by
  have h := phaseClosed_literal_reduction 18 caps (by decide) base_class phase n
  have strict : Fintype.card (CapVertex ⊕ (tube 18 n).V) <
      Fintype.card (CapVertex ⊕ (tube 18 (n+2)).V) := by
    rw [vertex_count,vertex_count]
    omega
  exact ⟨h.1,h.2.1,strict,h.2.2.2⟩

theorem two_deletions : Nonempty (RetainedStars (map (-1) 3) smaller) := by
  have first := local_deletion (-1) 1
  have phase : (-1 : Fin 18)+1 = 0 := by decide
  rw [phase,← source_eq] at first
  obtain ⟨first⟩ := first
  obtain ⟨last⟩ := reducing_stop.1
  exact ⟨first.comp last⟩

/-- One common intermediate colouring composes the two reconstruction steps. -/
theorem two_reconstructions (c : smaller.EdgeColoring Color) (hc : smaller.IsTaitEdgeColoring c) :
    ∃ middle : source.EdgeColoring Color,
    ∃ full : (map (-1) 3).EdgeColoring Color,
      source.IsTaitEdgeColoring middle ∧ (map (-1) 3).IsTaitEdgeColoring full ∧
      (∀ d, middle (source.edgeOf (oldExterior 18 caps d)) = c (smaller.edgeOf d)) ∧
      (∀ d, full ((map (-1) 3).edgeOf (composeDartEquiv (.inl d))) =
        middle (source.edgeOf (oldExterior 18 caps d))) := by
  obtain ⟨middle,hmiddle,hcap⟩ := reducing_stop.2.2.2 c hc
  have h := (local_reduction (-1) 1).2.2.2
  have phase : (-1 : Fin 18)+1 = 0 := by decide
  rw [phase] at h
  change (∀ c : (caps.composeRotationSystem (asOpen (phasedTube 18 0 1))
      (Equiv.refl _)).EdgeColoring Color,
    (caps.composeRotationSystem (asOpen (phasedTube 18 0 1)) (Equiv.refl _)).IsTaitEdgeColoring c →
      ∃ full : (map (-1) 3).EdgeColoring Color, (map (-1) 3).IsTaitEdgeColoring full ∧
        ∀ d, full ((map (-1) 3).edgeOf (composeDartEquiv (.inl d))) =
          c ((caps.composeRotationSystem (asOpen (phasedTube 18 0 1))
            (Equiv.refl _)).edgeOf (composeDartEquiv (.inl d)))) at h
  rw [phasedTube_zero] at h
  obtain ⟨full,hfull,hret⟩ := h middle hmiddle
  exact ⟨middle,full,hmiddle,hfull,hcap,hret⟩

abbrev capColour := fun d => StoppedResidualJointRepair.f7
  (realized.edgeOf (OriginalCapShortReturns.reading realized retained matching d))

theorem cap_proper : OpenTangleClosedWitness.IsColor caps capColour := by
  apply OriginalCapShortReturns.open_field
  exact ⟨fun d hd => native_retained_field.1 d ((StoppedResidualCorridor.retained_iff _).mp hd),
    fun d e hd => native_retained_field.2 d e ((StoppedResidualCorridor.retained_iff _).mp hd)⟩

theorem native_joint : ∀ i : Fin 18,
    capColour (.inr (.inr i)) = capColour (.inr (.inl (i+1))) := by
  intro i
  have port (b : Fin 18 ⊕ Fin 18) : capColour (.inr b) =
      StoppedResidualJointRepair.f7 (RS.edgeOf (sourcePort b)) := by
    change StoppedResidualJointRepair.f7 (realized.edgeOf (matching b).1.1) = _
    rw [matching_literal]
  rw [port,port]
  exact StoppedResidualJointRepair.native_joint i

theorem terminal_colorable : RotationSystemTaitColorable smaller :=
  JointStoppingSeamReduction.terminal_colour 18 caps shore port_return source_class
    capColour cap_proper native_joint

theorem source_colorable : RotationSystemTaitColorable source := by
  obtain ⟨c,hc⟩ := terminal_colorable
  obtain ⟨full,hfull,_⟩ := reducing_stop.2.2.2 c hc
  exact ⟨full,hfull⟩

theorem phase_zero_one_colorable : RotationSystemTaitColorable (map 0 1) := by
  rw [← source_eq]
  exact source_colorable

/-- The changed cap interiors support arbitrarily many shortenings and a native stop. -/
theorem aligned_odd_height_colorable (phase : Fin 18) (r : Nat)
    (aligned : phase+(r : Fin 18) = 0) : RotationSystemTaitColorable (map phase (1+2*r)) := by
  have base : RotationSystemTaitColorable (map (phase+(r : Fin 18)) 1) := by
    rw [aligned]
    exact phase_zero_one_colorable
  obtain ⟨c,hc⟩ := base
  obtain ⟨full,hfull,_⟩ := phaseClosed_reconstruct_many 18 caps (Equiv.refl _) phase 1 r c hc
  exact ⟨full,hfull⟩

theorem recognized_odd_branch (phase : Fin 18) (r : Nat)
    (aligned : phase+(r : Fin 18) = 0) :
    BridgelessSphericalCubicMapData (map phase (1+2*r)) ∧
      Nonempty (TubeSlab.SlabOf (map phase (1+2*r)) (phasedTube 18 phase (1+2*r)) leftCapSide) ∧
      (slab phase (1+2*r)).RotationCompatible ∧
      RotationSystemTaitColorable (map phase (1+2*r)) :=
  ⟨map_class phase (1+2*r),⟨slab phase (1+2*r)⟩,slab_rotation phase (1+2*r),
    aligned_odd_height_colorable phase r aligned⟩

theorem odd_branch_vertices (r : Nat) :
    Fintype.card (CapVertex ⊕ (tube 18 (1+2*r)).V) = 264+72*r := by
  rw [vertex_count]
  ring

end
end Mettapedia.GraphTheory.FourColor.ResidualInteriorStopping
