import Mettapedia.GraphTheory.FourColor.StoppedResidualOccurrence

/-! # Native coverage of the phase-aligned residual corridor branch

The whole-ring law supplies arbitrarily many literal reductions. One checked
terminal witness closes the stated phase-aligned branch, with exact vertex
loss and independently constructed occurrences at every intermediate map.
Other terminal phases and unrelated cap shapes remain separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedResidualCorridor

open GoertzelV24TwoEdgeCutMinimality SerialTangleSmallCutTransfer ZigzagRing
open TubeSlab Fin.NatCast

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

theorem aligned_even_height_colorable (phase : Fin 18) (r : Nat)
    (aligned : phase + (r : Fin 18) = 0) :
    RotationSystemTaitColorable (map phase (2*r)) := by
  have base : RotationSystemTaitColorable (map (phase + (r : Fin 18)) 0) := by
    rw [aligned]
    exact terminal_colorable
  obtain ⟨c, hc⟩ := base
  have repaired : RotationSystemTaitColorable (map phase (0+2*r)) := by
    obtain ⟨old, ho, _⟩ := phaseClosed_reconstruct_many 18 caps (Equiv.refl _)
      phase 0 r c hc
    exact ⟨old, ho⟩
  exact (congrArg (fun n => RotationSystemTaitColorable (map phase n))
    (Nat.zero_add (2*r))).mp repaired

/-- Geometry supplies the actual occurrence and native colouring of this named branch. -/
theorem recognized_aligned_branch (phase : Fin 18) (r : Nat)
    (aligned : phase + (r : Fin 18) = 0) :
    BridgelessSphericalCubicMapData (map phase (2*r)) ∧
      Nonempty (SlabOf (map phase (2*r)) (phasedTube 18 phase (2*r)) leftCapSide) ∧
      (occurrence phase (2*r)).RotationCompatible ∧
      RotationSystemTaitColorable (map phase (2*r)) :=
  ⟨map_class phase (2*r), ⟨occurrence phase (2*r)⟩,
    occurrence_rotation phase (2*r), aligned_even_height_colorable phase r aligned⟩

theorem unbounded_branch (r : Nat) :
    RotationSystemTaitColorable (map (-(r : Fin 18)) (2*r)) :=
  aligned_even_height_colorable _ r (neg_add_cancel _)

theorem branch_vertex_count (r : Nat) :
    Fintype.card (CapVertex ⊕ (tube 18 (2*r)).V) = 228 + 72*r := by
  rw [vertex_count]
  ring

/-- The native residual source cannot be a relabelling of the smaller six-port branch. -/
theorem native_size_distinct (n : Nat) : 228 ≠ 32 + 12*n := by omega

end
end Mettapedia.GraphTheory.FourColor.StoppedResidualCorridor
