import Mettapedia.GraphTheory.FourColor.StoppedSixPortOccurrence

/-! # Coverage of the phase-aligned stopping-cap branch

A canonical colouring of the literal twenty-vertex replacement supplies
the native terminal source through universal repair. Two-row shortening
then colours an unbounded branch whose final attachment is phase zero.
The branch condition is explicit; no other terminal phase or arbitrary
planar-map supply is asserted.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedSixPortCorridor

open CubicRotationByteCertificate StoppedRowCommandConsumers.ChordedC32
open StoppedRowCommandCheck RotationPatchCommands StoppedRowC32Classification
open GoertzelV24TwoEdgeCutMinimality SerialTangleSmallCutTransfer ZigzagRing
open TubeSlab
open Fin.NatCast

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The terminal base is coloured natively through the actual stopping repair. -/
theorem terminal_colorable : RotationSystemTaitColorable (map 0 0) := by
  have proper := starProper_local small small_valid (fun _ => True)
    (canonical 0) (canonical_proper 0)
  exact terminal_from_smaller
    (colouringOfLocal (small.rotation small_valid) (canonical 0) proper)
    (colouringOfLocal_tait (small.rotation small_valid) (canonical 0) proper)

/-- This explicit phase condition makes all successive shortenings reach the native base. -/
theorem aligned_even_height_colorable (phase : Fin 6) (r : Nat)
    (aligned : phase + (r : Fin 6) = 0) :
    RotationSystemTaitColorable (map phase (2 * r)) := by
  have base : RotationSystemTaitColorable (map (phase + (r : Fin 6)) 0) := by
    rw [aligned]
    exact terminal_colorable
  obtain ⟨c, hc⟩ := base
  have repaired : RotationSystemTaitColorable (map phase (0 + 2 * r)) := by
    obtain ⟨old, ho, _⟩ := phaseClosed_reconstruct_many 6 caps (Equiv.refl _)
      phase 0 r c hc
    exact ⟨old, ho⟩
  exact (congrArg (fun n => RotationSystemTaitColorable (map phase n))
    (Nat.zero_add (2 * r))).mp repaired

/-- Actual geometry supplies recognition and the native induction for an unbounded branch. -/
theorem recognized_aligned_branch (phase : Fin 6) (r : Nat)
    (aligned : phase + (r : Fin 6) = 0) :
    BridgelessSphericalCubicMapData (map phase (2 * r)) ∧
      Nonempty (SlabOf (map phase (2 * r)) (phasedTube 6 phase (2 * r)) leftCapSide) ∧
      (occurrence phase (2 * r)).RotationCompatible ∧
      RotationSystemTaitColorable (map phase (2 * r)) :=
  ⟨map_class phase (2 * r), ⟨occurrence phase (2 * r)⟩,
    occurrence_rotation phase (2 * r), aligned_even_height_colorable phase r aligned⟩

/-- The branch includes arbitrarily many literal rows. -/
theorem unbounded_branch (r : Nat) :
    RotationSystemTaitColorable (map (-(r : Fin 6)) (2 * r)) :=
  aligned_even_height_colorable _ r (neg_add_cancel _)

end
end Mettapedia.GraphTheory.FourColor.StoppedSixPortCorridor
