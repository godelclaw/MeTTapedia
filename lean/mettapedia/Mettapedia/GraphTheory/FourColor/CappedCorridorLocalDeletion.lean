import Mettapedia.GraphTheory.FourColor.SerialTwoRowDeletion
import Mettapedia.GraphTheory.FourColor.CappedCorridorCoverage

/-!
# Local two-row deletion in the actual capped family

The package equality for literal tube growth identifies the last two rings
in the original sewn map. Deleting them retains the complete original stars
and all old edges between surviving vertices. The exposed right ports are
paired with the one-coordinate advance computed by `SerialTwoRowDeletion`.

The class, strict descent, occurrence supply and colouring reconstruction
refer to these same family members. Two surviving-star readings compose
through the same intermediate map as the two colouring reconstructions.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open ZigzagRing SerialTwoRowDeletion GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype appendRingVertexFintype appendRingInteriorFintype
set_option backward.isDefEq.respectTransparency false

private theorem hidden_stars_congr (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (T U : HiddenTangle (Fin k) (Fin k))
    [Fintype T.V] [DecidableEq T.V] [Fintype T.I] [DecidableEq T.I]
    [Fintype U.V] [DecidableEq U.V] [Fintype U.I] [DecidableEq U.I]
    (h : T = U) (phase : Fin k)
    {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (next : RotationSystem W E) :
    Nonempty (RetainedStars
      (literalClosed k hk (TwoSidedBoundaryReindex.reindex T.data (phasePorts k phase)))
      next) ↔
    Nonempty (RetainedStars
      (literalClosed k hk (TwoSidedBoundaryReindex.reindex U.data (phasePorts k phase)))
      next) := by
  subst U
  congr!

/-- The actual smaller family member retains every original surviving star.
The deleted vertices are the two last literal appended rings. -/
theorem local_deletion_stars (k : ℕ) [NeZero k] (hk : 2 ≤ k) (phase : Fin k) (n : ℕ) :
    Nonempty (RetainedStars (map k hk phase (n + 2)) (map k hk (phase + 1) n)) := by
  apply (hidden_stars_congr k hk (tube k (n + 2))
    (HiddenTangle.appendRing k (HiddenTangle.appendRing k (tube k n)))
    (literal_two_ring_extension k n) phase (map k hk (phase + 1) n)).mpr
  convert (show Nonempty (RetainedStars
    (larger k (caps k hk) (tube k n).data phase)
    (smaller k (caps k hk) (tube k n).data phase)) from
      ⟨retainedStars k (caps k hk) (tube k n).data phase⟩) using 1
  congr!

/-- The same smaller map is used by the local surgery and the universal lift. -/
theorem local_reduction (phase : Fin 5) (n : ℕ) :
    Nonempty (RetainedStars (map 5 (by omega) phase (n + 2))
      (map 5 (by omega) (phase + 1) n)) ∧
    BridgelessSphericalCubicMapData (map 5 (by omega) (phase + 1) n) ∧
    Fintype.card (CapVertex 5 ⊕ (tube 5 n).V) <
      Fintype.card (CapVertex 5 ⊕ (tube 5 (n + 2)).V) ∧
    (∀ (c : (map 5 (by omega) (phase + 1) n).EdgeColoring Color),
      (map 5 (by omega) (phase + 1) n).IsTaitEdgeColoring c →
      ∃ old : (map 5 (by omega) phase (n + 2)).EdgeColoring Color,
        (map 5 (by omega) phase (n + 2)).IsTaitEdgeColoring old ∧
        ∀ d, old ((map 5 (by omega) phase (n + 2)).edgeOf
            (composeDartEquiv (.inl d))) =
          c ((map 5 (by omega) (phase + 1) n).edgeOf
            (composeDartEquiv (.inl d)))) := by
  obtain ⟨_, hclass, _, hsize, hlift⟩ := successor_branch phase n
  exact ⟨local_deletion_stars 5 (by omega) phase n, hclass, by omega, hlift⟩

/-- Both local operations retain the original stars through the same middle map. -/
theorem local_deletion_twice (k : ℕ) [NeZero k] (hk : 2 ≤ k) (phase : Fin k) (n : ℕ) :
    Nonempty (RetainedStars (map k hk phase ((n + 2) + 2))
      (map k hk ((phase + 1) + 1) n)) := by
  obtain ⟨first⟩ := local_deletion_stars k hk phase (n + 2)
  obtain ⟨second⟩ := local_deletion_stars k hk (phase + 1) n
  exact ⟨first.comp second⟩

/-- The named even-height branch now includes literal local descent.
All occurrence guards and the second occurrence come from cap sewing. -/
theorem local_family_coverage (phase : Fin 5) (r : ℕ) :
    BridgelessSphericalCubicMapData (map 5 (by omega) phase (2 * r)) ∧
      RotationSystemTaitColorable (map 5 (by omega) phase (2 * r)) ∧
      Nonempty {S : TubeSlab.SlabOf (map 5 (by omega) phase (2 * r))
        (phasedTube 5 phase (2 * r)) (leftCapSide 5) // S.RotationCompatible} ∧
      Nonempty (RetainedStars (map 5 (by omega) phase (2 * r + 2))
        (map 5 (by omega) (phase + 1) (2 * r))) := by
  obtain ⟨hc, ht, ho, _⟩ := closed_family_coverage phase r
  exact ⟨hc, ht, ho, local_deletion_stars 5 (by omega) phase (2 * r)⟩

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
