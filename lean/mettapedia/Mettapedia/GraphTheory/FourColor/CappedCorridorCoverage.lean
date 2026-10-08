import Mettapedia.GraphTheory.FourColor.CappedCorridorInduction
import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseGSLT

/-!
# A closed constructor branch with independently supplied occurrences

The literal operation replaces the complete corridor between two fixed
pentagonal caps. Its ordered right attachment advances by one coordinate.
Geometry and both successive occurrences are outputs of the construction;
every final colouring lifts through the same intermediate witness, with
all cap dart colours retained. The native base closes every even height.

This branch concerns the stated capped family. `CappedCorridorLocalDeletion`
proves the retained original stars for its literal local surgery;
`CappedCorridorCursorDepth` derives the facial guards for whole-tube
recognition. Supplying such a corridor in a general ambient map remains a
separate geometry obligation.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open ZigzagRing TubeSlab GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

/-- Height variation is literal serial gluing of two rings. -/
theorem literal_two_ring_extension (k : ℕ) [NeZero k] (n : ℕ) :
    tube k (n + 2) = HiddenTangle.appendRing k (HiddenTangle.appendRing k (tube k n)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, tube_succ, tube_succ]

/-- The ordered right port is the original port at its shifted coordinate. -/
theorem right_attachment (k : ℕ) [NeZero k] (phase i : Fin k) :
    phasePorts k phase (.inr i) = .inr (i + phase) := rfl

/-- The complete embedded occurrence and its rotation law need no extra input. -/
theorem supplied_occurrence (phase : Fin 5) (n : ℕ) :
    Nonempty {S : SlabOf (map 5 (by omega) phase n) (phasedTube 5 phase n)
      (leftCapSide 5) // S.RotationCompatible} :=
  ⟨occurrence 5 (by omega) phase n, occurrence_rotation 5 (by omega) phase n⟩

/-- A supplied geometric branch, exact descent, and universal reconstruction. -/
theorem successor_branch (phase : Fin 5) (n : ℕ) :
    BridgelessSphericalCubicMapData (map 5 (by omega) phase (n + 2)) ∧
      BridgelessSphericalCubicMapData (map 5 (by omega) (phase + 1) n) ∧
      Nonempty {S : SlabOf (map 5 (by omega) phase (n + 2))
        (phasedTube 5 phase (n + 2)) (leftCapSide 5) // S.RotationCompatible} ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 (n + 2)).V) =
        Fintype.card (CapVertex 5 ⊕ (tube 5 n).V) + 20 ∧
      (∀ (c : (map 5 (by omega) (phase + 1) n).EdgeColoring Color),
        (map 5 (by omega) (phase + 1) n).IsTaitEdgeColoring c →
        ∃ old : (map 5 (by omega) phase (n + 2)).EdgeColoring Color,
          (map 5 (by omega) phase (n + 2)).IsTaitEdgeColoring old ∧
          ∀ d, old ((map 5 (by omega) phase (n + 2)).edgeOf
              (composeDartEquiv (.inl d))) =
            c ((map 5 (by omega) (phase + 1) n).edgeOf
              (composeDartEquiv (.inl d)))) := by
  refine ⟨map_class phase (n + 2), map_class (phase + 1) n,
    supplied_occurrence phase (n + 2), ?_, ?_⟩
  · rw [vertex_card, vertex_card]
    omega
  · exact phaseClosed_reconstruct 5 (caps 5 (by omega)) (Equiv.refl _) phase n

/-- The second recognition and both smaller geometric classes are derived. -/
theorem successive_supply (phase : Fin 5) (n : ℕ) :
    Nonempty {S : SlabOf (map 5 (by omega) phase ((n + 2) + 2))
      (phasedTube 5 phase ((n + 2) + 2)) (leftCapSide 5) // S.RotationCompatible} ∧
      Nonempty {S : SlabOf (map 5 (by omega) (phase + 1) (n + 2))
        (phasedTube 5 (phase + 1) (n + 2)) (leftCapSide 5) // S.RotationCompatible} ∧
      BridgelessSphericalCubicMapData (map 5 (by omega) (phase + 1) (n + 2)) ∧
      BridgelessSphericalCubicMapData (map 5 (by omega) ((phase + 1) + 1) n) ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 n).V) <
        Fintype.card (CapVertex 5 ⊕ (tube 5 (n + 2)).V) ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 (n + 2)).V) <
        Fintype.card (CapVertex 5 ⊕ (tube 5 ((n + 2) + 2)).V) := by
  obtain ⟨hm, hf, hsm, hso⟩ := two_steps phase n
  exact ⟨supplied_occurrence phase ((n + 2) + 2),
    supplied_occurrence (phase + 1) (n + 2), hm, hf, hsm, hso⟩

/-- The common intermediate colouring joins the two actual map operations. -/
theorem successive_reconstruction (phase : Fin 5) (n : ℕ)
    (c : (map 5 (by omega) ((phase + 1) + 1) n).EdgeColoring Color)
    (hc : (map 5 (by omega) ((phase + 1) + 1) n).IsTaitEdgeColoring c) :
    ∃ middle : (map 5 (by omega) (phase + 1) (n + 2)).EdgeColoring Color,
      ∃ old : (map 5 (by omega) phase ((n + 2) + 2)).EdgeColoring Color,
      (map 5 (by omega) (phase + 1) (n + 2)).IsTaitEdgeColoring middle ∧
      (map 5 (by omega) phase ((n + 2) + 2)).IsTaitEdgeColoring old ∧
      (∀ d, middle ((map 5 (by omega) (phase + 1) (n + 2)).edgeOf
          (composeDartEquiv (.inl d))) =
        c ((map 5 (by omega) ((phase + 1) + 1) n).edgeOf
          (composeDartEquiv (.inl d)))) ∧
      (∀ d, old ((map 5 (by omega) phase ((n + 2) + 2)).edgeOf
          (composeDartEquiv (.inl d))) =
        middle ((map 5 (by omega) (phase + 1) (n + 2)).edgeOf
          (composeDartEquiv (.inl d)))) :=
  phaseClosed_reconstruct_twice 5 (caps 5 (by omega)) (Equiv.refl _) phase n c hc

abbrev State := Fin 5 × ℕ

/-- The size is the actual number of vertices in the even-height member. -/
def stateSize (s : State) : ℕ := 20 + 20 * s.2

theorem stateSize_eq_vertices (s : State) :
    stateSize s = Fintype.card (CapVertex 5 ⊕ (tube 5 (2 * s.2)).V) := by
  rw [vertex_card]
  unfold stateSize
  ring

def Step (next previous : State) : Prop :=
  ∃ p r, previous = (p, r + 1) ∧ next = (p + 1, r)

theorem step_smaller {next previous : State} (h : Step next previous) :
    stateSize next < stateSize previous := by
  rcases h with ⟨p, r, rfl, rfl⟩
  simp only [stateSize]
  omega

/-- Repeated shortening terminates by the actual vertex count. -/
theorem step_wellFounded : WellFounded Step :=
  Subrelation.wf (fun h => step_smaller h) (measure stateSize).wf

/-- Native base, geometry and reconstruction close the scoped family. -/
theorem closed_family_coverage (phase : Fin 5) (r : ℕ) :
    BridgelessSphericalCubicMapData (map 5 (by omega) phase (2 * r)) ∧
      RotationSystemTaitColorable (map 5 (by omega) phase (2 * r)) ∧
      Nonempty {S : SlabOf (map 5 (by omega) phase (2 * r))
        (phasedTube 5 phase (2 * r)) (leftCapSide 5) // S.RotationCompatible} ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 (2 * r)).V) = 20 + 20 * r := by
  obtain ⟨hclass, hcolour, hcard⟩ := even_family phase r
  exact ⟨hclass, hcolour, supplied_occurrence phase (2 * r), hcard⟩

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
