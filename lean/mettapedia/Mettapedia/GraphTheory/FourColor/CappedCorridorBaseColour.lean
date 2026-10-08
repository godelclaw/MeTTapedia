import Mettapedia.GraphTheory.FourColor.CappedCorridorConstruction

/-!
# A directly coloured base for capped five-wide corridors

Five cycle-edge colours on each cap and five internal corridor-edge colours
give compatible witnesses. Rotating the right cap supplies every attachment
phase. The uniform two-row law then colours every even additional height.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition OpenTangleClosedWitness
open SerialTangleSmallCutTransfer ZigzagRing Fin.NatCast
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

def leftCycle : Fin 5 → Color := ![red, blue, red, blue, purple]
def rightCycle : Fin 5 → Color := ![red, blue, red, purple, blue]
def baseInput := CycleCap.spokes 5 leftCycle
def baseA : Fin 5 → Color := ![red, red, red, blue, red]
def baseOutput := ZigzagRing.outWord 5 baseInput baseA

def baseCapsColour (phase : Fin 5) : CapDart 5 → Color
  | .inl (.inl (i, _)) => leftCycle i
  | .inl (.inr (i, _)) => rightCycle (i + phase)
  | .inr (.inl i) => baseInput i
  | .inr (.inr i) => CycleCap.spokes 5 rightCycle (i + phase)

theorem base_ring_valid : ZigzagRing.Valid 5 baseInput baseA := by
  constructor <;> decide +kernel

theorem base_right_word : CycleCap.spokes 5 rightCycle = baseOutput := by
  decide +kernel

theorem base_caps_valid (phase : Fin 5) :
    IsColor (caps 5 (by omega)) (baseCapsColour phase) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ (p : Fin 5) (i : CapInterior 5),
        baseCapsColour p (.inl ((caps 5 (by omega)).interiorAlpha i)) =
          baseCapsColour p (.inl i) := by decide +kernel
    exact h phase
  · have h : ∀ (p : Fin 5) (d e : CapDart 5),
        (caps 5 (by omega)).vertOf d = (caps 5 (by omega)).vertOf e →
          d ≠ e → baseCapsColour p d ≠ baseCapsColour p e := by decide +kernel
    exact h phase
  · have h : ∀ (p : Fin 5) (d : CapDart 5), baseCapsColour p d ≠ 0 := by decide +kernel
    exact h phase

attribute [local instance] Classical.propDecidable

/-- The actual twenty-vertex base is coloured at every cyclic attachment phase. -/
theorem base_colourable (phase : Fin 5) :
    RotationSystemTaitColorable (map 5 (by omega) phase 0) := by
  have ringColour : (tube 5 0).Accepts baseInput baseOutput := by
    change (ring 5).AcceptsBoundaryWords baseInput baseOutput
    exact ⟨coloringOf 5 baseInput baseA,
      coloringOf_isTait 5 _ _ base_ring_valid, rfl, rfl⟩
  obtain ⟨c, hc, hl, hr⟩ :=
    (phasedTube_accepts 5 phase 0 baseInput baseOutput).mpr ringColour
  obtain ⟨result, hresult, _⟩ := OpenTangleClosedWitness.glue
    (caps 5 (by omega)) (phasedTube 5 phase 0) (Equiv.refl _)
    (baseCapsColour phase) c (base_caps_valid phase) hc (by
      rintro (i | i)
      · exact (congrFun hl i).symm
      · change CycleCap.spokes 5 rightCycle (i + phase) = c (.inr (.inr i))
        rw [base_right_word]
        exact (congrFun hr i).symm)
  exact ⟨result, hresult⟩

/-- An unbounded closed family is coloured by the structural two-row law. -/
theorem even_height_colourable (phase : Fin 5) (r : ℕ) :
    RotationSystemTaitColorable (map 5 (by omega) phase (2 * r)) := by
  obtain ⟨c, hc⟩ := base_colourable (phase + (r : Fin 5))
  obtain ⟨result, hresult, _⟩ := phaseClosed_reconstruct_many 5 (caps 5 (by omega))
    (Equiv.refl _) phase 0 r c hc
  have coloured : RotationSystemTaitColorable
      (phaseClosed 5 (caps 5 (by omega)) (Equiv.refl _) phase (0 + 2 * r)) :=
    ⟨result, hresult⟩
  exact (congrArg (fun n : ℕ =>
    RotationSystemTaitColorable (map 5 (by omega) phase n)) (Nat.zero_add (2 * r))).mp coloured

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
