import Mettapedia.GraphTheory.FourColor.CappedCorridorFaceClassification
import Mettapedia.GraphTheory.FourColor.CappedCorridorRawCut

/-!
# Facial recognition before and after literal shortening

The complete left-cap cut, cubic rotation and all short facial orbits are
derived from the constructor. The geometric recognizer therefore supplies
an actual row, its complete ordered input and its rotation law at every
height and attachment phase. The same inputs are derived afresh after each
of the two literal local deletions.

The internal hexagonal cursor depth needed to recognize an entire tube
from successive facial observations is a separate obligation.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open ZigzagRing TubeSlab ThreeStepCutRow SerialTwoRowDeletion
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

/-- A geometrically recognized row with no caller-supplied facial guard. -/
def facialRow (phase : Fin 5) (n : ℕ) :
    ZigzagSlab (map 5 (by omega) phase n) 5 (leftCapSide 5) :=
  (rawCut 5 (by omega) phase n).row
    (raw_cut_cubic_guard phase n) (map_short_faces phase n)

theorem facialRow_rotation (phase : Fin 5) (n : ℕ) :
    (facialRow phase n).RotationCompatible :=
  (rawCut 5 (by omega) phase n).row_rotation
    (raw_cut_cubic_guard phase n) (map_short_faces phase n)

/-- Recognition preserves the entire original ordered left-cap boundary. -/
theorem facialRow_input (phase : Fin 5) (n : ℕ) :
    (facialRow phase n).inEquiv = (rawCut 5 (by omega) phase n).order :=
  (rawCut 5 (by omega) phase n).row_input
    (raw_cut_cubic_guard phase n) (map_short_faces phase n)

/-- Local strict descent and fresh facial recognition concern the same map. -/
theorem facial_row_after_deletion (phase : Fin 5) (n : ℕ) :
    Nonempty (RetainedStars (map 5 (by omega) phase (n + 2))
      (map 5 (by omega) (phase + 1) n)) ∧
      BridgelessSphericalCubicMapData (map 5 (by omega) (phase + 1) n) ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 n).V) <
        Fintype.card (CapVertex 5 ⊕ (tube 5 (n + 2)).V) ∧
      (facialRow (phase + 1) n).RotationCompatible ∧
      (facialRow (phase + 1) n).inEquiv =
        (rawCut 5 (by omega) (phase + 1) n).order := by
  obtain ⟨hlocal, hclass, hsize, _⟩ := local_reduction phase n
  exact ⟨hlocal, hclass, hsize,
    facialRow_rotation (phase + 1) n, facialRow_input (phase + 1) n⟩

/-- Both fresh recognized rows are supplied without a colouring input. -/
theorem successive_facial_rows (phase : Fin 5) (n : ℕ) :
    (facialRow phase ((n + 2) + 2)).RotationCompatible ∧
      (facialRow (phase + 1) (n + 2)).RotationCompatible ∧
      (facialRow ((phase + 1) + 1) n).RotationCompatible :=
  ⟨facialRow_rotation phase ((n + 2) + 2),
    facialRow_rotation (phase + 1) (n + 2),
    facialRow_rotation ((phase + 1) + 1) n⟩

/-- The closed even-height branch now consumes actual facial recognition.
The colouring proof uses the previously established universal lift. -/
theorem facial_family_coverage (phase : Fin 5) (r : ℕ) :
    BridgelessSphericalCubicMapData (map 5 (by omega) phase (2 * r)) ∧
      RotationSystemTaitColorable (map 5 (by omega) phase (2 * r)) ∧
      (∀ d : (map 5 (by omega) phase (2 * r)).D,
        ((map 5 (by omega) phase (2 * r)).faceOrbit d).card = 5 ∨
        ((map 5 (by omega) phase (2 * r)).faceOrbit d).card = 6) ∧
      (facialRow phase (2 * r)).RotationCompatible ∧
      (facialRow phase (2 * r)).inEquiv =
        (rawCut 5 (by omega) phase (2 * r)).order := by
  obtain ⟨hclass, hcolour, _, _⟩ := closed_family_coverage phase r
  exact ⟨hclass, hcolour, map_short_faces phase (2 * r),
    facialRow_rotation phase (2 * r), facialRow_input phase (2 * r)⟩

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
