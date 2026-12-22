import MettapediaFourColor.LocalLadderRepair
import MettapediaFourColor.LocalDensity

/-! The trapped ladder state is deliberately far from a maximum cut. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem vertex_count :
    Fintype.card (V k) = (h k + 1) * (2 * m k) + 4 * (m k - 2) + 4 * (m k - 3) := by
  simp [V, Row, I, X, Y, Fintype.card_fin]
  omega

theorem start_not_peak (k : ℕ) : ¬ Peak (graph k) initial := by
  intro peak
  have density := Density.four_fifths (geometry k) peak
  have pairing := count (FourColor.Augment.Local.good (origin k).property)
  simp only [origin, root] at pairing
  rw [vertex_count] at pairing density
  have r := origin_rank k
  change rank (req (graph k) initial) = 4 * (m k - 2) at r
  rw [r] at pairing
  have := wide k
  have height : 13 ≤ h k + 1 := by unfold h; omega
  have rows := Nat.mul_le_mul_right (2 * m k) height
  omega

end
end FourColor.Augment.Local.Ladder
