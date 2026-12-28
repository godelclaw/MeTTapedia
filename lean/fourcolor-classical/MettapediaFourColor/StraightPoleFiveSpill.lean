import MettapediaFourColor.StraightPoleShortFees
import MettapediaFourColor.LocalPortTernaryFiveRim
import MettapediaFourColor.StraightPoleSevenPrices

/-!
# Three shapes at the boundary of a large triangle
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

open Window
abbrev shaped (g : Index 2 → ℕ) (f : Fin 7 → ℕ) :=
  ∃ j : Index 2, ∀ i, f i = 0 ∨ g (j+i) = f i

abbrev spill (g : Index 2 → ℕ) :=
  shaped g rim55565 ∨
    shaped g rim56555 ∨
    shaped g rim55665 ∨
    shaped g rim56655 ∨
    shaped g rim55655

set_option maxRecDepth 32768 in
theorem fee_test : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ := ![degreeTag a,degreeTag b,degreeTag c,degreeTag d,degreeTag e,degreeTag f,7]
    ¬ quadSeven g →
      (tops g = 2 → sevenBill g ≤ 188 ∧ (AdjacentTops g → sevenBill g ≤ 175 ∨ spill g)) ∧
      (tops g = 3 → sevenBill g ≤ 152) ∧ (tops g = 4 → sevenBill g ≤ 124) ∧
      (5 ≤ tops g → sevenBill g ≤ 88) := by
  decide +kernel

include geo in
theorem shape_window (d : G.Dart) (num : G.degree d.fst = 7)
    (f : Fin 7 → ℕ) (ok : Works (n := 2) f) (entries : ∀ i, f i = 0 ∨ f i = 5 ∨ f i = 6)
    (hit : shaped (rowTier R d) f) : HasWindow R := by
  obtain ⟨j,p⟩ := hit
  apply rotate_window geo d num f ok j
  intro i
  have t := tier_of (geo.minimum_degree (places R d (j+i)))
  rcases p i with z|e
  · exact .inl z
  rcases entries i with z|z|z
  · exact .inl z
  · right
    rw [z]
    exact t.1.mp (e.trans z)
  · right
    rw [z]
    exact t.2.1.mp (e.trans z)

include geo in
theorem spill_window (d : G.Dart) (num : G.degree d.fst = 7)
    (hit : spill (rowTier R d)) : HasWindow R := by
  rcases hit with a|a|a|a|a
  · exact shape_window geo d num _ rim55565_works (by decide +kernel) a
  · exact shape_window geo d num _ rim56555_works (by decide +kernel) a
  · exact shape_window geo d num _ rim55665_works (by decide +kernel) a
  · exact shape_window geo d num _ rim56655_works (by decide +kernel) a
  · exact shape_window geo d num _ rim55655_works (by decide +kernel) a

end Balance

end
end FourColor.Augment.Local.Straight.Surround
