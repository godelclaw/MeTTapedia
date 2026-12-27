import MettapediaFourColor.LocalPortFloodEitherEnd

/-!
# Only the two immediate flanks of the first pentagon matter
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


def PivotProfile {n : ℕ} (u : Index n → ℕ) :=
  ∃ k : ℕ, ∃ _ : NeZero k, ∃ L : Layout n k,
    L.Ordered ∧ PinsFirst L ∧ ∀ i, u i = L.width i + 4

theorem pivot_six (u : Index 1 → ℕ)
    (center : u 0 = 5) (right : u 1 = 6) (left : u 5 = 6)
    (low : ∀ i, u i = 5 ∨ u i = 6) : PivotProfile u := by
  rcases low 2 with a|a <;> rcases low 3 with b|b <;> rcases low 4 with c|c
  · refine ⟨8,inferInstance,rim565556,order565556,pins565556,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨9,inferInstance,rim565566,order565566,pins565566,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨9,inferInstance,rim565656,order565656,pins565656,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,rim565666,order565666,pins565666,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨9,inferInstance,rim566556,order566556,pins566556,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,Partition.Rim566566.shell,Partition.Rim566566.order,
      pins_first_split,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,rim566656,order566656,pins566656,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨11,inferInstance,hex,hex_order,pins_first_hex,?_⟩
    intro i
    fin_cases i <;> assumption

end Flood

end
end FourColor.Augment.Local.Port.Height
