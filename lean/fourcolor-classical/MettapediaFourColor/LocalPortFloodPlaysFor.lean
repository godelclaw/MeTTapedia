import MettapediaFourColor.LocalPortFloodTwoPlays

/-!
# A choice of anchors for any hexagon next to an isolated pentagon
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


def PlaysFor (a : Index 1 → ℕ) :=
  ∃ k : ℕ, ∃ _ : NeZero k, ∃ L : Layout 1 k, L.Ordered ∧ TwoPlays L ∧ ∀ i, a i = L.width i + 4

theorem plays_for (a : Index 1 → ℕ) (five : a 0 = 5)
    (low : ∀ i, a i = 5 ∨ a i = 6)
    (apart : ∀ i j, Near i j → a i = 5 → a j = 6) : PlaysFor a := by
  have one := apart 0 1 (by unfold Near; decide) five
  have last := apart 0 5 (by unfold Near; decide) five
  rcases low 3 with s|s
  · have l := apart 3 2 (by unfold Near; decide) s
    have r := apart 3 4 (by unfold Near; decide) s
    refine ⟨10,inferInstance,Partition.Rim566566.shell,Partition.Rim566566.order,two566566,?_⟩
    intro i
    fin_cases i <;> assumption
  rcases low 2 with l|l <;> rcases low 4 with r|r
  · refine ⟨9,inferInstance,rim565656,order565656,two565656,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,rim565666,order565666,two565666,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,rim566656,order566656,two566656,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨11,inferInstance,hex,hex_order,two566666,?_⟩
    intro i
    fin_cases i <;> assumption

end Flood

end
end FourColor.Augment.Local.Port.Height
