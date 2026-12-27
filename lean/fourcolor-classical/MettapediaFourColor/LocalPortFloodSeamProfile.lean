import MettapediaFourColor.LocalPortFloodSewnPlay566665

/-!
# The four profiles around two consecutive pentagons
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


theorem play566565 : rim566565.Strategy ends566565 := by
  have f : SeamFlip rim566565 rim565665 := by unfold SeamFlip Layout.Joined; decide +kernel
  refine f.strategy ?_ play565665
  simp only [ends566565,ends565665,Set.mem_ofPred_eq]
  decide +kernel

/-- An exceptional neighbour at the common end of petals 5 and 0
is exactly at the anchor. -/
def CommonEnd {k : ℕ} [NeZero k] (L : Layout 1 k) :=
  ∀ j, L.Joined 0 j → L.Joined 5 j → j = 0

def SeamProfile (a : Index 1 → ℕ) :=
  ∃ k : ℕ, ∃ _ : NeZero k, ∃ L : Layout 1 k, L.Ordered ∧ FromZero L ∧
    CommonEnd L ∧ ∀ i, a i = L.width i + 4

theorem seam_profile (a : Index 1 → ℕ) (u : a 0 = 5) (v : a 5 = 5)
    (w : a 1 = 6) (z : a 4 = 6) (low : ∀ i, a i = 5 ∨ a i = 6) : SeamProfile a := by
  rcases low 2 with s|s <;> rcases low 3 with r|r
  · refine ⟨8,inferInstance,rim565565,order565565,anchor565565 play565565,?_,?_⟩
    · unfold CommonEnd Layout.Joined
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨9,inferInstance,rim565665,order565665,anchor565665 play565665,?_,?_⟩
    · unfold CommonEnd Layout.Joined
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨9,inferInstance,rim566565,order566565,anchor566565 play566565,?_,?_⟩
    · unfold CommonEnd Layout.Joined
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,rim566665,order566665,anchor566665 play566665,?_,?_⟩
    · unfold CommonEnd Layout.Joined
      decide +kernel
    intro i
    fin_cases i <;> assumption

end Flood

end
end FourColor.Augment.Local.Port.Height
