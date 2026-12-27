import MettapediaFourColor.LocalPortFloodMirrorFlank

/-!
# Two directions of approach to a seam pentagon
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



def FlankProfile (a : Index 1 → ℕ) (r : Index 1) :=
  ∃ k : ℕ, ∃ _ : NeZero k, ∃ L : Layout 1 k, ∃ A, L.Ordered ∧
    FlankTest L A r ∧ Accepts L A ∧ ∀ i, a i = L.width i + 4

theorem flank_profile (a : Index 1 → ℕ) (r : Index 1) (near : Near 0 r)
    (start : a 0 = 5) (right : a 1 = 6) (left : a 5 = 6)
    (off : ∀ i : Index 1, i = r + 3 → a i = 6)
    (sep : ∀ i j, Near i j → a i = 5 → a j = 6)
    (low : ∀ i, a i = 5 ∨ a i = 6) : FlankProfile a r := by
  have pos : r = 1 ∨ r = 5 :=
    (show ∀ j : Index 1, Near 0 j → j = 1 ∨ j = 5 by unfold Near; decide) _ near
  rcases pos with rfl|rfl
  · have far := off 4 rfl
    rcases low 2 with m|m
    · have h := sep 2 3 (by unfold Near; decide) m
      refine ⟨10,inferInstance,rim565666,_,order565666,flank565666,playSide565666,?_⟩
      intro i
      fin_cases i <;> assumption
    rcases low 3 with n|n
    · refine ⟨10,inferInstance,Partition.Rim566566.shell,_,Partition.Rim566566.order,
        flank566566,playSide566566,?_⟩
      intro i
      fin_cases i <;> assumption
    refine ⟨11,inferInstance,hex,_,hex_order,flank566666,playSide566666,?_⟩
    intro i
    fin_cases i <;> assumption
  have far := off 2 rfl
  rcases low 4 with m|m
  · have h := sep 4 3 (by unfold Near; decide) m
    have t : Mirror rim565666 rim566656 := by unfold Mirror Layout.Joined; decide +kernel
    have u : Mirror rim566656 rim565666 := by unfold Mirror Layout.Joined; decide +kernel
    refine ⟨10,inferInstance,rim566656,_,order566656,flank565666.mirror t u,
      u.accepts playSide565666,?_⟩
    intro i
    fin_cases i <;> assumption
  rcases low 3 with n|n
  · have t : Mirror Partition.Rim566566.shell Partition.Rim566566.shell := by
      unfold Mirror Layout.Joined
      decide +kernel
    refine ⟨10,inferInstance,Partition.Rim566566.shell,_,Partition.Rim566566.order,
      flank566566.mirror t t,t.accepts playSide566566,?_⟩
    intro i
    fin_cases i <;> assumption
  have t : Mirror hex hex := by unfold Mirror Layout.Joined; decide +kernel
  refine ⟨11,inferInstance,hex,_,hex_order,flank566666.mirror t t,t.accepts playSide566666,?_⟩
  intro i
  fin_cases i <;> assumption

end Flood

end
end FourColor.Augment.Local.Port.Height
