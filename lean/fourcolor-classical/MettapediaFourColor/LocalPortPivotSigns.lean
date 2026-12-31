import MettapediaFourColor.LocalPortPivotMass

/-!
# The five surviving patterns in actual colours

These names describe a necessary event somewhere in the class.
A single colouring in that class need not display the event.
Every pattern uses all four colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

noncomputable section
attribute [local instance] Classical.propDecidable
open Nine.Pivot

def Palette (a b c d : Ink) := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Pattern (w : Nine.Rim) :=
  ∃ a b c d, Palette a b c d ∧ (
    w = ![a,b,a,b,c,a,c,b,d] ∨
    w = ![a,b,a,b,c,a,c,d,b] ∨
    w = ![a,b,a,c,a,b,a,c,d] ∨
    w = ![a,b,a,c,d,a,d,b,d] ∨
    w = ![a,b,a,c,d,b,d,c,b])

theorem Pattern.matches {w : Nine.Rim} (h : Pattern w) :
    w 0 = w 2 ∧ w 4 = w 6 ∧ (w 5 = w 0 ∨ w 5 = w 1) := by
  obtain ⟨a,b,c,d,_,eq⟩ := h
  rcases eq with rfl|rfl|rfl|rfl|rfl <;> simp

private theorem rates {w : Nine.Rim} (neg : charge (relative w) < 0) :
    w 5 = (ask w).2 ∧ 0 < (ask w).1 := by
  have g := picked neg
  rw [charge,ite_eq_left g] at neg
  have n : 0 < (ask (relative w)).1 := by omega
  simp only [ask,rate,relative,ne_eq,add_left_inj] at g n ⊢
  split_ifs at * <;> exact ⟨add_right_cancel g,n⟩

theorem pattern {w : Nine.Rim} (proper : RimWord.Proper w)
    (neg : charge (relative w) < 0) : Pattern w := by
  have ab : w 0 ≠ w 1 := proper 0
  have va : w 8 ≠ w 0 := proper 8
  have tv : w 7 ≠ w 8 := proper 7
  have uv : w 6 ≠ w 7 := proper 6
  obtain ⟨eq,pos⟩ := rates neg
  unfold ask rate at eq pos
  split_ifs at eq pos <;> simp only [Nat.lt_irrefl] at pos
  · refine ⟨w 0,w 1,w 4,w 8,?_, .inl ?_⟩
    · unfold Palette; grind
    · funext i; fin_cases i <;> simp <;> grind
  · refine ⟨w 0,w 1,w 4,w 7,?_, .inr (.inl ?_)⟩
    · unfold Palette; grind
    · funext i; fin_cases i <;> simp <;> grind
  · refine ⟨w 0,w 1,w 3,w 8,?_, .inr (.inr (.inl ?_))⟩
    · unfold Palette; grind
    · funext i; fin_cases i <;> simp <;> grind
  · refine ⟨w 0,w 1,w 3,w 4,?_, .inr (.inr (.inr (.inl ?_)))⟩
    · unfold Palette; grind
    · funext i; fin_cases i <;> simp <;> grind
  · refine ⟨w 0,w 1,w 3,w 4,?_, .inr (.inr (.inr (.inr ?_)))⟩
    · unfold Palette; grind
    · funext i; fin_cases i <;> simp <;> grind

end
end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
