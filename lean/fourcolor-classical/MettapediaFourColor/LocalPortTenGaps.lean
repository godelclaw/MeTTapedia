import MettapediaFourColor.LocalPortTileShort

/-!
# Ten petals with three sixes

At most one marked edge can cost two units. In the three gaps,
a five between two fives must meet that edge. Thus, ignoring
orientation, the gap lengths sum to seven and are 1,2,4 or 2,2,3.
After a cyclic shift a single 5,6 is followed by pairs and sixes.
-/
namespace FourColor.Augment.Local.Port.Wheel.Tile
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def leftGap : Index 5 → ℕ := ![1,2,1,1,2,1,1,1,1,2]
def rightGap : Index 5 → ℕ := ![1,2,1,1,1,1,2,1,1,2]
def endGap : Index 5 → ℕ := ![1,2,1,1,2,1,1,2,1,1]

theorem left_shape : Ribbon.Profile leftGap 13 := by
  refine ⟨⟨⟨?_,?_⟩,?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

theorem right_shape : Ribbon.Profile rightGap 13 := by
  refine ⟨⟨⟨?_,?_⟩,?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

theorem end_shape : Ribbon.Profile endGap 13 := by
  refine ⟨⟨⟨?_,?_⟩,?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

def Limited (p : Index 5 → ℕ) :=
  ∃ k, ∀ i, p i = 5 → p (i-1) = 5 → p (i+1) = 5 → i = k ∨ i-1 = k

theorem limited {p t w : Index 5 → ℕ} (b : Tiling p t w)
    (few : (∑ i, w i) ≤ 3) : Limited p := by
  have h : (∑ i, (t (i-1) + t i)) ≤ ∑ i, w i :=
    Finset.sum_le_sum fun i _ => b.pays i
  rw [Finset.sum_add_distrib,shift] at h
  have only : ∃ k, ∀ i, i ≠ k → t i = 0 := by
    by_cases empty : ∀ i, t i = 0
    · exact ⟨0,fun i _ => empty i⟩
    push Not at empty
    obtain ⟨k,ne⟩ := empty
    refine ⟨k,fun i diff => ?_⟩
    have le : t i + t k ≤ ∑ j, t j := by
      rw [← Finset.sum_pair (f := t) diff]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  obtain ⟨k,single⟩ := only
  refine ⟨k,?_⟩
  intro i f l r
  by_contra! no
  have := b.all i
  simp [mult,c,f,l,r,single i no.1,single _ no.2] at this

theorem ten_gaps {p : Index 5 → ℕ} (initial : p 0 = 6)
    (low : ∀ i, p i = 5 ∨ p i = 6) (three : (∑ i, c p i) = 3)
    (bound : Limited p) : Shows p leftGap ∨ Shows p rightGap ∨ Shows p endGap := by
  obtain ⟨x,y,rfl⟩ := identify initial low three
  exact (show ∀ x y : Index 5, Limited (labels x y) →
    Shows (labels x y) leftGap ∨ Shows (labels x y) rightGap ∨ Shows (labels x y) endGap by
      unfold Limited Shows
      decide +kernel) x y bound

end
end FourColor.Augment.Local.Port.Wheel.Tile
