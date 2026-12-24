import MettapediaFourColor.LocalPortTileCount

/-!
# No high vertex on a long inexpensive rim

Two adjacent non-fives would give two overlaps. A high petal
would then have fives on both sides and incur two further fees.
Neither fee can be assigned to a marked edge, since that would
produce an overlap in a tiling with a two-vertex tile.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Tile
variable {n : ℕ} {p t w : Index n → ℕ}

theorem step (i : Index n) : i ≠ i + 1 := by
  intro e
  have h := add_left_cancel ((add_zero i).trans e)
  exact zero_ne_one h

theorem different (i : Index n) : i - 1 ≠ i + 1 := by
  intro e
  have h := (sub_add_cancel i 1).symm.trans (congrArg (· + 1) e)
  rw [add_assoc] at h
  have eq := congrArg Fin.val (add_left_cancel ((add_zero i).trans h))
  have small : 1 < n + 5 := by omega
  rw [Fin.val_zero,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (by omega)] at eq
  omega

variable {m : ℕ} (b : Tiling p t w) (big : Tight p w m)
include b big

theorem separate (i : Index n) (h : p i ≠ 5) : p (i + 1) = 5 := by
  by_contra g
  have pair := unique b big i (i + 1) (step i)
  simp only [mult,add_sub_cancel_right,c,h,g,↓reduceIte] at pair
  omega

theorem flanks (i : Index n) (h : p i ≠ 5) : p (i - 1) = 5 ∧ p (i + 1) = 5 := by
  refine ⟨?_,separate b big i h⟩
  by_contra ne
  exact h (by simpa only [sub_add_cancel] using separate b big (i - 1) ne)

theorem clear (i : Index n) (byMark : p (i - 1) ≠ 5 ∨ p (i + 1) ≠ 5) :
    t (i - 1) + t i = 0 := by
  by_contra h
  have two : 2 ≤ mult p t i := by
    rcases byMark with h|h <;> simp only [mult,c,h,↓reduceIte] <;> omega
  have z := (overlap b big i two).2
  simp [z] at h

theorem six (i : Index n) (h : p i ≠ 5) : p i = 6 := by
  by_contra ne
  have high : 7 ≤ p i := by have := b.low i; omega
  obtain ⟨a,d⟩ := flanks b big i h
  have ha : 1 ≤ left t w (i - 1) := by
    rw [left,clear b big _ (.inr (by rwa [sub_add_cancel])),Nat.sub_zero]
    exact b.high _ a (.inr (by rwa [sub_add_cancel]))
  have hd : 1 ≤ left t w (i + 1) := by
    rw [left,clear b big _ (.inl (by rwa [add_sub_cancel_right])),Nat.sub_zero]
    exact b.high _ d (.inl (by rwa [add_sub_cancel_right]))
  have total : (∑ k ∈ ({i - 1,i + 1} : Finset _), left t w k) ≤ 1 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (tight b big).2.1
  rw [Finset.sum_pair (different i)] at total
  omega

theorem singleton (i : Index n) (h : 2 ≤ mult p t i) :
    p i = 5 ∧ p (i - 1) = 6 ∧ p (i + 1) = 6 := by
  have ht := (overlap b big i h).2
  by_cases five : p i = 5
  · have a : p (i - 1) ≠ 5 := by
      intro e
      simp only [mult,c,ht,e,five,↓reduceIte] at h
      split at h <;> omega
    have d : p (i + 1) ≠ 5 := by
      intro e
      simp only [mult,c,ht,e,five,↓reduceIte] at h
      split at h <;> omega
    exact ⟨five,six b big _ a,six b big _ d⟩
  obtain ⟨a,d⟩ := flanks b big i five
  simp [mult,c,ht,a,d,five] at h

end Tile
end
end FourColor.Augment.Local.Port.Wheel
