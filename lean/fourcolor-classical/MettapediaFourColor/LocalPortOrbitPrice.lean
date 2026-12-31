import MettapediaFourColor.LocalPortOneWay

/-!
# Pricing complete switch orbits

A pairing of turns can depend on the whole exterior colouring. Give
each observed word a price in each of the three splits. If every legal
orbit in a split pays for itself, so does its entire population. The
three totals use the same mass, even when their pairings disagree.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {k : ℕ} [NeZero k] {b : Measure k} {a : Ink}
  {m : Fin k → Fin k} {t : Fin k → F2} {X : Set (Word k)} {cost : Word k → ℤ}

/-- Rooting at zero avoids counting a change and its complement twice. -/
def choices (m : Fin k → Fin k) : Finset (Fin k → F2) :=
  Finset.univ.filter fun t => t 0 = 0 ∧ Selects m t

theorem positive_choices (m : Fin k → Fin k) : 0 < (choices m).card := by
  apply Finset.card_pos.mpr
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,?_⟩⟩
  intro i
  simp [changes]

def live (X : Set (Word k)) (w : Word k) (a : Ink) (m : Fin k → Fin k) :=
  Diagram w a m ∧ ∀ t ∈ choices m, paint w a t ∈ X

def splits := Finset.univ.erase (0 : Ink)

/-- The three prices together fit under the proposed bound. Pairings
giving an immediate exit from X need no inequality. -/
structure OrbitPrice (X : Set (Word k)) (cost : Word k → ℤ) where
  price : Ink → Word k → ℤ
  budget : ∀ w ∈ X, ∑ a ∈ splits, price a w ≤ cost w
  orbit : ∀ w ∈ X, ∀ a ≠ 0, ∀ m, live X w a m →
    0 ≤ ∑ t ∈ choices m, price a (paint w a t)

theorem reindex_mask (b : Measure k) (nz : a ≠ 0) (yes : Selects m t)
    (price : Word k → ℤ) :
    (∑ w, (b.part a w m : ℤ) * price (paint w a t)) =
      ∑ w, (b.part a w m : ℤ) * price w := by
  refine Finset.sum_bij' (fun w _ => paint w a t) (fun w _ => paint w a t)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => twice _ _ _) (fun _ _ => twice _ _ _) ?_
  intro w _
  rw [← b.equal nz yes w]

theorem sum_choices (b : Measure k) (nz : a ≠ 0) (m : Fin k → Fin k)
    (price : Word k → ℤ) :
    (∑ w, (b.part a w m : ℤ) * ∑ t ∈ choices m, price (paint w a t)) =
      ((choices m).card : ℤ) * ∑ w, (b.part a w m : ℤ) * price w := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _t ∈ choices m, ∑ w, (b.part a w m : ℤ) * price w :=
      Finset.sum_congr rfl fun _ ht => reindex_mask b nz (Finset.mem_filter.mp ht).2.2 price
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

def Inside (b : Measure k) (X : Set (Word k)) := ∀ w, 0 < b.mass w → w ∈ X

theorem OrbitPrice.part_nonneg (law : OrbitPrice X cost) (sub : b.Inside X)
    (nz : a ≠ 0) (m : Fin k → Fin k) :
    0 ≤ ∑ w, (b.part a w m : ℤ) * law.price a w := by
  have pos : 0 < ((choices m).card : ℤ) := by exact_mod_cast positive_choices m
  apply nonneg_of_mul_nonneg_right _ pos
  rw [← sum_choices b nz]
  apply Finset.sum_nonneg
  intro w _
  by_cases h : 0 < b.part a w m
  · apply mul_nonneg (by positivity)
    apply law.orbit w (sub w (positive_mass h)) a nz m
    exact ⟨b.supports h, fun t ht => sub _ (transfer h nz (Finset.mem_filter.mp ht).2.2)⟩
  · rw [Nat.eq_zero_of_le_zero (le_of_not_gt h)]
    simp

theorem OrbitPrice.split_nonneg (law : OrbitPrice X cost) (sub : b.Inside X)
    (nz : a ≠ 0) : 0 ≤ ∑ w, (b.mass w : ℤ) * law.price a w := by
  simp_rw [← b.total _ a, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun m _ => law.part_nonneg sub nz m

theorem OrbitPrice.nonneg (law : OrbitPrice X cost) (sub : b.Inside X) :
    0 ≤ ∑ w, (b.mass w : ℤ) * cost w := by
  have paid := Finset.sum_nonneg (s := splits)
    (fun a ha => law.split_nonneg sub (Finset.mem_erase.mp ha).1)
  rw [Finset.sum_comm] at paid
  apply paid.trans
  apply Finset.sum_le_sum
  intro w _
  rw [← Finset.mul_sum]
  by_cases h : 0 < b.mass w
  · exact mul_le_mul_of_nonneg_left (law.budget w (sub w h)) (by positivity)
  · simp [Nat.eq_zero_of_le_zero (le_of_not_gt h)]

end
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure
