import MettapediaFourColor.StraightPoleLocalCover
import MettapediaFourColor.StraightPoleCentreColumn

/-!
# A common summation rule for overlapping sets of different types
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

open Centre (meets trim)
variable {I : Type} [Fintype I]

/-- At repeated centres, count the negative part at most once per layer. -/
def entry (G : SimpleGraph W) (u : W → ℤ) (s : Finset W) (r : Option W) (x : W) :=
  (if meets G s r x then max (u x) 0 else 0) +
  (if r = some x then min (u x) 0 else 0)

omit [Fintype W] [G.LocallyFinite] [Fintype I] in
theorem column {n : ℕ} (u : W → ℤ) (s : I → Finset W) (r : I → Option W)
    (t : Finset I) (x : W) (enough : 0 < u x →
      n ≤ (t.filter fun i => meets G (s i) (r i) x).card)
    (few : (t.filter fun i => r i = some x).card ≤ n) :
    (n : ℤ) * u x ≤ ∑ i ∈ t, entry G u (s i) (r i) x := by
  unfold entry
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  by_cases pos : 0 < u x
  · rw [max_eq_left pos.le,min_eq_right pos.le,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast enough pos) pos.le
  have neg := le_of_not_gt pos
  rw [max_eq_right neg,min_eq_left neg,mul_zero,zero_add]
  exact mul_le_mul_of_nonpos_right (by exact_mod_cast few) neg

theorem cover_sum (n : ℕ) (u : W → ℤ) (positive : ∀ x, 0 < u x → x ∈ LargeFaces G)
    (s : I → Finset W) (r : I → Option W) (b : I → ℕ)
    (cover : ∀ x ∈ LargeFaces G, n ≤ (Finset.univ.filter fun i => x ∈ s i).card)
    (expands : ∀ i x, x ∈ s i → meets G (s i) (r i) x)
    (row : ∀ i, ∑ x, entry G u (s i) (r i) x ≤ (b i : ℤ)) :
    (n : ℤ) * ∑ x, u x ≤ (∑ i, b i : ℕ) := by
  let hits (i : I) (x : W) := meets G (s i) (r i) x
  have same (i j : I) (a : W) (hi : r i = some a) (hj : r j = some a) (x : W) :
      hits i x → hits j x := by simp [hits,hi,hj,meets]
  have supply (x : W) (m : x ∈ LargeFaces G) :
      n ≤ (Finset.univ.filter fun i => hits i x).card := by
    refine (cover x m).trans (Finset.card_le_card ?_)
    intro i mi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,expands i x (Finset.mem_filter.mp mi).2⟩
  obtain ⟨T,full,few⟩ := trim n r (LargeFaces G) hits same supply
  have lo := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    column (G := G) u s r T x (fun p => full x (positive x p)) (few x)
  rw [← Finset.mul_sum,Finset.sum_comm] at lo
  apply (lo.trans (Finset.sum_le_sum (s := T) fun i _ => row i)).trans
  rw [← Nat.cast_sum]
  exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun _ _ _ => Nat.zero_le _)

end Balance

end
end FourColor.Augment.Local.Straight.Surround
