import MettapediaFourColor.LocalPortJunctionPayment
import MettapediaFourColor.LocalPortFloodDirectionCount
import MettapediaFourColor.LocalPortFloodPressure

/-!
# The cost of avoiding every junction

Count the same transfer once at each end. Euler leaves forty-eight
units outstanding. Every unused unit at a high vertex, and every
unit in excess of four sent by a pentagon, increases that total.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Height.Flood
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

def unpaid (R : Data G) : ℕ := ∑ p ∈ Fives G, (4 - sent R p)
def excess (R : Data G) : ℕ := ∑ p ∈ Fives G, (sent R p - 4)
def spare (R : Data G) : ℕ := ∑ h ∈ LargeFaces G, (4 * G.degree h - (24 + load R h))
def other (R : Data G) : Finset W := (Fives G).filter fun p => ¬Triangle R p

theorem conservation (R : Data G) :
    ∑ p ∈ Fives G, sent R p = ∑ h ∈ LargeFaces G, load R h := by
  have left : ∑ p ∈ Fives G, sent R p = ∑ p, sent R p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ off
    have d : five G p = false := by simpa [Fives, five] using off
    exact Finset.sum_eq_zero fun h _ => by simp [fee, none R h d, inactive R h d]
  have right : ∑ h ∈ LargeFaces G, load R h = ∑ h, load R h := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro h _ off
    have d : G.degree h < 7 := by simpa [LargeFaces] using off
    exact Finset.sum_eq_zero fun p _ => by
      simp only [fee]; split_ifs <;> omega
  have adj (h : W) : G.neighborFinset h = Finset.univ.filter (G.Adj h) := by ext; simp
  rw [left, right]
  simp only [sent, load, adj, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun p _ => by rw [adj_comm]

theorem limits (R : Data G) : unpaid R ≤ 4 * (other R).card := by
  have : unpaid R ≤ ∑ p ∈ Fives G, if ¬Triangle R p then 4 else 0 := by
    refine Finset.sum_le_sum fun p _ => ?_
    split
    · omega
    next t =>
      have := funding (p := p) (R := R) (by tauto)
      omega
  simpa only [← Finset.sum_filter, other, Finset.sum_const, smul_eq_mul, mul_comm] using this

variable (geo : WheelGeometricDomain.Data R)
  (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
include geo euler

theorem balance (quiet : ∀ h, ¬Opening R h) :
    unpaid R = 48 + spare R + excess R := by
  have dirs : (Directions G).card = ∑ h ∈ LargeFaces G, G.degree h := by
    rw [Directions, Finset.card_sigma]
    exact Finset.sum_congr rfl fun h _ => card_neighborFinset_eq_degree G h
  have a : ∑ p ∈ Fives G, ((4 - sent R p) + sent R p)
      = ∑ p ∈ Fives G, (4 + (sent R p - 4)) :=
    Finset.sum_congr rfl fun p _ => by omega
  have b : ∑ h ∈ LargeFaces G, ((4 * G.degree h - (24 + load R h)) + (24 + load R h))
      = ∑ h ∈ LargeFaces G, 4 * G.degree h := by
    refine Finset.sum_congr rfl fun h hh => Nat.sub_add_cancel ?_
    have := cap geo (Finset.mem_filter.mp hh).2 (quiet h)
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at a b
  rw [conservation R] at a
  unfold unpaid spare excess
  omega

theorem necessary (quiet : ∀ h, ¬Opening R h) :
    48 + spare R + excess R ≤ 4 * (other R).card := by
  rw [← balance geo euler quiet]
  exact limits R

omit euler in
/-- The extra cost of vertices of degree above nine can be read
from the degrees alone. This deduction uses no chart test. -/
theorem reserve :
    8 * (∑ h ∈ LargeFaces G, (G.degree h - 9)) ≤ 3 * spare R := by
  rw [spare, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  by_cases large : 9 ≤ G.degree h
  · have := wide_load geo large
    omega
  omega

theorem degree_bound (quiet : ∀ h, ¬Opening R h) :
    36 + 2 * (∑ h ∈ LargeFaces G, (G.degree h - 9)) ≤ 3 * (other R).card := by
  have := necessary geo euler quiet
  have := reserve (R := R) geo
  omega

theorem supply (few : (other R).card < 12) : ∃ h, Opening R h := by
  by_contra! quiet
  have := necessary geo euler quiet
  omega

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
