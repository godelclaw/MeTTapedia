import MettapediaFourColor.StraightBranchReliefHigh

/-!
# Only sixes and sevens can still carry positive curvature
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Relief
open Wide Port.Height.Flood

def smallExcess (R : Data G) (h : W) : ℤ :=
  if G.degree h = 7 then charge R h - 10 else 0

def leftOver (R : Data G) :=
  (∑ h ∈ sixes G, charge R h) + ∑ h ∈ LargeFaces G, smallExcess R h

def longRims (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ h ∈ LargeFaces G, (G.degree h - 12)

def sevens (G : SimpleGraph W) [G.LocallyFinite] :=
  (LargeFaces G).filter fun h => G.degree h = 7

def meet (G : SimpleGraph W) [G.LocallyFinite] :=
  Wide.contacts G + ∑ h ∈ sevens G, (atFives G h).card

include geo
omit [Fintype W] in
theorem empty (dp : G.degree p = 5) : charge R p = 0 := by
  have off (h) : ¬Passage R h p := fun s => (surround geo s).2.1 dp
  have none (h) : ¬Passage R p h := by intro s; have := s.1; omega
  simp [charge, receiptAt, invoiceAt, dp, off, none]

theorem split_total :
    (∑ h, charge R h) =
      (∑ h ∈ sixes G, charge R h) + ∑ h ∈ LargeFaces G, charge R h := by
  rw [sixes, LargeFaces, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases dh : 7 ≤ G.degree h
  · simp [dh, show G.degree h ≠ 6 by omega]
  by_cases six : G.degree h = 6
  · simp [six]
  have := geo.minimum_degree h
  simp [empty geo (show G.degree h = 5 by omega)]

theorem upper :
    leftOver R + 10 * ((sevens G).card : ℤ) ≤ 5 * (meet G : ℤ) := by
  have small := Finset.sum_le_sum (s := sixes G) fun h m =>
    five_each (h := h) geo (by have := (Finset.mem_filter.mp m).2; omega)
  have mid := Finset.sum_le_sum (s := sevens G) fun h m =>
    five_each (h := h) geo (by have := (Finset.mem_filter.mp m).2; omega)
  have eq : ∑ h ∈ LargeFaces G, smallExcess R h =
      ∑ h ∈ sevens G, (charge R h - 10) := by rw [sevens, Finset.sum_filter]; rfl
  rw [leftOver, eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, meet,
    Wide.contacts, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  rw [← Finset.mul_sum] at small mid
  omega

variable (no : ¬Supplies R)
include no
omit [Fintype W] in
theorem threshold [Finite W] (dh : 7 ≤ G.degree h) :
    charge R h + 60 + 5 * ((G.degree h - 12 : ℕ) : ℤ) ≤
      10 * (G.degree h : ℤ) + smallExcess R h := by
  unfold smallExcess
  split
  · omega
  have := large (h := h) geo no (by omega)
  omega

variable (shut : ¬ HasWindow R)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
include shut euler

theorem forced : 120 + 5 * (longRims G : ℤ) ≤ leftOver R := by
  have dirs : (Directions G).card = ∑ h ∈ LargeFaces G, G.degree h := by
    rw [Directions, Finset.card_sigma]
    exact Finset.sum_congr rfl fun h _ => card_neighborFinset_eq_degree G h
  have bal := euler
  rw [dirs] at bal
  have largeSum := Finset.sum_le_sum (s := LargeFaces G) fun h e =>
    threshold (h := h) geo no (Finset.mem_filter.mp e).2
  simp only [Finset.sum_add_distrib] at largeSum
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum] at largeSum
  have low := supply geo shut
  rw [split_total geo] at low
  unfold leftOver longRims
  omega

theorem necessary :
    24 + 2 * (sevens G).card + longRims G ≤ meet G := by
  have u := upper geo
  have l := forced geo no shut
  omega

omit no shut in
theorem find (few : meet G < 24 + 2 * (sevens G).card + longRims G) :
    HasWindow R ∨ Supplies R := by
  by_contra! h
  exact (not_le_of_gt few) (necessary geo h.2 h.1 euler)

end Relief

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
