import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceAxis

/-!
# The first price change forces three groups on every side

An unusually small side would exhaust enough of the area budget to
force an odd total count. A change of price on another direction
then exceeds the remaining budget.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

variable [Fintype I]

structure Budget (d : I → Axis) : Prop where
  size : Fintype.card I = 6
  labels : (∑ i, (d i).count) ≤ 39
  area : (∑ i, (d i).area) ≤ 1024
  focus : ∀ i, (∑ j, (d j).area) + 2 * max ((d i).rows true).area ((d i).rows false).area ≤
    1024 + (d i).area
  price : (∑ i, (d i).price) ≤ 4288
  tilt : ∀ i, (∑ j, (d j).price) + (d i).high ≤ 4288 + (d i).price

namespace Budget

variable {d : I → Axis} (h : Budget d)
include h

theorem units :
    (∑ i, (d i).low) + 1824 = (∑ i, (d i).area) + 22 * ∑ i, (d i).count := by
  have e (i : I) (_ : i ∈ (univ : Finset I)) :
      (d i).low + 304 = (d i).area + 22*(d i).count :=
    Nat.sub_add_cancel (d i).floor
  have g := sum_congr rfl e
  rw [sum_add_distrib,sum_const,card_univ,h.size,smul_eq_mul,sum_add_distrib,← mul_sum] at g
  exact g

theorem limited (i : I) : (∑ j, (d j).low) + (d i).changed ≤ 58 + (d i).low := by
  have := h.units
  have := h.labels
  have := h.focus i
  have := h.area
  have := (d i).floor
  have := (d i).comparison
  unfold Axis.changed Axis.low at *
  omega

theorem three (i : I) (b : Bool) : 3 ≤ ((d i).rows b).n := by
  by_contra! e
  have le : (d i).low ≤ ∑ j, (d j).low :=
    single_le_sum (f := fun j => (d j).low) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have f := h.limited i
  obtain ⟨a,c,g⟩ := (d i).few (by omega) b e
  have t := h.units
  have v := h.labels
  have w := h.area
  have odd : (∑ j, (d j).count) = 39 := by omega
  have exists_ne : ∃ j, ((d j).rows true).n ≠ ((d j).rows false).n := by
    by_contra! all
    have q (j : I) (_ : j ∈ (univ : Finset I)) :
        (d j).count = 2 * ((d j).rows false).n := by rw [Axis.count,all,two_mul]
    have r := sum_congr rfl q
    rw [← mul_sum] at r
    omega
  obtain ⟨j,hj⟩ := exists_ne
  have ne : i ≠ j := by rintro rfl; exact hj (a.trans c.symm)
  have o := (d j).uneven hj
  have u := h.limited j
  have both : (d i).low + (d j).low ≤ ∑ k, (d k).low := by
    have q := sum_le_sum_of_subset (f := fun k => (d k).low) (subset_univ ({i,j} : Finset I))
    simpa [ne] using q
  omega

theorem minimum (i : I) : 6 ≤ (d i).count := by
  have := h.three i true
  have := h.three i false
  unfold Axis.count
  omega

theorem slack : (∑ i, (d i).extra) ≤ 3 := by
  have q (i : I) (_ : i ∈ (univ : Finset I)) : (d i).extra + 6 = (d i).count :=
    Nat.sub_add_cancel (h.minimum i)
  have r := sum_congr rfl q
  rw [sum_add_distrib,sum_const,card_univ,h.size,smul_eq_mul] at r
  have := h.labels
  omega

theorem atMost (i : I) : (d i).extra ≤ 3 := by
  have e : (d i).extra ≤ ∑ j, (d j).extra :=
    single_le_sum (f := fun j => (d j).extra) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact e.trans h.slack

end Budget

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
