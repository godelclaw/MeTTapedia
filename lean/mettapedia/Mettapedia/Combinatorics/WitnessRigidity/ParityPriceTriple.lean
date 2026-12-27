import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceSavings

/-!
# A sparse support for the final conflict check

Only the three cheapest regular directions are needed. Doubling the
last excess accounts for the fourth if present.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

theorem ordered (S : Finset I) (w : I → ℕ) (n : 3 ≤ S.card)
    (bound : (∑ i ∈ S, w i) ≤ 48) (small : S.card = 3 → (∑ i ∈ S, w i) ≤ 16) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      w i ≤ w j ∧ w j ≤ w k ∧ w i + w j + 2*w k ≤ 48 := by
  obtain ⟨i,hi,m⟩ := exists_min_image S w (card_pos.mp (by omega))
  have a := card_erase_of_mem hi
  obtain ⟨j,hj,p⟩ := exists_min_image (S.erase i) w (card_pos.mp (by omega))
  have b := card_erase_of_mem hj
  obtain ⟨k,hk,q⟩ := exists_min_image ((S.erase i).erase j) w (card_pos.mp (by omega))
  have l := (mem_erase.mp hj).2
  have t := (mem_erase.mp hk).2
  refine ⟨i,hi,j,l,k,(mem_erase.mp t).2,(mem_erase.mp hj).1.symm,
    (mem_erase.mp t).1.symm,(mem_erase.mp hk).1.symm,m j l,p k t,?_⟩
  have one := sum_erase_add S w hi
  have two := sum_erase_add (S.erase i) w hj
  have f := sum_le_sum (s := (S.erase i).erase j) q
  rw [sum_const,smul_eq_mul] at f
  rcases Nat.eq_or_lt_of_le n with h|h
  · have := small h.symm
    rw [b,a,h.symm] at f
    omega
  · have g := Nat.mul_le_mul_right (w k) (show 2 ≤ ((S.erase i).erase j).card by omega)
    omega

variable [Fintype I]

namespace Budget

variable {d : I → Axis} (h : Budget d)
include h

theorem narrow (n : (stable d).card = 3) : (∑ j, (d j).excess) ≤ 16 := by
  have rate (j : I) : 752 + (d j).excess ≤ (d j).price + 104*(d j).extra := by
    by_cases v : (d j).regular
    · have e := (h.zero j).mpr v
      have := (d j).ordinary (h.three j) (h.atMost j)
      omega
    have := h.number j
    rw [ite_eq_right v] at this
    have := mt (h.zero j).mp v
    have e : (d j).extra = 1 := by omega
    have := ((d j).one_more (h.three j) e).1
    rw [Axis.excess,ite_eq_right v]
    omega
  obtain ⟨i,hi⟩ := h.special
  have f := h.number i
  rw [ite_eq_right (mt (h.zero i).mpr (Nat.ne_of_gt hi))] at f
  have e : (d i).extra = 1 := by omega
  have := h.save i hi 104 rate
  have := ((d i).one_more (h.three i) e).2
  have := sum_erase_add univ (fun j => (d j).extra) (mem_univ i)
  have := h.slack
  omega

theorem cheapest :
    ∃ i ∈ stable d, ∃ j ∈ stable d, ∃ k ∈ stable d, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (d i).excess ≤ (d j).excess ∧ (d j).excess ≤ (d k).excess ∧
      (d i).excess + (d j).excess + 2*(d k).excess ≤ 48 := by
  obtain ⟨i,_⟩ := h.special
  have := h.number i
  have sub := sum_le_sum_of_subset (f := fun j => (d j).excess) (subset_univ (stable d))
  exact ordered (stable d) (fun j => (d j).excess) (by omega)
    (sub.trans h.cap) (fun n => sub.trans (h.narrow n))

end Budget

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
