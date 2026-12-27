import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceBudget

/-!
# The second price change bounds the three cheapest regular directions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

variable [Fintype I]

def stable (d : I → Axis) := univ.filter fun i => (d i).regular

namespace Budget

variable {d : I → Axis} (h : Budget d)
include h

theorem zero (i : I) : (d i).extra = 0 ↔ (d i).regular := by
  have := h.minimum i
  unfold Axis.extra Axis.regular
  omega

theorem number (i : I) :
    3 + (if (d i).regular then 0 else (d i).extra - 1) ≤ (stable d).card := by
  have e (j : I) (_ : j ∈ (univ : Finset I).erase i) :
      1 ≤ (if (d j).regular then 1 else 0) + (d j).extra := by
    by_cases v : (d j).regular
    · simp [v]
    · have a := mt (h.zero j).mp v
      rw [ite_eq_right v]
      omega
  have g := sum_le_sum e
  rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,h.size,smul_eq_mul,sum_add_distrib] at g
  have q := sum_erase_add univ (fun j => if (d j).regular then 1 else (0 : ℕ)) (mem_univ i)
  have f := sum_erase_add univ (fun j => (d j).extra) (mem_univ i)
  have l := h.slack
  have boole : (∑ j, if (d j).regular then (1:ℕ) else 0) = (stable d).card := by
    simp [stable]
  rw [boole] at q
  by_cases v : (d i).regular
  · rw [ite_eq_left v] at q ⊢
    omega
  · rw [ite_eq_right v] at q ⊢
    have := mt (h.zero i).mp v
    omega

theorem special : ∃ i, 0 < (d i).extra := by
  by_contra! e
  have g (i : I) (_ : i ∈ (univ : Finset I)) : 752 ≤ (d i).price := by
    have q := (h.zero i).mp (Nat.eq_zero_of_le_zero (e i))
    obtain ⟨a,b⟩ := (d i).three_each (h.three i) q
    exact (d i).three a b
  have r := sum_le_sum g
  rw [sum_const,card_univ,h.size,smul_eq_mul] at r
  have := h.price
  omega

theorem save (i : I) (pos : 0 < (d i).extra) (p : ℕ)
    (rates : ∀ j, 752 + (d j).excess ≤ (d j).price + p*(d j).extra) :
    (d i).high + (∑ j, (d j).excess) ≤ 528 + p * (∑ j ∈ univ.erase i, (d j).extra) := by
  have t := sum_le_sum (s := (univ : Finset I).erase i) (fun j _ => rates j)
  rw [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ i),card_univ,h.size,smul_eq_mul,
    sum_add_distrib,← mul_sum] at t
  have e := sum_erase_add univ (fun j => (d j).price) (mem_univ i)
  have f := sum_erase_add univ (fun j => (d j).excess) (mem_univ i)
  have q := h.tilt i
  have z : (d i).excess = 0 := by
    rw [Axis.excess,ite_eq_right (mt (h.zero i).mpr (Nat.ne_of_gt pos))]
  omega

theorem cap : (∑ j, (d j).excess) ≤ 48 := by
  have g (i : I) := (d i).ordinary (h.three i) (h.atMost i)
  have q (i : I) := sum_erase_add univ (fun j => (d j).extra) (mem_univ i)
  have v := h.slack
  by_cases e : ∃ i, (d i).extra = 1
  · obtain ⟨i,r⟩ := e
    have := h.save i (by omega) 120 g
    have := ((d i).one_more (h.three i) r).2
    have := q i
    omega
  obtain ⟨i,hi⟩ := h.special
  have r : 2 ≤ (d i).extra := by
    have := not_exists.mp e i
    omega
  have l (j : I) (hj : j ∈ (univ : Finset I).erase i) : (d j).extra = 0 := by
    have := not_exists.mp e j
    have := q i
    have := single_le_sum (f := fun k => (d k).extra) (fun _ _ => Nat.zero_le _) hj
    omega
  have := sum_eq_zero l
  have := h.save i hi 120 g
  have := (d i).elevated (h.three i) (h.atMost i)
  omega

end Budget

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
