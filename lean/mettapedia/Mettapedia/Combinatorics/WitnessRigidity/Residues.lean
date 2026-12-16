import Mettapedia.Combinatorics.WitnessRigidity.Affine
import Mathlib.Tactic.LinearCombination

/-!
# Counting the third value of an affine form

The nonconstant part of the three residue counts has just two possible
coordinates, 2 and −1, after rescaling. Adding a nonzero coefficient
reverses its sign and moves the exceptional residue. The resulting
integer identity determines all possible support ratios in the thin
range and singles out the two cases at the second weight.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [DecidableEq ι] {Y y : Finset ι} {i j : ι}
variable {g : Finset ι → F}

def relevant (Y : Finset ι) (g : Finset ι → F) := Y.filter fun i => slope g i ≠ 0

def centre (Y : Finset ι) (g : Finset ι → F) := g ∅ - ∑ i ∈ Y, slope g i

/-- Subtract the uniform contribution before counting. -/
def contrast (z : F) : ℤ := if z = 2 then 2 else -1

theorem contrast_step (a b : F) (hn : b ≠ 0) :
    contrast a + contrast (a+b) = -contrast (a-b) := by
  revert a b; decide

private def total (b : ι → F) (Y : Finset ι) (a : F) : ℤ :=
  ∑ z ∈ Y.powerset, contrast (a + ∑ j ∈ z, b j)

private theorem total_insert (b : ι → F) (a : F) (hi : i ∉ Y) :
    total b (insert i Y) a = total b Y a + total b Y (a + b i) := by
  unfold total
  rw [sum_powerset_insert hi]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [sum_insert (notMem_mono (mem_powerset.mp hz) hi), add_assoc]

private theorem total_eq (b : ι → F) (Y : Finset ι) (a : F) :
    let k := (Y.filter fun i => b i ≠ 0).card
    (2:ℤ)^k * total b Y a =
      2^Y.card * ((-1)^k * contrast (a - ∑ i ∈ Y, b i)) := by
  dsimp only
  induction Y using Finset.induction_on generalizing a with
  | empty => simp [total]
  | @insert i s hi ih =>
    rw [total_insert _ _ hi, filter_insert, card_insert_of_notMem hi, sum_insert hi]
    by_cases hz : b i = 0
    · simp only [hz, ne_eq, not_true_eq_false, ite_false, add_zero, zero_add]
      rw [mul_add, ih, pow_succ]
      ring
    · rw [ite_eq_left hz, card_insert_of_notMem (fun h => hi (mem_filter.mp h).1),
        pow_succ, mul_comm _ (2:ℤ), mul_assoc, mul_add ((2:ℤ)^_), ih, ih]
      rw [show a+b i - ∑ j ∈ s, b j = (a - ∑ j ∈ s, b j) + b i by ring,
        show a - (b i + ∑ j ∈ s, b j) = (a - ∑ j ∈ s, b j) - b i by ring,
        ← mul_add, ← mul_add, contrast_step _ _ hz, pow_succ, pow_succ]
      ring

theorem LinearForm.residue_count (hg : LinearForm g) (Y : Finset ι) :
    let k := (relevant Y g).card
    (2:ℤ)^k * (3 * (misses Y g : ℤ) - 2^Y.card) =
      2^Y.card * ((-1)^k * contrast (centre Y g)) := by
  have he : total (slope g) Y (g ∅) = 3 * (misses Y g : ℤ) - 2^Y.card := by
    have e (z : Finset ι) : contrast (g ∅ + ∑ j ∈ z, slope g j) =
        3 * (miss (g z) : ℤ) - 1 := by
      rw [← hg.expand]
      by_cases h : g z = 2 <;> simp [miss,contrast,h]
    unfold total misses
    simp_rw [e]
    rw [sum_sub_distrib, ← mul_sum, Nat.cast_sum]
    simp
  rw [← he]
  exact total_eq _ _ _

private theorem eq_quarter {m k b : ℕ} {a : F}
    (h : (2:ℤ)^k * (3 * (b:ℤ) - 2^m) = 2^m * ((-1)^k * contrast a)) :
    4*b = 2^m ↔ (k = 2 ∧ a ≠ 2) ∨ (k = 3 ∧ a = 2) := by
  have hn : (2:ℤ)^m ≠ 0 := pow_ne_zero _ (by decide)
  have hc : (4:ℤ)*b = 2^m ↔ 4*b = 2^m := by
    rw [← Int.ofNat_inj, Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [← hc]
  constructor
  · intro hb
    have ht : (2:ℤ)^k = -4 * ((-1)^k * contrast a) := by
      apply mul_left_cancel₀ hn
      linear_combination -4 * h + 3 * (2:ℤ)^k * hb
    have ha := congrArg Int.natAbs ht
    simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_neg,
      Int.natAbs_one, one_pow, one_mul] at ha
    by_cases h₂ : a = 2
    · right
      exact ⟨Nat.pow_right_injective (a := 2) (by decide) (by
        rw [h₂] at ha; exact ha), h₂⟩
    · left
      unfold contrast at ha
      rw [ite_eq_right h₂] at ha
      exact ⟨Nat.pow_right_injective (a := 2) (by decide) ha, h₂⟩
  · rintro (⟨rfl,ne⟩|⟨rfl,rfl⟩)
    · rw [contrast,ite_eq_right ne] at h
      norm_num at h
      linarith
    · rw [show contrast 2 = 2 from by decide] at h
      norm_num at h
      linarith

theorem LinearForm.quarter_iff (hg : LinearForm g) (Y : Finset ι) :
    4 * misses Y g = 2^Y.card ↔
      ((relevant Y g).card = 2 ∧ centre Y g ≠ 2) ∨
      ((relevant Y g).card = 3 ∧ centre Y g = 2) :=
  eq_quarter (hg.residue_count Y)

end Mettapedia.Combinatorics.WitnessRigidity
