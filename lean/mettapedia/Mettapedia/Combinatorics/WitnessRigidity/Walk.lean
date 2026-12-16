import Mettapedia.Combinatorics.WitnessRigidity.Pascal

/-!
# Affine predictions as translated walks

After orienting nonzero slopes, each new bit either stays put or
moves one unit in the prime subfield. A successful prediction means
the value is zero or one. Equivalently exactly one of two adjacent
positions carries a hit.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {K : Type*} [Field K] [DecidableEq K]

def visits (a : K) (j : ℕ) : ℕ := if a + (j:K) = 1 then 1 else 0

def good (a : K) : ℕ := if a = 0 ∨ a = 1 then 1 else 0

def walk (a : K) (k : ℕ) := Pascal.total (visits a) (k+1) 0

theorem visits_shift (a : K) (j : ℕ) : visits (a+1) j = visits a (j+1) := by
  simp only [visits,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:K)]

theorem walk_zero (a : K) : walk a 0 = good a := by
  simp only [walk,Pascal.total,visits,good,Nat.cast_zero,add_zero,zero_add,Nat.cast_one,
    add_eq_right]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha]

theorem walk_add (a : K) (k : ℕ) : walk a (k+1) = walk a k + walk (a+1) k := by
  have shift (n t) : Pascal.total (visits (a+1)) n t = Pascal.total (visits a) n (t+1) := by
    induction n generalizing t with
    | zero => exact visits_shift _ _
    | succ n ih => rw [Pascal.total,Pascal.total,ih,ih]
  unfold walk
  rw [Pascal.total,shift]

theorem walk_two (a : K) (hc : (2:K) = 0) (k : ℕ) : walk a k = 2^k * good a := by
  induction k generalizing a with
  | zero => simp [walk_zero]
  | succ k ih =>
    have he : good (a+1) = good a := by
      have h : (-1:K) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, mul_one]; exact hc)
      simp [good,add_eq_zero_iff_eq_neg,h,or_comm]
    rw [walk_add,ih,ih,he,pow_succ]
    ring

omit [DecidableEq K] in
private theorem cast_small (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) {n : ℕ}
    (hn : 0 < n) (hl : n ≤ 4) : (n:K) ≠ 0 := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl|rfl|rfl|rfl
  · simp
  · exact_mod_cast h₂
  · exact_mod_cast h₃
  · have := mul_ne_zero h₂ h₂
    norm_num at this ⊢
    exact this

theorem visits_spaced (a : K) (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) :
    Pascal.Spaced (visits a) := by
  intro t
  let P (i : ℕ) := a + ((t+i:ℕ):K) = 1
  have ne (i j : ℕ) (h : i < j) (hj : j < 5) (hi : P i) (hp : P j) : False := by
    have e : ((t+j:ℕ):K) = ((t+i:ℕ):K) := add_left_cancel (hp.trans hi.symm)
    apply cast_small h₂ h₃ (by omega : 0 < j-i) (by omega)
    rw [Nat.cast_sub h.le]
    simp only [Nat.cast_add,add_right_inj] at e
    exact sub_eq_zero.mpr e
  have hs : ((range 5).filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hj,hq⟩ := mem_filter.mp hj
    rw [mem_range] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · exact (ne i j h hj hp hq).elim
    · exact h
    · exact (ne j i h hi hq hp).elim
  rw [card_filter] at hs
  simpa only [sum_range_succ,sum_range_zero,zero_add,add_zero,P,visits] using hs

theorem walk_class (a : K) (h₃ : (3:K) ≠ 0) {k : ℕ}
    (lo : 2^k < 2*walk a k) (hi : walk a k < 2^k) : Pascal.Central k (walk a k) := by
  by_cases h : (2:K) = 0
  · rw [walk_two a h] at lo hi
    unfold good at lo hi
    split at lo <;> simp_all
  exact Pascal.central (visits_spaced a h h₃) lo hi

end Mettapedia.Combinatorics.WitnessRigidity
