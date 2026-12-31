import MettapediaFourColor.LocalPortPrismBalance

/-!
# Cancellation on the inside of a returned arc

Read one bit as an integer. Flip the bit strictly after edge i
through edge j. The two boundary corrections cancel the interior
change exactly when the selected sum inside behaves like the
common selection of the two ends.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {s : ℕ → Bool} {v u : ℕ → ℤ} {l i j n : ℕ}

def score (s : ℕ → Bool) (v : ℕ → ℤ) (i j : ℕ) :=
  ∑ t ∈ Finset.Ico i j, if s t then v (t+1) - v t else 0

def rise (b : Bool) (x y : ℤ) := if b then y - x else 0

theorem score.cut (s : ℕ → Bool) (v : ℕ → ℤ) (li : l ≤ i) (ij : i ≤ j) :
    score s v l j = score s v l i + score s v i j :=
  (Finset.sum_Ico_consecutive _ li ij).symm

theorem score.one (s : ℕ → Bool) (v : ℕ → ℤ) (i : ℕ) :
    score s v i (i+1) = rise (s i) (v i) (v (i+1)) := by
  have one : Finset.Ico i (i+1) = {i} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  unfold score
  rw [one,Finset.sum_singleton]
  rfl

theorem score.congr (agree : ∀ t, i ≤ t → t ≤ j → u t = v t) :
    score s u i j = score s v i j := by
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨le,lt⟩ := Finset.mem_Ico.mp ht
  rw [agree t le lt.le,agree _ (by omega) (by omega)]

theorem score.negate (flip : ∀ t, i ≤ t → t ≤ j → u t = 1 - v t) :
    score s u i j = - score s v i j := by
  unfold score
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨le,lt⟩ := Finset.mem_Ico.mp ht
  rw [flip t le lt.le,flip _ (by omega) (by omega)]
  split <;> omega

theorem score.parts (s : ℕ → Bool) (v : ℕ → ℤ) (ij : i < j) (jn : j < n) :
    score s v 0 n = score s v 0 i + rise (s i) (v i) (v (i+1)) +
      score s v (i+1) j + rise (s j) (v j) (v (j+1)) + score s v (j+1) n := by
  rw [score.cut s v (Nat.zero_le (j+1)) jn,
    score.cut s v (Nat.zero_le j) (Nat.le_succ j),score.one,
    score.cut s v (Nat.zero_le (i+1)) ij,
    score.cut s v (Nat.zero_le i) (Nat.le_succ i),score.one]

theorem inside (ij : i < j) (jn : j < n) (paired : s i = s j)
    (start : score s v 0 n = 0) (finish : score s u 0 n = 0)
    (left : ∀ t, t ≤ i → u t = v t)
    (mid : ∀ t, i < t → t ≤ j → u t = 1 - v t)
    (right : ∀ t, j < t → t ≤ n → u t = v t) :
    score s v (i+1) j = rise (s i) (v (i+1)) (v j) := by
  rw [score.parts _ _ ij jn,paired] at start finish
  rw [score.congr (u := u) (v := v) (i := 0) (j := i) (fun t _ => left t),
    score.congr (u := u) (v := v) (i := j+1) (j := n) right,
    score.negate (u := u) (v := v) (i := i+1) (j := j) mid,
    left i le_rfl,mid (i+1) (Nat.lt_succ_self i) ij,mid j ij le_rfl,
    right (j+1) (Nat.lt_succ_self j) jn] at finish
  rw [paired]
  unfold rise at *
  cases h : s j <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte] at start finish ⊢ <;> omega

end
end FourColor.Augment.Local.Port.Dual.Prism
