import Mettapedia.Combinatorics.WitnessRigidity.ProfileTilingRadix

/-!
# A sparse matrix product with repeated coordinates

Each column has a fixed number of slots. An out-of-range index denotes
an empty slot. The proof works for arbitrary contents of the records.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
open Finset FractionalSearch
open scoped Classical

noncomputable section

variable {m n k : ℕ}

def hits (n k : ℕ) (tag : ℕ → ℕ → ℕ) (j : Fin m) (i : Fin n) : ℕ :=
  ∑ r : Fin k, if tag j.val r.val = i.val then 1 else 0

def contribution (n k : ℕ) (tag : ℕ → ℕ → ℕ) (b j : ℕ) :=
  tally (fun r => if tag j r < n then b ^ tag j r else 0) k

theorem single (n b t : ℕ) :
    (∑ i : Fin n, (if t = i.val then 1 else 0) * b^i.val) = if t < n then b^t else 0 := by
  by_cases h : t < n
  · rw [sum_eq_single (⟨t,h⟩ : Fin n)]
    · simp [h]
    · intro i _ ne
      have g : t ≠ i.val := fun e => ne (Fin.ext e.symm)
      simp [g]
    · simp
  · have g (i : Fin n) : t ≠ i.val := by omega
    simp [g,h]

theorem column (tag : ℕ → ℕ → ℕ) (b : ℕ) (j : Fin m) :
    value b (hits n k tag j) = contribution n k tag b j.val := by
  unfold value hits contribution
  simp_rw [sum_mul]
  rw [sum_comm,tally_eq]
  exact sum_congr rfl fun r _ => single n b (tag j.val r.val)

def incidence (m n k : ℕ) (tag : ℕ → ℕ → ℕ) (pay : ℕ → ℕ) (i : Fin n) :=
  ∑ j : Fin m, pay j.val * hits n k tag j i

def left (m n k : ℕ) (tag : ℕ → ℕ → ℕ) (pay : ℕ → ℕ) (b : ℕ) :=
  tally (fun j => pay j * contribution n k tag b j) m

def right (n d : ℕ) (target : ℕ → ℕ) (b : ℕ) :=
  d * tally (fun i => target i * b ^ i) n

theorem encoding (m n k : ℕ) (tag : ℕ → ℕ → ℕ) (pay : ℕ → ℕ) (b : ℕ) :
    value b (incidence m n k tag pay) = left m n k tag pay b := by
  unfold value incidence left
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm,tally_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,← column (n := n) (k := k) tag b j]
  rfl

theorem demand (n d : ℕ) (target : ℕ → ℕ) (b : ℕ) :
    value b (fun i : Fin n => d * target i.val) = right n d target b := by
  unfold value right
  rw [tally_eq,mul_sum]
  simp [mul_assoc]

end

end Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
