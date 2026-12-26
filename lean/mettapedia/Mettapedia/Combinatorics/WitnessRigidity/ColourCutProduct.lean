import Mettapedia.Combinatorics.WitnessRigidity.ColourCutDigits

/-!
# Signed row certificates for a binary matrix

Each coefficient row is unsigned. Subtracting a common reference
row after multiplication represents signs. The origin may vary by
coordinate. The width condition makes the products exact before
any map into a field.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Packed
open Matrix Finset PeelTable DynamicCover

structure Format (n : ℕ) where
  cell : ℕ
  coeff : ℕ
  origin : ℕ
  pos : 0 < cell
  capacity : n * 2^coeff < 2^cell

variable {K V : Type*} {n t : ℕ} [Field K]

namespace Format

def rows (f : Format n) (E : Edges V) (s : V → Bool) (L R : Planes V) :=
  tab n (line (grid f.cell n) E s L R)

def Records (f : Format n) (A : ℕ → ℕ) (M : Matrix (Fin n) (Fin n) K) :=
  ∀ i j : Fin n, digit f.cell (A i) j ≤ 1 ∧
    (digit f.cell (A i) j : K) = M i j

theorem records (f : Format n) (E : Edges V) (s : V → Bool)
    (L R : Planes V) (K : Type*) [Field K] :
    f.Records (f.rows E s L R)
      ((flat K (Proper (adj E)) s).submatrix (fun i => read L i)
        (fun j => read R (f.cell*j.val))) := by
  classical
  intro i j
  let z := line (grid f.cell n) E s L R i
  have sep : ∀ a < f.cell, z.testBit (f.cell*j.val+a) = true → a = 0 := by
    intro a ha hit
    exact (grid_bit j.isLt ha).mp ((line_bit E s L R i).mp hit).1
  have atZero : (grid f.cell n).testBit (f.cell*j.val) = true :=
    (grid_bit j.isLt f.pos).mpr rfl
  rw [rows, tab_eq _ i.isLt, separated f.pos sep]
  simp only [z, line_bit, atZero, true_and, submatrix_apply, flat, of_apply]
  split <;> simp

def product (f : Format n) (A : ℕ → ℕ) (x : ℕ) :=
  combine (fun k => digit f.coeff x k * A k) n

def signed (f : Format n) (K : Type*) [Field K] (x : Fin t → ℕ) :
    Matrix (Fin t) (Fin n) K := of fun i j =>
  (digit f.coeff (x i) j : K) - (digit f.coeff f.origin j : K)

variable {f : Format n} {A : ℕ → ℕ} {M : Matrix (Fin n) (Fin n) K}

theorem Records.product_eq (h : f.Records A M) (x : ℕ) (j : Fin n) :
    (digit f.cell (f.product A x) j : K) =
      ∑ i : Fin n, (digit f.coeff x i : K) * M i j := by
  have room (u : ℕ) (le : u ≤ j.val) :
      (∑ i : Fin n, digit f.coeff x i * digit f.cell (A i) u) < 2^f.cell := by
    refine lt_of_le_of_lt ?_ f.capacity
    calc
      _ ≤ ∑ _ : Fin n, 2^f.coeff := by
        apply sum_le_sum
        intro i _
        have small := (h i ⟨u,le.trans_lt j.isLt⟩).1
        exact (Nat.mul_le_mul_left _ small).trans (by
          rw [mul_one]
          exact (Nat.mod_lt _ (Nat.two_pow_pos f.coeff)).le)
      _ = _ := by simp
  rw [product, dot _ _ _ _ _ room, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_mul, (h i j).2]

theorem Records.signed_eq (h : f.Records A M) (x : Fin t → ℕ) (i : Fin t) (j : Fin n) :
    (f.signed K x * M) i j = (digit f.cell (f.product A (x i)) j : K) -
      (digit f.cell (f.product A f.origin) j : K) := by
  rw [h.product_eq, h.product_eq, Matrix.mul_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sub_mul _ _ _

end Format
end Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Packed
