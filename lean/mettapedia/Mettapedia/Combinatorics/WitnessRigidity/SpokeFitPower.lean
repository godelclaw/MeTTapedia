import Mettapedia.Combinatorics.WitnessRigidity.SpokeFitRank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Tensor powers of a priced obstruction and its support certificate

A block triangle with k+1 levels gives a triangle of the product size
using only dk+1 levels on d copies. The price is the sum of the levels.
When a support factorization matches this lower bound on one copy,
it certifies sharpness at every power.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
open Matrix Priced Finset

variable {W X K I : Type*} {R : W → X → Prop} {n k : ℕ}

def repeatTest (R : W → X → Prop) (d : ℕ) (u : Fin d → W) (x : Fin d → X) :=
  ∀ i, R (u i) (x i)

def power [CommMonoid K] (A : Matrix W X K) (d : ℕ) :
    Matrix (Fin d → W) (Fin d → X) K :=
  of (fun u x => ∏ i, A (u i) (x i))

section Matrix
variable [Field K]

theorem power_fits {A : Matrix W X K} (h : Fits R A) (d : ℕ) :
    Fits (repeatTest R d) (power A d) := by
  intro u x
  simp [power, Finset.prod_ne_zero_iff, repeatTest, h _ _]

theorem power_mul [Fintype I] (U : Matrix W I K) (V : Matrix I X K) (d : ℕ) :
    power (U * V) d = power U d * power V d := by
  ext u x
  simp only [power, of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem power_upper [Fintype I] [Fintype X] {t : Finset (Fin n → W)}
    {A : Matrix W X K} (h : Fits R A)
    (U : Matrix W I K) (V : Matrix I X K) (eq : U * V = A)
    {r : ℕ} (p : Triangular (repeatTest R n) t r) :
    r ≤ Fintype.card I ^ n := by
  have e := (power_mul U V n).symm.trans (congrArg (fun M => power M n) eq)
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    factor_bound (power_fits h n) _ _ e p

end Matrix

def level (c : I → Fin (k+1)) (d : ℕ) (u : Fin d → I) : Fin (d*k+1) :=
  ⟨∑ i, (c (u i)).val, Nat.lt_succ_of_le (by
    calc
      _ ≤ ∑ _i : Fin d, k := sum_le_sum fun i _ => Nat.le_of_lt_succ (c (u i)).isLt
      _ = d*k := by simp)⟩

theorem level_pattern [Fintype W] {c : I → Fin (k+1)} {w : I → W} {x : I → X}
    (pat : Pattern R univ w x (fun i j => c i ≤ c j)) (d : ℕ) :
    Pattern (repeatTest R d) univ
      (fun u : Fin d → I => w ∘ u) (fun u => x ∘ u)
      (fun u v => level c d u ≤ level c d v) := by
  refine ⟨fun u v e => funext fun i => pat.1 (congrFun e i), fun _ => mem_univ _,
    fun u i => pat.2.2.1 (u i), ?_⟩
  intro u v le acc
  have strict : ∀ i, u i ≠ v i → (c (v i)).val < (c (u i)).val := by
    intro i ne
    exact lt_of_not_ge fun ge => ne (pat.2.2.2 _ _ ge (acc i))
  have weak : ∀ i, (c (v i)).val ≤ (c (u i)).val := by
    intro i
    by_cases e : u i = v i
    · rw [e]
    exact (strict i e).le
  funext i
  by_contra e
  exact (not_lt_of_ge le) (show level c d v < level c d u from
    Fin.mk_lt_mk.mpr (sum_lt_sum (fun j _ => weak j) ⟨i, mem_univ _, strict i e⟩))

variable [Fintype W]

theorem power_levels (h : Blocks R univ n (k+1)) (d : ℕ) :
    Blocks (repeatTest R d) univ (n^d) (d*k+1) := by
  obtain ⟨c, w, x, _, pat⟩ := h
  apply blocks_iff.mpr
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    (level_pattern (c := c) pat d).realize (c := level c d)

theorem power_free (h : Blocks R univ n (k+1)) (d : ℕ) :
    n^d ≤ (d*k+1) * freeWidth (repeatTest R d) univ := by
  obtain ⟨p, low⟩ := blocks_iff.mp (power_levels h d)
  refine (low.trans (width_le_levels p)).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

omit [Fintype W] in
theorem free_upper {t : Finset W} (h : ∀ m, Triangular R t m → m ≤ n) :
    freeWidth R t ≤ n := by
  have p := free_iff.mp (show freeWidth R t ≤ freeWidth R t from le_rfl)
  exact h _ (one_block_iff.mpr p).triangular

end Mettapedia.Combinatorics.WitnessRigidity.SpokeFit
