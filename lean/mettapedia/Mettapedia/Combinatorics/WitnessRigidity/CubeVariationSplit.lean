import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Variation of a finite integer observation

Use the variance multiplied by the square of the sample size to
avoid divisions, including for the empty sample. Splitting a Boolean
cube at one coordinate gives two smaller variations and the square
of a sum of edge increments.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
open Finset

variable {A : Type*}

def spread (s : Finset A) (f : A → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ x ∈ s, f x ^ 2) - (∑ x ∈ s, f x)^2

theorem pair_formula (s : Finset A) (f : A → ℤ) :
    ∑ i ∈ s, ∑ j ∈ s, (f i - f j)^2 = 2 * spread s f := by
  have one (i : A) : ∑ j ∈ s, (f i - f j)^2 =
      (s.card : ℤ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul]
  simp only [one, spread, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, nsmul_eq_mul]
  ring

variable [DecidableEq A] {s : Finset A} {a : A}

theorem split (ha : a ∉ s) (f : Finset A → ℤ) :
    spread (insert a s).powerset f =
    2 * spread s.powerset f + 2 * spread s.powerset (fun t => f (insert a t)) +
      (∑ t ∈ s.powerset, (f (insert a t) - f t))^2 := by
  simp only [spread, sum_powerset_insert ha, sum_sub_distrib,
    card_powerset, card_insert_of_notMem ha, pow_succ, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow]
  ring

/-- Only increments along edges of the indicated face are bounded. -/
def Bounded (f : Finset A → ℤ) (w : A → ℤ) (s : Finset A) : Prop :=
  ∀ a ∈ s, ∀ t ⊆ s, a ∉ t → |f (insert a t) - f t| ≤ w a

variable {f : Finset A → ℤ} {w : A → ℤ}

theorem Bounded.left (h : Bounded f w (insert a s)) : Bounded f w s :=
  fun i hi t ht out => h i (mem_insert_of_mem hi) t (ht.trans (subset_insert _ _)) out

theorem Bounded.right (h : Bounded f w (insert a s)) (ha : a ∉ s) :
    Bounded (fun t => f (insert a t)) w s := by
  intro i hi t ht out
  have ia : i ≠ a := fun e => ha (e ▸ hi)
  simp only [insert_comm a i]
  exact h i (mem_insert_of_mem hi) _ (insert_subset_insert a ht) (by simp [ia, out])

theorem Bounded.sum_edges (h : Bounded f w (insert a s)) (ha : a ∉ s) :
    |∑ t ∈ s.powerset, (f (insert a t) - f t)| ≤ (s.powerset.card : ℤ) * w a := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t ht => ?_
  have sub := mem_powerset.mp ht
  exact h a (mem_insert_self _ _) t (sub.trans (subset_insert _ _)) (fun e => ha (sub e))

theorem Bounded.variance (h : Bounded f w s) :
    4 * spread s.powerset f ≤ (s.powerset.card : ℤ)^2 * ∑ i ∈ s, w i ^ 2 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [spread, sq]
  | @insert a s ha ih =>
    have u := ih h.left
    have v := ih (h.right ha)
    have edge := h.sum_edges ha
    have sqedge := pow_le_pow_left₀ (abs_nonneg _) edge 2
    rw [sq_abs, mul_pow] at sqedge
    have card : ((insert a s).powerset.card : ℤ) = 2 * (s.powerset.card : ℤ) := by
      simp only [card_powerset, card_insert_of_notMem ha, pow_succ, Nat.cast_pow,
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [split ha, card, sum_insert ha]
    linarith only [u,v,sqedge]

end Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
