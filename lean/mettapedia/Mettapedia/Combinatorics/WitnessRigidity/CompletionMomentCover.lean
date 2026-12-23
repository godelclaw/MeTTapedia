import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentTop
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The top coefficient of a moment counts ordered covers

Each witness has a value and a set of positions read. A witness
only contributes once the whole set is available.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : Type*} [Fintype W] {Z : Type*}
variable {t : Z → W → Finset I} {w : Z → W → ℝ}

def available (t : Z → W → Finset I) (w : Z → W → ℝ)
    (z : Z) (s : Finset I) (a : W) := if t z a ⊆ s then w z a else 0

def seen (t : Z → W → Finset I) (w : Z → W → ℝ)
    (z : Z) (s : Finset I) := ∑ a, available t w z s a

def amount (w : Z → W → ℝ) (z : Z) := ∑ a, w z a

theorem seen_all (t : Z → W → Finset I) (w : Z → W → ℝ) (z : Z) :
    seen t w z univ = amount w z := by simp [seen,available,amount]

variable {K : Type*} [Fintype K]

def unionOf (t : Z → W → Finset I) (z : Z) (b : K → W) :=
  univ.biUnion (fun j => t z (b j))

omit [Fintype I] [Fintype W] in
theorem union_le {z : Z} {b : K → W} {s : Finset I} :
    unionOf t z b ⊆ s ↔ ∀ j, t z (b j) ⊆ s := by simp [unionOf,biUnion_subset_iff_forall_subset]

omit [Fintype I] [Fintype W] in
theorem joint (t : Z → W → Finset I) (w : Z → W → ℝ)
    (z : Z) (s : Finset I) (b : K → W) :
    ∏ j, available t w z s (b j) =
      (∏ j, w z (b j)) * (if unionOf t z b ⊆ s then 1 else 0) := by
  by_cases h : unionOf t z b ⊆ s
  · simp [available,h,union_le.mp h]
  rw [ite_eq_right h,mul_zero]
  rw [union_le] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact prod_eq_zero (mem_univ j) (by simp [available,hj])

def covers (t : Z → W → Finset I) (w : Z → W → ℝ) (z : Z) (K : Type*) [Fintype K] [DecidableEq K] :=
  ∑ b : K → W, (∏ j, w z (b j)) * (if unionOf t z b = univ then 1 else 0)

theorem top_moment (t : Z → W → Finset I) (w : Z → W → ℝ) (z : Z)
    (K : Type*) [Fintype K] [DecidableEq K] :
    top (fun s => (seen t w z s) ^ Fintype.card K) = covers t w z K := by
  have he (s) : (seen t w z s) ^ Fintype.card K =
      ∑ b : K → W, (∏ j, w z (b j)) * (if unionOf t z b ⊆ s then 1 else 0) := by
    rw [← card_univ (α := K),← prod_const]
    unfold seen
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun b _ => joint t w z s b
  simp_rw [he]
  rw [top_sum]
  unfold covers
  refine sum_congr rfl fun b _ => ?_
  rw [top_scale,subset_top]

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
