import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.MeanInequalities

/-!
# A two-point estimate for averaging over a partition

If two points in different classes have combined score at most k,
the average is at most p k where p ≥ 1/2 bounds the mass of each
class. At equality for p = 1/2 every pair consisting of a maximizer
and a point outside its class saturates the pair bound.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

open scoped Classical in
noncomputable def hit (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem hit_true {p : Prop} (h : p) : hit p = 1 := by simp [hit,h]
@[simp] theorem hit_false {p : Prop} (h : ¬p) : hit p = 0 := by simp [hit,h]
theorem hit_nonneg (p) : 0 ≤ hit p := by unfold hit; split <;> norm_num

namespace Interpolation

variable {X Y : Type*} [Fintype X] [Nonempty X] {k p : ℝ} {a : X}

theorem majorant (t : X → Y) (f : X → ℝ)
    (cells : ∀ y, (𝔼 x, hit (t x = y)) ≤ p)
    (pair : ∀ x y, t x ≠ t y → f x + f y ≤ k)
    (top : ∀ x, f x ≤ f a) :
    let m := min (f a) (k-f a)
    let g (x) := m + hit (t x = t a) * (f a - m)
    (∀ x, f x ≤ g x) ∧ (𝔼 x, g x) ≤ p*f a + (1-p)*m := by
  intro m g
  constructor
  · intro x
    unfold g
    by_cases h : t x = t a
    · simpa [h] using top x
    simpa [h,m] using le_min (top x) (le_sub_iff_add_le.mpr (pair _ _ h))
  unfold g
  rw [expect_add_distrib,Fintype.expect_const,← expect_mul]
  have nn : 0 ≤ f a-m := sub_nonneg.mpr (min_le_left _ _)
  linarith [mul_le_mul_of_nonneg_right (cells (t a)) nn]

theorem average (t : X → Y) (f : X → ℝ) (half : 1/2 ≤ p) (one : p ≤ 1)
    (cells : ∀ y, (𝔼 x, hit (t x = y)) ≤ p)
    (cap : ∀ x, f x ≤ k) (pair : ∀ x y, t x ≠ t y → f x + f y ≤ k) :
    (𝔼 x, f x) ≤ p*k := by
  obtain ⟨a,top⟩ := Finite.exists_max f
  obtain ⟨point,bound⟩ := majorant t f cells pair top
  refine (expect_le_expect (fun x _ => point x)).trans (bound.trans ?_)
  have lt := mul_le_mul_of_nonneg_left (min_le_right (f a) (k-f a)) (sub_nonneg.mpr one)
  linarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (sub_nonneg.mpr (cap a))]

theorem tight (t : X → Y) (f : X → ℝ)
    (cells : ∀ y, (𝔼 x, hit (t x = y)) ≤ 1/2)
    (pair : ∀ x y, t x ≠ t y → f x + f y ≤ k)
    (eq : (𝔼 x, f x) = k/2) (top : ∀ x, f x ≤ f a) :
    ∀ x, t x ≠ t a → f a + f x = k := by
  let m := min (f a) (k-f a)
  let g (x) := m + hit (t x = t a) * (f a - m)
  obtain ⟨point,le⟩ := majorant t f cells pair top
  change (𝔼 x, g x) ≤ 1/2*f a + (1-1/2)*m at le
  have bound : (𝔼 x, g x) ≤ k/2 := by
    have low : m ≤ k-f a := min_le_right _ _
    linarith
  have hm : f a + m = k := by
    have low : m ≤ k-f a := min_le_right _ _
    have up : (𝔼 x, f x) ≤ 𝔼 x, g x := expect_le_expect fun x _ => point x
    linarith
  intro x ne
  have e : f x = g x := by
    by_contra h
    exact (expect_lt_expect (fun x _ => point x)
      ⟨x,mem_univ _,lt_of_le_of_ne (point x) h⟩).not_ge (bound.trans eq.ge)
  rw [e]; simpa [g,ne] using hm

end Interpolation

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
