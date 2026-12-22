import Mettapedia.Combinatorics.WitnessRigidity.SecantBound

/-!
# A collision bound for all polynomial tests, with equality at consecutive sizes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Secant
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {n : ℕ}

variable {Y : Type*}

theorem certify (f : Point n → Y) {h : ℕ} (a : 1 ≤ h) :
    Supports f (line f h) := by
  by_cases b : 0 < line f h
  · rcases le_total (h * 3^n) (collisions f) with l|l
    · rcases le_total (collisions f) ((h+1) * 3^n) with u|u
      · exact Tensor.by_size (between f a l u)
      apply by_collisions f b
      have q : (h+1:ℚ)*3^n ≤ collisions f := by exact_mod_cast u
      apply le_of_mul_le_mul_left _ (show (0:ℚ) < h*(h+1:ℚ) by positivity)
      rw [← mul_assoc,line_eq _ a]
      have r : (h:ℚ)*3^n ≤ collisions f := by linarith [show (0:ℚ) ≤ 3^n by positivity]
      linarith [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr r)]
    apply by_collisions f b
    have r : (collisions f:ℚ) ≤ (h:ℚ)*3^n := by exact_mod_cast l
    have q : (collisions f:ℚ) ≤ (h+1:ℚ)*3^n := by linarith [show (0:ℚ) ≤ 3^n by positivity]
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < h*(h+1:ℚ) by positivity)
    rw [← mul_assoc,line_eq _ a]
    linarith [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr r)]
  apply Tensor.by_size
  intro s u _
  exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp b) (rate_pos _).le).trans
    (sum_nonneg fun x _ => mul_nonneg (share_pos _ _).le (pay_pos _).le)

theorem from_count (f : Point n → Y) {h : ℕ} (a : 1 ≤ h) {t : ℚ}
    (b : (collisions f:ℚ) + h*(h+1:ℚ)*t ≤ (2*(h:ℚ)+1)*3^n) :
    Supports f t := by
  apply Minor.Supports.weaken (certify f a)
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < h*(h+1:ℚ) by positivity)
  rw [line_eq _ a]
  linarith

theorem sharp (f : Point n → Y) {h : ℕ} (a : 1 ≤ h)
    (e : ∀ x, #(cell f (f x)) = h ∨ #(cell f (f x)) = h+1) :
    Supports f #(univ.image f) := by
  have t : (∑ x, share f x) = (#(univ.image f):ℚ) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image f)
      (g := f) (fun x _ => mem_image_of_mem f (mem_univ x))]
    exact (sum_congr rfl fun y u => Mass.total f y u).trans (by simp)
  have w (x : Point n) : (#(cell f (f x)):ℚ) + h*(h+1:ℚ)*share f x = 2*(h:ℚ)+1 := by
    unfold share
    rcases e x with l|l <;> rw [l] <;> push_cast <;> field_simp <;> ring
  have r := sum_congr (s₁ := univ) rfl (fun x _ => w x)
  rw [sum_add_distrib,← mul_sum,t,sum_const,nsmul_eq_mul,card_univ,
    show Fintype.card (Point n) = 3^n by simp [Point]] at r
  apply from_count f a
  unfold collisions
  push_cast at r ⊢
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Secant
