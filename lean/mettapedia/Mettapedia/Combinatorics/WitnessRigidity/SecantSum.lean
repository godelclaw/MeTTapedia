import Mettapedia.Combinatorics.WitnessRigidity.SecantPoint

/-!
# Sum the plane inequality over a ternary observation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Secant
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {n : ℕ}

variable {Y : Type*}

def line (f : Point n → Y) (h : ℕ) : ℚ :=
  ((2*(h:ℚ)+1)*3^n - collisions f) / (h*(h+1:ℚ))

theorem line_eq (f : Point n → Y) {h : ℕ} (a : 1 ≤ h) :
    h*(h+1:ℚ) * line f h = (2*(h:ℚ)+1)*3^n - collisions f := by
  unfold line
  field_simp

theorem plane (f : Point n → Y) {h : ℕ} (a : 1 ≤ h) {c : ℚ}
    (l : (h:ℚ) ≤ c) (u : 4/3 ≤ c) (w : c ≤ (h:ℚ)+1)
    (b : Point n → ℕ) {s : ℕ} (q : 3 * (∑ x, b x) ≤ 3^n * s) (j : ℕ) :
    ((2*(h:ℚ)+1)*3^n - collisions f - c*(3^n*((s:ℚ)/3-j)))*pay j ≤
      h*(h+1:ℚ) * ∑ x, share f x * pay (b x) := by
  have t := sum_le_sum (s := univ) (fun x _ => price_at a
    (card_pos.mpr (show (cell f (f x)).Nonempty from ⟨_,member f x⟩)) l u w (b x) j)
  simp only [← sum_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    show Fintype.card (Point n) = 3^n by simp [Point],Nat.cast_pow,Nat.cast_ofNat] at t
  unfold share collisions
  push_cast
  refine le_trans ?_ t
  apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
  rw [mul_comm (2*(h:ℚ)+1)]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have e : (3:ℚ) * (∑ x, (b x : ℚ)) ≤ 3^n * s := by exact_mod_cast q
  linarith

theorem first_residue (f : Point n → Y) (b : Point n → ℕ) (j : ℕ)
    (q : 3 * (∑ x, b x) ≤ 3^n * (3*j+1)) :
    line f 1 * rate 1 * pay j ≤ ∑ x, share f x * pay (b x) := by
  have r := plane f (h := 1) (c := 4/3) (by decide) (by norm_num)
    le_rfl (by norm_num) b q j
  have t := plane f (h := 2) (c := 2) (by decide) (by norm_num)
    (by norm_num) (by norm_num) b q j
  norm_num [line,rate] at r t ⊢
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Secant
