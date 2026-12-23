import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairGrid
import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairMovement

/-!
# At integer precision every sufficiently small exact move preserves the coefficient
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
variable {u : ℝ} {p q : World n → ℝ} {m : ℕ}

def level (r s : World n → ℝ) := r (0,false,0) - s (0,false,0)

theorem index_shape (h : Valid r s a) : Shape r s (level r s) := by
  obtain ⟨t,ht⟩ := kernel.mp h.agree
  have he : level r s = t := by simpa [level,change] using ht 0 false 0
  rw [he]
  exact ht

theorem level_keep (n : ℕ) (a : ℝ) : level (keep n false a) (keep n true a) = a := by
  simp [level,low_keep]

theorem separated (hm : 0 < m) (hr : Counts m r) (hs : Counts m s)
    (hp : Counts m p) (hq : Counts m q) (h : Shape r s t) (k : Shape p q u) (hne : t ≠ u) :
    1 ≤ (m : ℝ) * |t-u| := by
  obtain ⟨i,hi⟩ := coefficient hr hs h
  obtain ⟨j,hj⟩ := coefficient hp hq k
  have hm' : (0:ℝ) < m := by positivity
  have hh : i ≠ j := by
    rintro rfl
    exact hne (mul_left_cancel₀ hm'.ne' (hi.trans hj.symm))
  rw [← abs_of_pos hm',← abs_mul,mul_sub,hi,hj]
  have he : 1 ≤ |i-j| := by rw [le_abs]; omega
  exact_mod_cast he

theorem quantum (hm : 0 < m) (hr : Counts m r) (hs : Counts m s)
    (hp : Counts m p) (hq : Counts m q) (h : Shape r s t) (k : Shape p q u) (hne : t ≠ u) :
    2 * denom n ≤ (m:ℝ) * movement r s p q := by
  have hl := mul_le_mul_of_nonneg_left (movement_lower h k) (Nat.cast_nonneg m)
  rw [mul_left_comm] at hl
  have hh := mul_le_mul_of_nonneg_left (separated hm hr hs hp hq h k hne)
    (show (0:ℝ) ≤ 2*denom n by positivity)
  rw [mul_one] at hh
  exact hh.trans hl

theorem binary (hn : 0 < n) (h : Valid r s a) (hr : Counts (entries n) r)
    (hs : Counts (entries n) s) :
    level r s = 0 ∨ level r s = step n := by
  obtain ⟨i,hi⟩ := coefficient hr hs (index_shape h)
  obtain ⟨hl,hu⟩ := limits hn h (index_shape h)
  have he : (0:ℝ) < entries n := by exact_mod_cast entries_pos n
  have h₁ : 0 ≤ i := by exact_mod_cast ((mul_nonneg he.le hl).trans_eq hi)
  have h₂ : i ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hu he.le
    rw [hi,clear] at hh
    exact_mod_cast hh
  rcases (show i = 0 ∨ i = 1 by omega) with hz|hz
  · left
    apply mul_left_cancel₀ he.ne'
    simp [hi,hz]
  right
  apply mul_left_cancel₀ he.ne'
  rw [hi,hz,Int.cast_one,clear]

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
