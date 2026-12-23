import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairSteps

/-!
# Realizing each integral level at its exact cost
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
variable {u : ℝ} {p q : World n → ℝ} {m : ℕ}
variable {k B h i j : ℕ}

def position (n k j : ℕ) := (j:ℝ) / ↑(entries n * k)

theorem position_pos (n : ℕ) (hk : 0 < k) : (0:ℝ) < ↑(entries n*k) := by
  exact_mod_cast Nat.mul_pos (entries_pos n) hk

theorem position_eq (n : ℕ) (hk : 0 < k) (j : ℕ) :
    (↑(entries n*k):ℝ) * position n k j = j := by
  rw [position,mul_div_cancel₀ _ (position_pos n hk).ne']

theorem end_eq (n : ℕ) (hk : 0 < k) : position n k k = step n := by
  apply mul_left_cancel₀ (position_pos n hk).ne'
  rw [position_eq n hk,Nat.cast_mul,mul_right_comm,clear,one_mul]

theorem ordered (n k : ℕ) : Monotone (position n k) :=
  fun _ _ he => div_le_div_of_nonneg_right (by exact_mod_cast he) (Nat.cast_nonneg _)

theorem available (n : ℕ) (hk : 0 < k) (hj : j ≤ k) :
    Accept (entries n*k) (segment n (position n k j)) := by
  have hh : (↑(entries n*k):ℝ) * step n = k := by
    rw [← end_eq n hk,position_eq n hk]
  have hc := keep_counts (position_eq n hk j) hh hj
  have hl : 0 ≤ position n k j := by unfold position; positivity
  have hu := (ordered n k hj).trans_eq (end_eq n hk)
  exact ⟨hc false,hc true,_,valid hl hu⟩

theorem affordable (hk : 0 < k) (hi : i ≤ j) (hj : j-i ≤ B / (2 * denom n)) :
    cost (entries n*k) (segment n (position n k i)) (segment n (position n k j)) ≤ B := by
  have hh := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) (denom_pos n))).mp hj
  simp only [cost,segment,on_segment]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (ordered n k hi)),mul_left_comm,
    mul_sub,position_eq n hk,position_eq n hk,← Nat.cast_sub hi]
  rw [mul_comm]
  exact_mod_cast hh

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
