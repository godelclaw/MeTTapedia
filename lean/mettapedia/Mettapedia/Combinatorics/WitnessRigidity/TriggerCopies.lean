import Mettapedia.Combinatorics.WitnessRigidity.GapVolume
import Mettapedia.Combinatorics.WitnessRigidity.TriggerMoment

/-!
# A logarithmic number of copies in the ratio of labels to allowed misses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {E K : Type} [Fintype E] {r g : ℕ}

def copies (L : ℕ) := 2 * Nat.clog 2 (4*L)

theorem copy_ratio (L : ℕ) : 2^copies L * (4*L) ≤ 3^copies L := by
  let l := Nat.clog 2 (4*L)
  have he : 4*L ≤ 2^l := Nat.le_pow_clog (by decide) _
  apply (Nat.mul_le_mul_left _ he).trans
  unfold copies
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

variable {m L n : ℕ}

theorem stretch (hl : 0 < L) (hn : n ≤ 2*L*m) :
    (2^copies L + 3^copies L)^n ≤ (3^copies L)^n * 2^m := by
  let r := copies L
  have hh : (2:ℝ)^r / 3^r ≤ (4*(L:ℝ))⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast copy_ratio L
  have he : ((2:ℝ)^r / 3^r + 1)^n ≤ 2^m := by
    rw [add_comm]
    apply (pow_le_pow_left₀ (by positivity) (add_le_add_right hh (1:ℝ)) n).trans
    apply (pow_le_pow_right₀ (by simp) hn).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (RereadGap.volume_step hl) _
  rw [div_add_one (by positivity : (3:ℝ)^r ≠ 0),div_pow,div_le_iff₀ (by positivity),
    mul_comm ((2:ℝ)^m)] at he
  exact_mod_cast he

theorem simultaneous [Fintype K] (hl : 0 < L) (hm : 0 < m)
    (hn : Fintype.card E ≤ 2*L*m) (hk : Fintype.card K ≤ 2^(2*m))
    (F : K → Column E (copies L)) :
    ∃ a : Setting E (copies L), ∀ k, (missing (F k) a).card < 4*m := by
  apply room (w := 1)
  rw [one_mul]
  apply lt_of_le_of_lt (Nat.mul_le_mul hk (stretch hl hn))
  rw [mul_left_comm,← pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega))
    (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
