import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramBudget

/-!
# An explicit threshold for absorbing the polynomial number of reports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

variable {I Q : Type*}

noncomputable section

def denominator (b c : ℕ) := (2+c) * b^2 * (100000 * (48 * (b+2)))

def overhead (b c : ℕ) := 102400 * b^2 * (c+2)

def threshold (b c : ℕ) := denominator b c *
  (1 + overhead b c * (2 * denominator b c)^10 * 11^11)

theorem index_le {n : ℕ} (h : 0 < n) : n*n+1 ≤ 2*n^2 := by
  have hh : 1 ≤ n*n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [sq];omega

theorem scale_le {n : ℕ} (h : 0 < n) (b c : ℕ) :
    scale n b c ≤ overhead b c * n ^ 10 := by
  let v := n*n+1
  have hh : v ≤ v^3 := by
    exact le_self_pow₀ (by unfold v; omega) (by decide)
  have he : c * v + 2 * v^3 ≤ (c+2) * v^3 := by
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c hh) _
  calc
    _ ≤ 3200 * b^2 * ((c+2) * v^3) * v^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = 3200 * b^2 * (c+2) * v^5 := by ring
    _ ≤ 3200 * b^2 * (c+2) * (2*n^2)^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (index_le h) _)
    _ = _ := by unfold overhead;ring

theorem elementary_power (m : ℕ) : m^11 ≤ 11^11 * 2^m := by
  have hh : m ≤ 11 * 2^(m/11) := by
    have hu : m/11 < 2^(m/11) := Nat.lt_two_pow_self
    omega
  have hv : m/11 * 11 ≤ m := by omega
  refine (Nat.pow_le_pow_left hh 11).trans ?_
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hv)

theorem absorb_scale {n b c : ℕ} (hb : 0 < b) (h : threshold b c ≤ n) :
    scale n b c ≤ 2^(n / denominator b c) := by
  let D := denominator b c
  let m := n / D
  have hd : 0 < D := by unfold D denominator; positivity
  have hm : 1 + overhead b c * (2 * D)^10 * 11^11 ≤ m :=
    (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h)
  have hn : 0 < n := (show 0 < threshold b c by
    exact Nat.mul_pos hd (Nat.add_pos_left Nat.one_pos _)).trans_le h
  have hp : n ≤ 2 * D * m := by
    have hv : n < (m+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self m)
    have hh : m+1 ≤ 2*m := by omega
    exact hv.le.trans ((Nat.mul_le_mul_right D hh).trans_eq (by ring))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 11^11)
  refine le_trans ?_ (elementary_power m)
  calc
    _ ≤ 11^11 * (overhead b c * (2 * D * m)^10) :=
      Nat.mul_le_mul_left _ ((scale_le hn b c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)))
    _ = (overhead b c * (2 * D)^10 * 11^11) * m^10 := by ring
    _ ≤ m * m^10 := Nat.mul_le_mul_right _ (by omega)
    _ = m^11 := by ring

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
