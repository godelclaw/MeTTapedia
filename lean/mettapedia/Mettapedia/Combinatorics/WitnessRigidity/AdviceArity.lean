import Mettapedia.Combinatorics.WitnessRigidity.AdviceLength

/-!
# Polynomial lists with an explicit additive margin in the witness arity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection.Rows SkipHosts Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {v n t d k : ℕ}

theorem arity_le (ht : 16*d+7 ≤ t) : arity t d ≤ t^2 := by
  have hh : height t ≤ t := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  unfold arity
  nlinarith only [Nat.mul_le_mul_right t ht,Nat.mul_le_mul_left (7*d+1) hh,
    ht,Nat.le_mul_of_pos_right (8*d+5) (show 0<t by omega)]

theorem count_bits (hv : 1 ≤ v) (hn : 4 ≤ n) (ht : 4 ≤ labels v)
    (hu : n ≤ labels v ^ 2) :
    physical v n ≤ 2^(8 + labels v + 7 * height (labels v)) := by
  have he : 100*v ≤ 2^labels v := Nat.le_pow_clog (by decide) _
  have hh : labels v ≤ 2^height (labels v) := Nat.le_pow_clog (by decide) _
  apply (physical_bound hv hn ht hu).trans
  rw [pow_add,pow_add,mul_comm 7, pow_mul]
  exact Nat.mul_le_mul (by norm_num;omega) (Nat.pow_le_pow_left hh 7)

theorem lookup_room (hv : 1 ≤ v) (hn : 4 ≤ n) (ht : 4 ≤ labels v)
    (hu : n ≤ labels v ^ 2) (hl : arity (labels v) d ≤ n) (hk : k ≤ physical v n ^ d) :
    k * (24 * labels v * 2^labels v) < 2^n := by
  have hh : labels v ≤ 2^height (labels v) := Nat.le_pow_clog (by decide) _
  have hb := hk.trans (Nat.pow_le_pow_left (count_bits hv hn ht hu) d)
  have he : 24 * labels v < 2^5 * 2^height (labels v) := by norm_num; omega
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt hb
    (Nat.mul_lt_mul_of_pos_right he (by positivity)) (by positivity))
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold arity at hl
  nlinarith only [hl]

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
