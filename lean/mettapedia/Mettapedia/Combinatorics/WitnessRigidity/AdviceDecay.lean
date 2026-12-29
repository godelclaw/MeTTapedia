import Mettapedia.Combinatorics.WitnessRigidity.AdviceSource

/-!
# An explicit exponential tail at a fixed state budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead SkipLoad
open scoped Classical

noncomputable section

variable {I Q C : Type*} [Fintype I] [Fintype C]
variable {G : I → I → Prop} {side : I → Bool} {paint : I × I → C}
variable {M : Machine I Q} {x : Bits I} {k b n q c : ℕ}

def scale (b c : ℕ) := 2 * divisor b c

theorem scale_pos (b c : ℕ) : 0 < scale b c := Nat.mul_pos (by decide) (divisor_pos b c)

theorem decay (hn : scale b c ^ 2 ≤ n) (hq : 0 < q) (hl : q ≤ 2 ^ (n / scale b c)) :
    bound n b c q ≤ Real.exp (-(n : ℝ) / scale b c) := by
  let M : ℝ := PercentRead.amplitude b c
  let D : ℝ := divisor b c
  let u : ℝ := n / (scale b c : ℝ)
  have hm : 0 < M := by unfold M; exact_mod_cast amplitude_pos _ _
  have hs : (0:ℝ) < scale b c := by exact_mod_cast scale_pos _ _
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have he := log_states (scale_pos _ _) hq hl
  obtain ⟨hu,hn'⟩ := log_cost (t := scale b c) (n := n)
    (by exact_mod_cast scale_pos _ _) (by exact_mod_cast hn)
  have hf : (200 + ((b+1 : ℕ) : ℝ) * Real.log (q : ℝ) +
      fields b c * Real.log (n+1)) ≤ (200 + ((b+1 : ℕ) : ℝ) + 2 * fields b c) * u := by
    unfold u
    linarith only [hu,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (b+1)),
      mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) (fields b c))]
  have hd : D = M * (200 + ((b+1 : ℕ) : ℝ) + 2 * fields b c) := by
    simp [D,divisor,M]
  have hr : 2 * D * u = (n:ℝ) := by
    rw [show 2 * D = (scale b c : ℝ) by simp [scale,D]]
    exact mul_div_cancel₀ _ hs.ne'
  have hg : M * u ≤ D * u := by
    apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one hu)
    rw [hd]
    exact le_mul_of_one_le_right hm.le (by
      linarith only [Nat.cast_nonneg (α := ℝ) (b+1),Nat.cast_nonneg (α := ℝ) (fields b c)])
  have hz : (200 + ((b+1 : ℕ) : ℝ) + 2 * fields b c) * u + u ≤ n/M := by
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm _ M,mul_add,← mul_assoc,← hd]
    linarith only [hr,hg]
  unfold bound
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,neg_div]
  unfold M u at hz
  unfold u at hf
  linarith only [hz,hf,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 200)]

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
