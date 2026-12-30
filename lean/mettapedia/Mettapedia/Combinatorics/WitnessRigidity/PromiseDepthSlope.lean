import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthSharp

/-!
# The constant in a shrinking symmetric half-gap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {d u : ℕ → ℝ} {a z x y g : ℝ} {n : ℕ}

def leftEnd (g : ℝ) := 1/2-g
def rightEnd (g : ℝ) := 1/2+g

theorem log_ratio (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ log (y/x) ∧ log (y/x) ≤ (y-x)/x := by
  constructor
  · have hh := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hy.ne' hx.ne']
    rw [log_div hx.ne' hy.ne'] at hh
    rw [sub_div,div_self hy.ne']
    linarith
  rw [sub_div,div_self hx.ne']
  exact log_le_sub_one_of_pos (div_pos hy hx)

theorem half_ratio (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n)
    (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun n => log (rightEnd (u n*d n) / leftEnd (u n*d n)) / d n)
      atTop (𝓝 4) := by
  have hm := hu.mul hd
  rw [mul_zero] at hm
  have hl := tendsto_const_nhds (x := (1/2:ℝ)) |>.sub hm
  have hr := tendsto_const_nhds (x := (1/2:ℝ)) |>.add hm
  rw [sub_zero] at hl
  rw [add_zero] at hr
  have ha := ((tendsto_const_nhds (x := (2:ℝ))).mul hu).div hr (by norm_num)
  have hb := ((tendsto_const_nhds (x := (2:ℝ))).mul hu).div hl (by norm_num)
  rw [show (2:ℝ)*1/(1/2) = 4 by norm_num] at ha hb
  have he : ∀ᶠ n in atTop, 2*u n/rightEnd (u n*d n) ≤
      log (rightEnd (u n*d n) / leftEnd (u n*d n)) / d n ∧
      log (rightEnd (u n*d n) / leftEnd (u n*d n)) / d n ≤
      2*u n/leftEnd (u n*d n) := by
    filter_upwards [hp,hl.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      hr.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hx hy
    obtain ⟨hl,hr⟩ := log_ratio (show 0 < leftEnd (u n*d n) from hx)
      (show 0 < rightEnd (u n*d n) from hy)
    rw [le_div_iff₀ hn,div_le_iff₀ hn]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    rw [show 2*u n*d n = rightEnd (u n*d n)-leftEnd (u n*d n) by
      unfold rightEnd leftEnd;ring]
    exact ⟨hl,hr⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem half_slope (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n)
    (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun n => d n * slope (leftEnd (u n*d n)) (rightEnd (u n*d n)))
      atTop (𝓝 (log 2/4)) := by
  have hr := tendsto_const_nhds (x := (1/2:ℝ)) |>.add (hu.mul hd)
  rw [mul_zero,add_zero] at hr
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).div hr (by norm_num))
  rw [show (1:ℝ)/(1/2) = 2 by norm_num] at hh
  apply ((hh.log (by norm_num)).div (half_ratio hd hp hu) (by norm_num)).congr'
  filter_upwards with n
  unfold slope rightEnd
  simp only [Pi.div_apply,div_div_eq_mul_div]
  ring

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
