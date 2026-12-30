import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthLoss

/-!
# The finite lower estimate under simultaneous variation of both parameters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {d u : ℕ → ℝ} {a z x y g : ℝ} {n : ℕ}

def scaled (d : ℕ → ℝ) (n : ℕ) :=
  slack d n * bound n (leftEnd (d n)-8*slack d n)
    (1-leftEnd (d n)+8*slack d n) (slack d n) (2/slack d n)

theorem scale_eq (hn : 0 < log n) (hd : 0 < d n) :
    scaled d n = 2*d n +
      d n * slope (leftEnd (dilation n*d n)) (rightEnd (dilation n*d n)) *
        (1 - loss (slack d n)/log n) -
      2*d n * (loss (slack d n)/log n) -
      slack d n * log (1/rightEnd (dilation n*d n)) := by
  have hr : 0 < slack d n := div_pos hd hn
  have hx : leftEnd (d n) - 8*slack d n = leftEnd (dilation n*d n) := by
    unfold leftEnd slack dilation
    ring
  have hy : 1-leftEnd (d n)+8*slack d n = rightEnd (dilation n*d n) := by
    unfold rightEnd leftEnd slack dilation
    ring
  unfold scaled bound loss
  rw [hx,hy,show 2*(2/slack d n)/slack d n = 4/(slack d n)^2 by ring,
    show 8*(2/slack d n)/(slack d n)^3 = (4/(slack d n)^2)^2 by ring,log_pow]
  unfold slack
  push_cast
  field_simp

theorem log_right (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => log (1/rightEnd (d n))) atTop (𝓝 (log 2)) := by
  have hr := (tendsto_const_nhds (x := (1/2:ℝ))).add hd
  rw [add_zero] at hr
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).div hr (by norm_num))
  rw [show (1:ℝ)/(1/2) = 2 by norm_num] at hh
  exact hh.log (by norm_num)

theorem scaled_limit (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < d n)
    (ha : Tendsto (fun n => log (1/d n) / log n) atTop (𝓝 a)) :
    Tendsto (scaled d) atTop (𝓝 (log 2/4*(1-2*a))) := by
  have hh := half_slope hd hp dilation_one
  have hg := loss_ratio hp ha
  have hr := dilation_one.mul hd
  rw [mul_zero] at hr
  have ht := (tendsto_const_nhds (x := (2:ℝ))).mul hd
  have hm := (((ht.add (hh.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hg))).sub
    (ht.mul hg)).sub ((hd.div_atTop log_nat).mul (log_right hr)))
  simp only [mul_zero,zero_mul,zero_add,sub_zero] at hm
  apply hm.congr'
  filter_upwards [hp,log_nat.eventually_gt_atTop 0] with n hn hl
  exact (scale_eq hl hn).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
