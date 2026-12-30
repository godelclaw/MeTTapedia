import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadRounds

/-!
# The block count is negligible on the scale of the column entropy
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


theorem bound_limit (p : ℕ) :
    Tendsto (fun x : ℝ => boundR p x / log x) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => log (4*p) / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h₂ : Tendsto (fun x : ℝ => log constant / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h₃ : Tendsto (fun x : ℝ => log (log x) / log x) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_atTop
  have hh := h₁.add ((tendsto_const_nhds (x := (4:ℝ))).mul (h₂.add h₃))
  simp only [add_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  unfold boundR
  rw [Real.log_mul constant_pos.ne' (log_pos hx).ne']
  ring

def normalizedCost (p : ℕ) (C β x : ℝ) :=
  (2*log p/log x)/x + (p*C+1)*(boundR p x/log x) + (β+1/x+C/log x)

theorem cost_limit (p : ℕ) (C β : ℝ) :
    Tendsto (normalizedCost p C β) atTop (𝓝 β) := by
  have h₁ : Tendsto (fun x : ℝ => 2*log p/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h₂ : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₃ : Tendsto (fun x : ℝ => C/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hh := ((h₁.div_atTop tendsto_id).add
    ((tendsto_const_nhds (x := p*C+1)).mul (bound_limit p))).add
      (((tendsto_const_nhds (x := β)).add h₂).add h₃)
  simp only [add_zero,mul_zero,zero_add] at hh
  exact hh

theorem cost_mul (p : ℕ) (C β : ℝ) (hx : 1 < x) :
    normalizedCost p C β x * (x*log x) =
      2*log p + (p*C+1)*x*boundR p x + ((β*x+1)*log x+C*x) := by
  unfold normalizedCost
  have := log_pos hx
  field_simp

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
