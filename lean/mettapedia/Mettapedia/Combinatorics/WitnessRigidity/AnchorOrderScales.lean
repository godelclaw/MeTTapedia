import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLogPeak

/-!
# Passing from sampled scales to every sufficiently large bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

namespace Growth

open Sieve Filter Topology Real

def level (M : ℕ) := Nat.log 2 (Nat.log 2 M)

theorem level_large : Tendsto level atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (tower i)] with M h
  exact Nat.le_log_of_pow_le (by decide : 1 < 2)
    (Nat.le_log_of_pow_le (by decide : 1 < 2) h)

theorem bracket (hm : 2 ≤ M) :
    tower (level M) ≤ M ∧ M ≤ tower (level M + 1) := by
  have hp := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ M from hm)
  constructor
  · exact Nat.pow_le_of_le_log (by omega)
      (Nat.pow_log_le_self 2 (by omega : Nat.log 2 M ≠ 0))
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
        (Nat.log 2 M)))

theorem shifted {g : ℕ → ℝ} {a : ℝ} (h : Tendsto (fun m : ℕ => g (tower m)/m) atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => g (tower (m+1))/m) atTop (𝓝 a) := by
  have hs : Tendsto (fun m : ℕ => m+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => Nat.le_succ _) tendsto_id
  have ht := (h.comp hs).mul ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 1)
  rw [add_zero,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  field_simp

theorem interpolate {g : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun m : ℕ => g (tower m)/m) atTop (𝓝 a))
    (hg : ∀ᶠ i in atTop, ∀ j, i ≤ j → g i ≤ g j) :
    Tendsto (fun M => g M / level M) atTop (𝓝 a) := by
  have ht : Tendsto (fun M => tower (level M)) atTop atTop :=
    tendsto_atTop_mono (f := level) (by
      intro i
      exact Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le) level_large
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp level_large)
    ((shifted h).comp level_large) ?_ ?_
  · filter_upwards [ht.eventually hg, eventually_ge_atTop 2] with M hM hm
    exact div_le_div_of_nonneg_right (hM M (bracket hm).1) (by positivity)
  · filter_upwards [hg, eventually_ge_atTop 2] with M hM hm
    exact div_le_div_of_nonneg_right (hM _ (bracket hm).2) (by positivity)

end Growth

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
