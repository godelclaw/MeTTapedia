import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLogCost

/-!
# Logarithmic costs of padding and row rounding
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

theorem log_ratio : Tendsto (fun m : ℕ => log m / m) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem clog_bound (hm : 1 < m) : (Nat.clog 2 m:ℝ)*log 2 ≤ log m + log 2 := by
  have hh : (2:ℝ)^(Nat.clog 2 m - 1) ≤ m := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hm).le
  have h := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Nat.cast_sub (Nat.clog_pos (by decide) hm),Nat.cast_one] at h
  linarith

theorem pad_limit : Tendsto (fun m : ℕ => (pad m:ℝ)/m) atTop (𝓝 0) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ht := (log_ratio.add (tendsto_const_div_atTop_nhds_zero_nat (7*log 2))).div_const (log 2)
  simp only [zero_add,zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_gt_atTop 1] with m hm
  rw [le_div_iff₀ hp,div_mul_eq_mul_div,← add_div,pad,Nat.cast_add,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by linarith [clog_bound hm]) (by positivity)

theorem sparse : Tendsto (fun m : ℕ => (m.primeCounting:ℝ) / m) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (Real.tendsto_log_atTop.comp hn).const_div_atTop (log 4 + 1)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_gt_atTop 1,hn.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))] with m hm he
  rw [Nat.floor_natCast] at he
  dsimp
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m),div_mul_eq_mul_div]
  exact he

theorem width_limit : Tendsto (fun m : ℕ => log (width m) / m) atTop (𝓝 0) := by
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat (log 2)).add
    (log_ratio.const_mul 3)).add (sparse.mul_const (log 2))
  simp only [mul_zero,zero_mul,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [width,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_ofNat]
  ring

end Growth

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
