import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLogWidth

/-!
# The lower and upper exponents have the same leading term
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

theorem low_large : ∀ᶠ m : ℕ in atTop, 7 ≤ low m := by
  filter_upwards [eventually_ge_atTop 14, pad_limit.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m hm h
  have hh := (div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mp h
  have : 2*pad m < m := by exact_mod_cast (show 2*(pad m:ℝ) < m by linarith)
  unfold low
  omega

theorem reach_ratio : Tendsto (fun m : ℕ => (reach m:ℝ)/m) atTop (𝓝 1) := by
  have h := pad_limit.const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [reach,Nat.cast_add,add_div,div_self (by positivity : (m:ℝ) ≠ 0)]

theorem low_ratio : Tendsto (fun m : ℕ => (low m:ℝ)/m) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub pad_limit
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [low_large] with m hm
  unfold low at *
  have : 0 < m := by omega
  rw [Nat.cast_sub (by omega : pad m ≤ m),sub_div,div_self (by positivity : (m:ℝ) ≠ 0)]

theorem overhead : Tendsto (fun m : ℕ => log (width (16*reach m)) / m) atTop (𝓝 0) := by
  have ha : Tendsto (fun m : ℕ => 16*reach m) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro m; change m ≤ 16*reach m; unfold reach; omega)
      tendsto_id
  have h := (width_limit.comp ha).mul (reach_ratio.const_mul 16)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp : 0 < reach m := by unfold reach; omega
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

end Growth

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
