import Mettapedia.Combinatorics.WitnessRigidity.NearlyFullGap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A diagonal choice for size-dependent families of finite objects
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
open Finset DynamicCover Profile Sum ColourBias TreeBias BranchCount Filter
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

universe u

open Topology

theorem diagonal {A : Type*} (P : ℕ → ℕ → A → Prop)
    (exists_at : ∀ k, ∀ᶠ n in atTop, ∃ a, P n k a) :
    ∃ (j : ℕ → ℕ) (f : ℕ → A), Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, P n (j n) (f n) := by
  let Q := fun n k => ∃ a, P n k a
  let j := fun n => Nat.findGreatest (Q n) n
  have high : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [exists_at k,eventually_ge_atTop k] with n good le
    exact Nat.le_findGreatest (P := Q n) le good
  obtain ⟨_,a,_⟩ := (exists_at 0).exists
  have aux (n) : ∃ w, Q n (j n) → P n (j n) w := by
    by_cases h : Q n (j n)
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨a,fun e => (h e).elim⟩
  choose f hf using aux
  refine ⟨j,f,high,?_⟩
  filter_upwards [exists_at 0] with n hn
  exact hf n (Nat.findGreatest_spec (P := Q n) (Nat.zero_le n) hn)

theorem roots (c : ℕ → ℕ) (b : ℝ)
    (high : ∀ᶠ n in atTop, (c n : ℝ) ≤ b^n)
    (low : ∀ z : ℝ, 0 ≤ z → z < b → ∀ᶠ n in atTop, z^n ≤ (c n : ℝ))
    (pos : 0 < b) :
    Tendsto (fun n => (c n : ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 b) := by
  refine tendsto_order.mpr ⟨fun a lt => ?_,fun a lt => ?_⟩
  · obtain ⟨w,gt,small⟩ := exists_between (max_lt pos lt)
    obtain ⟨hw,half⟩ := max_lt_iff.mp gt
    filter_upwards [low w hw.le small,eventually_gt_atTop 0] with n le ne
    have t := Real.rpow_le_rpow (by positivity) le (by positivity : 0 ≤ (n:ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast hw.le ne.ne'] at t
    exact half.trans_le t
  filter_upwards [high,eventually_gt_atTop 0] with n le ne
  have t := Real.rpow_le_rpow (by positivity) le (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast pos.le ne.ne'] at t
  exact t.trans_lt lt

end Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
