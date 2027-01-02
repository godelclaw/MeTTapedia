import Mettapedia.Combinatorics.WitnessRigidity.NearlyFullDiagonal

/-!
# Approaching both thresholds along a single sequence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
open Finset DynamicCover Profile Sum ColourBias TreeBias BranchCount Filter
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

universe u

open Topology

noncomputable def target := ((3/2:ℝ)^57)^((92:ℝ)⁻¹)

theorem power : target ^ 92 = (3/2)^57 := by
  convert Real.rpow_inv_natCast_pow (x := (3/2:ℝ)^57) (n := 92)
    (by norm_num) (by decide) using 1
  norm_num [target]

attribute [local irreducible] Real.instLT in
theorem over {x : ℝ} (h : x^92 < (3/2:ℝ)^57) : x < target := by
  rw [← power] at h
  by_contra! e
  exact h.not_ge (pow_le_pow_left₀ (by unfold target; positivity) e _)

noncomputable def shrink (x : ℝ) (k : ℕ) := x - 1/((k:ℝ)+1)
noncomputable def rate (k : ℕ) := max (127/100) (shrink target k)

theorem approx (x : ℝ) : Tendsto (shrink x) atTop (𝓝 x) := by
  simpa only [sub_zero] using! (tendsto_const_nhds (x := x)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem below_value (x : ℝ) (k : ℕ) : shrink x k < x := by
  unfold shrink
  exact sub_lt_self _ (by positivity)

attribute [local irreducible] Real.instLT in
theorem level (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ I : Instance, I.size = n ∧
      shrink 3 k ^ n ≤ (I.graph.count : ℝ) ∧ I.graph.count < 3^n ∧
      Enough.{u} I.graph (rate k ^ (2*n)) := by
  have large : 127/100 ≤ rate k := le_max_left _ _
  have small : rate k < target :=
    max_lt (over (by norm_num)) (below_value _ _)
  have a : 1 ≤ rate k := by linarith
  have b : 3^4 < 12*rate k^8 :=
    (by norm_num : (3:ℝ)^4 < 12*(127/100:ℝ)^8).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) large _) (by norm_num))
  have c : rate k^92 < (3/2:ℝ)^57 := by
    rw [← power]
    exact pow_lt_pow_left₀ small (zero_le_one.trans a) (by decide)
  have d : 0 ≤ shrink 3 k := by
    unfold shrink
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ (k:ℝ) by positivity]
  exact gap a b c d (below_value 3 k)

end Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
