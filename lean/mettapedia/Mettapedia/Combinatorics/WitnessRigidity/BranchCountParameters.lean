import Mettapedia.Combinatorics.WitnessRigidity.BranchCountLimit
import Mettapedia.Combinatorics.WitnessRigidity.TreeBiasLower

/-!
# Choosing the two radii independently
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

variable {V : Type*} {m n : ℕ}

open Filter Topology

theorem parameters {a B γ C q : ℝ} {d e : ℕ} (apos : 0 ≤ a) (ag : a < 3/2)
    (gpos : 0 ≤ γ) (g : γ < 1) (below : q < (3/2)^e) :
    ∃ (r : ℝ) (m k : ℕ), 0 < r ∧ Feasible a B r m ∧
      3^d * liftFactor γ C k ^ e * q ≤ (3*r)^d := by
  have cmp : 3^d * (2/3:ℝ)^e * q < (3*1)^d := by
    have eq : (2/3:ℝ)^e*(3/2:ℝ)^e = 1 := by rw [← mul_pow]; norm_num
    apply (mul_lt_mul_of_pos_left below (by positivity : 0 < 3^d * (2/3:ℝ)^e)).trans_eq
    rw [mul_assoc,eq,mul_one,mul_one]
  have close : ∀ᶠ r : ℝ in 𝓝[<] 1,
      0 < r ∧ a * (2/3) < r ∧ 3^d * (2/3)^e * q < (3*r)^d := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have h : Tendsto (fun r : ℝ => (3*r)^d) (𝓝 1) (𝓝 ((3*1)^d)) :=
      (tendsto_id.const_mul (3:ℝ)).pow d
    have h0 : ∀ᶠ r : ℝ in 𝓝 1, 0 < r := lt_mem_nhds zero_lt_one
    exact h0.and ((show ∀ᶠ r : ℝ in 𝓝 1, a*(2/3) < r from
      lt_mem_nhds (by linarith)).and (h.eventually (lt_mem_nhds cmp)))
  obtain ⟨r,⟨pos,room,bound⟩,small⟩ :=
    (close.and (show ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 from self_mem_nhdsWithin)).exists
  obtain ⟨m,hm⟩ := (feasible (B := B) pos small apos room).exists
  have lim : Tendsto (liftFactor γ C) atTop (𝓝 (2/3)) := by
    have h := ((((tendsto_pow_atTop_nhds_zero_of_lt_one gpos g).mul_const C).const_mul
      2).const_add 1).const_mul (2/3)
    simpa only [zero_mul,mul_zero,add_zero,mul_one] using! h
  obtain ⟨k,hk⟩ := ((((lim.pow e).const_mul (3^d)).mul_const q).eventually
    (gt_mem_nhds bound)).exists
  exact ⟨r,m,k,pos,hm,le_of_lt hk⟩

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
