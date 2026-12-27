import Mettapedia.Combinatorics.WitnessRigidity.FrameCountCover

/-!
# Binary frame cover lower bound in every dimension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

variable {n : ℕ} {T : Type*} [Fintype T]

noncomputable section

theorem threshold (n : ℕ) :
    ((2:ℚ)^n - n - 1) * peak 2 n n < frames 2 n n := by
  by_cases a : n < 3
  · have u : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases u with rfl|rfl|rfl <;> norm_num [frames,peak,prod_range_succ]
  push Not at a
  have p := frames_pos (n := n) (q := 2) (by norm_num) le_rfl
  have e := mul_lt_mul_of_pos_left (binary a) p
  rw [normalize (by norm_num : (1:ℚ) < 2) le_rfl,show (2:ℚ)-1 = 1 by norm_num,
    div_pow,one_pow]
  apply (mul_lt_mul_iff_left₀ (pow_pos (show (0:ℚ) < 2 by norm_num) n)).mp
  convert e using 1
  field_simp

theorem lower {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {f : T → Fin n → V →ₗ[ZMod 2] ZMod 2} (h : Covers f) (dim : finrank (ZMod 2) V = n) :
    2^n - n ≤ Fintype.card T := by
  have a := cover_bound h dim le_rfl
  rw [ZMod.card,Nat.cast_ofNat] at a
  have e := (mul_lt_mul_iff_left₀ (peak_pos (n := n) (q := 2) (by norm_num) le_rfl)).mp
    ((threshold n).trans_le a)
  have b : 2^n < Fintype.card T + n + 1 := by
    exact_mod_cast (show (2:ℚ)^n < Fintype.card T + (n:ℚ) + 1 by linarith)
  omega

theorem four_numbers : frames 2 4 4 = 20160 ∧ peak 2 4 4 = 1688 := by
  norm_num [frames,prod_range_succ,peak]

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
