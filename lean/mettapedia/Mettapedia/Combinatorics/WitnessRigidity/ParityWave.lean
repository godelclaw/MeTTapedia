import Mettapedia.Combinatorics.WitnessRigidity.ParityMasks
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# An individual block in the Fourier estimate

One missing coefficient kills the full-parity term. A block with
all coefficients present pays for all but two of its columns.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

noncomputable abbrev wave : AddChar F ℂ := ZMod.stdAddChar

theorem wave_ne {x : F} (nz : x ≠ 0) : wave x ≠ 1 :=
  fun eq => nz (ZMod.injective_stdAddChar (eq.trans wave.map_zero_eq_one.symm))

theorem pair_sum {x : F} (nz : x ≠ 0) : wave x + wave (-x) = -1 := by
  have inv : wave (-x) * wave x = 1 := by rw [← wave.map_add_eq_mul,neg_add_cancel,
    wave.map_zero_eq_one]
  have sq : wave x * wave x = wave (-x) := by
    rw [← wave.map_add_eq_mul,show x+x = -x from (by decide : ∀ y : F, y+y = -y) x]
  apply (mul_left_inj' (sub_ne_zero.mpr (wave_ne nz))).mp
  linear_combination inv + sq

theorem wave_zero (x : F) :
    ‖𝔼 b : Bool, wave (spin F b * x)‖ = if x ≠ 0 then (0.5 : ℝ) else 1 := by
  by_cases nz : x = 0
  · simp [nz,wave.map_zero_eq_one]
  rw [expect_eq_sum_div_card,Fintype.sum_bool,add_comm]
  simp only [spin,ite_true,Bool.false_eq_true,ite_false,neg_mul,one_mul,pair_sum nz]
  norm_num [nz,norm_div]

theorem wave_one (x : F) :
    ‖𝔼 b : Bool, spin ℂ b * wave (spin F b * x)‖ ≤ 0.867 := by
  by_cases nz : x = 0
  · norm_num [expect_eq_sum_div_card,nz,spin,wave.map_zero_eq_one]
  have inv : wave (-x) * wave x = 1 := by rw [← wave.map_add_eq_mul,neg_add_cancel,
    wave.map_zero_eq_one]
  have eq : (-wave (-x) + wave x)^2 = -3 := by
    linear_combination (wave x + wave (-x) - 1) * pair_sum nz - 4 * inv
  have h := congrArg (fun z : ℂ => ‖z‖) eq
  norm_num [norm_pow] at h
  norm_num [expect_eq_sum_div_card,spin,norm_div]
  nlinarith

theorem wave_sum {J : Type*} (T : Finset J) (c : J → F) :
    wave (∑ j ∈ T, c j) = ∏ j ∈ T, wave (c j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T h ih => rw [sum_insert h,prod_insert h,wave.map_add_eq_mul,ih]

def quota (l : ℕ) := l-2

theorem wave_numeric (l : ℕ) (hl : 3 ≤ l) :
    (0.5 : ℝ)^l + (0.867 : ℝ)^l ≤ (0.867 : ℝ)^quota l := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  have eq : quota (3+k) = 1+k := by unfold quota; omega
  rw [eq,pow_add,pow_add,pow_add]
  have lt := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num : (0.5:ℝ) ≤ 0.867) k
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.867) k]

variable {J : Type*} [Fintype J] [DecidableEq J]

def active (c : J → F) := #{j | c j ≠ 0}

theorem wave_block (c : J → F) :
    ‖𝔼 x : Masks J, wave (∑ j, spin F (x.val j) * c j)‖ ≤
      (0.867 : ℝ) ^ min (quota (Fintype.card J)) (active c) := by
  by_cases small : Fintype.card J ≤ 2
  · have h : min (quota (Fintype.card J)) (active c) = 0 := by unfold quota; omega
    rw [h,pow_zero,expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (by positivity)).mpr
    exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  simp_rw [wave_sum]
  rw [masks_average (fun j b => wave (spin F b * c j))]
  refine (norm_add_le _ _).trans ?_
  rw [norm_prod,norm_prod]
  simp_rw [wave_zero,← prod_filter,prod_const]
  by_cases h : ∀ i, c i ≠ 0
  · rw [filter_true_of_mem (fun i (_ : i ∈ (univ : Finset J)) => h i),card_univ]
    have eq : active c = Fintype.card J := by simp [active,h]
    rw [eq,min_eq_left (by unfold quota; omega)]
    refine (add_le_add (le_refl _) (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => wave_one (c i)))).trans ?_
    rw [prod_const,card_univ]
    exact wave_numeric _ (by omega)
  push Not at h
  obtain ⟨i,m⟩ := h
  rw [prod_eq_zero (mem_univ i) (by norm_num [expect_eq_sum_div_card,m,spin]),add_zero]
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num : (0.5:ℝ) ≤ 0.867) _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (min_le_right _ (active c)))

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
