import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductHalf

/-!
# A finite proof of Hoeffding's lemma by repeated halving
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {X I Z : Type*} [Fintype X] [Nonempty X] {f : X → ℝ} {a b c t : ℝ}

def Spread (f : X → ℝ) (c : ℝ) := ∀ x y, f x - f y ≤ c

theorem Spread.centered (h : Spread f c) (x : X) :
    |f x - 𝔼 y, f y| ≤ c := by
  apply abs_sub_le_iff.mpr
  have hl := expect_le_expect (s := univ) (fun y _ => h x y)
  have hr := expect_le_expect (s := univ) (fun y _ => h y x)
  rw [expect_sub_distrib,Fintype.expect_const,Fintype.expect_const] at hl hr
  exact ⟨hl,hr⟩

theorem Spread.coarse (h : Spread f c) :
    free f ≤ (𝔼 x, f x) + c^2 := by
  let m := 𝔼 x, f x
  apply exp_le_exp.mp
  rw [exp_free,exp_add,mul_comm]
  have he (x : X) : exp (f x) = exp (f x-m) * exp m := by
    rw [← exp_add,sub_add_cancel]
  simp_rw [he]
  rw [← expect_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  by_cases hc : c ≤ 1
  · have hh (x : X) (_ : x ∈ univ) :
        exp (f x-m) ≤ 1 + (f x-m) + c^2 := by
      have hv : |f x-m| ≤ c := h.centered x
      have ha := (abs_le.mp (abs_exp_sub_one_sub_id_le (hv.trans hc))).2
      have hp := pow_le_pow_left₀ (abs_nonneg _) hv 2
      rw [sq_abs] at hp
      linarith
    have hu := expect_le_expect hh
    rw [expect_add_distrib,expect_add_distrib,expect_sub_distrib,
      Fintype.expect_const,Fintype.expect_const,Fintype.expect_const] at hu
    unfold m at hu
    linarith only [hu,add_one_le_exp (c^2)]
  have he (x : X) (_ : x ∈ univ) : exp (f x - m) ≤ exp (c^2) := by
    apply exp_le_exp.mpr
    exact (abs_le.mp (h.centered x)).2.trans (by nlinarith)
  exact (expect_le_expect he).trans_eq (Fintype.expect_const _)

theorem Spread.dyadic (h : Spread f c) (n : ℕ) :
    free f ≤ (𝔼 x, f x) + c^2/8 + c^2 / 2^n := by
  induction n generalizing f c with
  | zero =>
    rw [pow_zero,div_one]
    linarith only [h.coarse,sq_nonneg c]
  | succ n ih =>
    obtain ⟨x,_,hx⟩ := exists_min_image univ f univ_nonempty
    have hu (z) : |f z-(f x+c/2)| ≤ c/2 :=
      abs_le.mpr ⟨by linarith only [hx z (mem_univ _)],by linarith only [h z x]⟩
    have hh : Spread (fun z => f z/2) (c/2) := by
      intro i j
      dsimp only
      linarith only [h i j]
    have hi := ih hh
    rw [← expect_div] at hi
    refine (half_mean hu).trans ?_
    have he := add_le_add_left (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
      (c^2/16)
    exact he.trans_eq (by rw [pow_succ];ring)

theorem Spread.hoeffding (h : Spread f c) :
    free f ≤ (𝔼 x, f x) + c^2/8 := by
  by_contra! hh
  have hu := sub_pos.mpr hh
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (c^2 / (free f - ((𝔼 x, f x) + c^2/8)))
    (by norm_num : (1:ℝ) < 2)
  have he := (div_lt_iff₀ hu).mp hn
  rw [mul_comm] at he
  have hp := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr he
  linarith only [h.dyadic n,hp]

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
