import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductMean

/-!
# A fractional Hölder bound charging only the affected factors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I J X Z : Type*} {S : Finset J} {w : J → ℝ}

variable [Fintype X] [Nonempty X]

theorem normalized (f : X → ℝ) : (𝔼 x, exp (f x - free f)) = 1 := by
  simp_rw [Real.exp_sub]
  rw [← expect_div,← exp_free,div_self (exp_pos _).ne']

theorem weighted_average (hw : ∀ j ∈ S, 0 ≤ w j) (hs : ∑ j ∈ S, w j ≤ 1) (f : J → X → ℝ) :
    (𝔼 x, exp (∑ j ∈ S, w j * (f j x - free (f j)))) ≤ 1 := by
  have he := expect_le_expect (s := univ) (fun x _ =>
    weighted hw hs (fun j => f j x - free (f j)))
  rw [expect_add_distrib,expect_sum_comm,Fintype.expect_const] at he
  simp_rw [← mul_expect,normalized,mul_one] at he
  simpa only [sub_add_cancel] using he

theorem slice [Fintype J] (hw : ∀ j, 0 ≤ w j) (hs : ∑ j ∈ S, w j ≤ 1)
    (f : J → X → ℝ) (hc : ∀ j ∉ S, ∀ x z, f j x = f j z) :
    (𝔼 x, exp (∑ j, w j * f j x)) ≤ exp (∑ j, w j * free (f j)) := by
  have hh (x : X) : (∑ j, w j * f j x) - (∑ j, w j * free (f j)) =
      ∑ j ∈ S, w j * (f j x - free (f j)) := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    symm
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    have hu : f j = (fun _ => f j x) := funext (fun z => hc j hj z x)
    have he := congrArg free hu
    rw [free_const] at he
    rw [he,sub_self,mul_zero]
  have ht := weighted_average (fun j _ => hw j) hs f
  simp_rw [← hh,exp_sub] at ht
  rw [← expect_div,div_le_iff₀ (exp_pos _),one_mul] at ht
  exact ht

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
