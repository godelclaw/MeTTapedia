import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductFractional

/-!
# The cost of restricting a finite sample and depressing an average
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real Concentration
open scoped Classical BigOperators

noncomputable section

variable {I J X Z : Type*} {S : Finset J} {w : J → ℝ}

variable [Fintype X] [Fintype Z] [Nonempty Z] {ρ : ℝ} {e : Z → X}

def Restricted (e : Z → X) (ρ : ℝ) :=
  ∀ g : X → ℝ, (∀ x, 0 ≤ g x) → (𝔼 z, g (e z)) ≤ ρ * 𝔼 x, g x

theorem injective_restriction (he : Function.Injective e)
    (h : (Fintype.card X : ℝ) ≤ ρ * Fintype.card Z) : Restricted e ρ := by
  intro g hg
  have hn : Nonempty X := Nonempty.map e inferInstance
  have hp : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hz : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have hl : ∑ z, g (e z) ≤ ∑ x, g x := by
    rw [← sum_image he.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← mul_div_assoc,
    div_le_div_iff₀ hz hp]
  have he := mul_le_mul hl h (by positivity) (sum_nonneg (fun x _ => hg x))
  exact he.trans_eq (by ring)

theorem convex_average (f : Z → ℝ) : exp (𝔼 z, f z) ≤ 𝔼 z, exp (f z) := by
  have ht := expect_le_expect (s := univ) (fun z _ => tangent (f z) (𝔼 t, f t))
  rw [← mul_expect,expect_add_distrib,expect_sub_distrib,
    Fintype.expect_const,Fintype.expect_const,sub_self,add_zero,mul_one] at ht
  exact ht

theorem Restricted.price [Nonempty X] (h : Restricted e ρ) (hr : 0 < ρ) (f : X → ℝ) :
    (𝔼 z, f (e z)) ≤ log ρ + free f := by
  apply exp_le_exp.mp
  rw [exp_add,exp_log hr,exp_free]
  exact (convex_average _).trans (h (fun x => exp (f x)) (fun _ => (exp_pos _).le))

omit [Nonempty Z] in
theorem binary [Nonempty X] (p : X → Prop) (t : ℝ) :
    free (fun x => -t * hit (p x)) ≤ (exp (-t)-1) * 𝔼 x, hit (p x) := by
  have he (x : X) : exp (-t * hit (p x)) = 1 + (exp (-t)-1) * hit (p x) := by
    by_cases h : p x <;> simp [h]
  apply exp_le_exp.mp
  rw [exp_free]
  simp_rw [he]
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,add_comm]
  exact add_one_le_exp _

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
