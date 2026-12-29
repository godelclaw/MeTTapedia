import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductCondition

/-!
# A read bound for depressing a sum of indicators under a change of law
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real Concentration
open scoped Classical BigOperators

noncomputable section

variable {I J X Z : Type*} {S : Finset J} {w : J → ℝ}

variable {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
variable {U V : Finset I} {D : J → Finset I} {f : J → (∀ i, B i) → ℝ}

variable [Fintype I] [Fintype J]

variable [Fintype Z] [Nonempty Z] {ρ : ℝ} {e : Z → ∀ i, B i}
variable {p : J → (∀ i, B i) → Prop} {r : ℕ}

theorem Restricted.loss (he : Restricted e ρ) (hr : 0 < ρ) (hk : 0 < r)
    (hd : ∀ i, (touches D i).card ≤ r)
    (hp : ∀ j, Depends (D j) (fun x => hit (p j x))) (t : ℝ) :
    (1-exp (-t)) * (𝔼 x, ∑ j, hit (p j x)) ≤
      t * (𝔼 z, ∑ j, hit (p j (e z))) + r * log ρ := by
  let g (j : J) (x) := -t * hit (p j x)
  have hg (j) : Depends (D j) (g j) :=
    fun x z h => congrArg (-t * ·) (hp j x z h)
  have hh := he.price hr (fun x => (∑ j, g j x) / r)
  have hl := hh.trans (add_le_add_right (read_bound hk hd hg) _)
  rw [← expect_div] at hl
  have hb : ∑ j, free (g j) ≤ (exp (-t)-1) * (𝔼 x, ∑ j, hit (p j x)) := by
    rw [expect_sum_comm,mul_sum]
    exact sum_le_sum (fun j _ => binary (p j) t)
  have hu : 0 < (r : ℝ) := by exact_mod_cast hk
  rw [div_le_iff₀ hu,add_mul,div_mul_cancel₀ _ hu.ne'] at hl
  unfold g at hl
  simp_rw [← mul_sum,← mul_expect] at hl
  unfold g at hb
  linarith only [hl,hb]

theorem Restricted.fifty (he : Restricted e ρ) (hr : 0 < ρ) (hk : 0 < r)
    (hd : ∀ i, (touches D i).card ≤ r)
    (hp : ∀ j, Depends (D j) (fun x => hit (p j x))) :
    (𝔼 x, ∑ j, hit (p j x)) / 51 ≤
      (𝔼 z, ∑ j, hit (p j (e z))) / 50 + r * log ρ := by
  have hh : exp (-(1/50)) ≤ 50/51 := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp (1/50)]
  have hn : 0 ≤ 𝔼 x, ∑ j, hit (p j x) :=
    expect_nonneg fun _ _ => sum_nonneg fun _ _ => hit_nonneg _
  have := mul_le_mul_of_nonneg_right hh hn
  linarith only [this,he.loss hr hk hd hp (1/50)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
