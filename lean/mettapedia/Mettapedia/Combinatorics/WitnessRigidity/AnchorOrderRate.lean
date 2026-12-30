import Mettapedia.Combinatorics.WitnessRigidity.PatternRateGrowth
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderConcat

/-!
# Root limits for additive prices with an inequality at every length
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}

def Rate (u : ℕ → ℕ) (b : ℝ) :=
  1 ≤ b ∧ (∀ n : ℕ, b ^ n ≤ (u n : ℝ)) ∧ Tendsto (root u) atTop (𝓝 b)

theorem tends {u : ℕ → ℕ} (hp : ∀ i, 0 < u i) (hs : ∀ i j, u (i+j) ≤ u i * u j) :
    ∃ b, Rate u b := by
  let f (n : ℕ) := Real.log (u n : ℝ)
  have he (n) : (1 : ℝ) ≤ u n := by exact_mod_cast hp n
  have hn (n) : (0 : ℝ) < u n := by exact_mod_cast hp n
  have sub : Subadditive f := by
    intro i j
    have hl := Real.log_le_log (hn (i+j))
      (show (u (i+j) : ℝ) ≤ u i * (u j : ℝ) by exact_mod_cast hs i j)
    rwa [Real.log_mul (hn i).ne' (hn j).ne'] at hl
  have lo : BddBelow (Set.range fun n => f n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (Real.log_nonneg (he n)) (by positivity)
  have ht := sub.tendsto_lim lo
  have hl : 0 ≤ sub.lim := ge_of_tendsto ht (Eventually.of_forall fun i =>
    div_nonneg (Real.log_nonneg (he i)) (by positivity))
  refine ⟨Real.exp sub.lim,Real.one_le_exp_iff.mpr hl,?_,?_⟩
  · intro i
    by_cases hi : i = 0
    · simpa only [hi,pow_zero] using he 0
    have hh := (le_div_iff₀ (show (0 : ℝ) < i by positivity)).mp (sub.lim_le_div lo hi)
    rw [← Real.exp_nat_mul,← Real.exp_log (hn i),Real.exp_le_exp,mul_comm]
    exact hh
  refine ((Real.continuous_exp.tendsto _).comp ht).congr fun i => ?_
  simp only [root,Function.comp_apply,f,div_eq_mul_inv,Real.rpow_def_of_pos (hn i)]

theorem rate [Fintype X] [Nonempty X] (R : X → X → Prop) (hc : Normal c) :
    ∃ b, Rate (cost R c) b :=
  tends (fun _ => lower _) (submul R hc)

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
