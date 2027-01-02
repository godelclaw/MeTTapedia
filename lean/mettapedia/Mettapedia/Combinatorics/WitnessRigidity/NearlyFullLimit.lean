import Mettapedia.Combinatorics.WitnessRigidity.NearlyFullRates

/-!
# The same sequence has maximal row growth and an exponential advantage in ratio
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
open Finset DynamicCover Profile Sum ColourBias TreeBias BranchCount Filter
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

universe u

open Topology

attribute [local irreducible] Real.instLT in
theorem limit :
    ∃ f : ℕ → Instance,
      (∀ᶠ n in atTop, (f n).size = n ∧ (f n).graph.count < 3^n) ∧
      Tendsto (fun n => ((f n).graph.count : ℝ)^((n:ℝ)⁻¹)) atTop (𝓝 3) ∧
      ∀ x : ℝ, 1 ≤ x → x^92 < (3/2)^57 →
        ∀ᶠ n in atTop, Enough.{u} (f n).graph (x^(2*n)) := by
  let P (n k : ℕ) (I : Instance) := I.size = n ∧
    shrink 3 k ^ n ≤ (I.graph.count : ℝ) ∧ I.graph.count < 3^n ∧
    Enough.{u} I.graph (rate k ^ (2*n))
  obtain ⟨j,f,large,ok⟩ := diagonal P level
  refine ⟨f,?_,?_,?_⟩
  · filter_upwards [ok] with n hn
    exact ⟨hn.1,hn.2.2.1⟩
  · apply roots (fun n => (f n).graph.count) 3 _ _ (by norm_num)
    · filter_upwards [ok] with n hn
      exact_mod_cast hn.2.2.1.le
    intro z hz lt
    filter_upwards [ok,((approx 3).comp large).eventually (lt_mem_nhds lt)] with n hn gt
    exact (pow_le_pow_left₀ hz (le_of_lt gt) _).trans hn.2.1
  intro x hx small
  filter_upwards [ok,((approx target).comp large).eventually
    (lt_mem_nhds (over small))] with n hn gt
  have cmp : x ≤ rate (j n) := (le_of_lt gt).trans (le_max_right _ _)
  intro K _
  have bound := hn.2.2.2 K
  exact ⟨bound.1,(mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hx) cmp _) (by positivity)).trans bound.2⟩

end Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
