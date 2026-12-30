import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleAll

/-!
# Uniform relative errors for the exact array and DNF minima
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def Relative (f : ℕ → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ n u : ℕ, 2 ≤ n → 2 ≤ u → B < ratio n u →
    |f n u/forecast n u-1| < ε

theorem relative_of_sequences {f : ℕ → ℕ → ℝ}
    (h : ∀ N W : ℕ → ℕ, Tendsto (fun i => ratio (N i) (W i)) atTop atTop →
      (∀ᶠ i in atTop, 2 ≤ N i ∧ 2 ≤ W i) →
      Tendsto (fun i => f (N i) (W i) / forecast (N i) (W i)) atTop (𝓝 1)) :
    Relative f := by
  intro ε he
  by_contra! hh
  choose N W hn hw hx hl using fun i : ℕ => hh (i:ℝ)
  have ht := tendsto_atTop_mono (fun i => (hx i).le) tendsto_natCast_atTop_atTop
  have hd := h N W ht (Eventually.of_forall fun i => ⟨hn i,hw i⟩)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hd ε he).exists
  rw [Real.dist_eq] at hi
  exact (hl i).not_gt hi

theorem array_uniform : Relative optimum :=
  relative_of_sequences fun _ _ => uniform

theorem terms_uniform (he : 0 < ε) :
    ∃ B : ℝ, ∀ n u : ℕ, 2 ≤ n → 2 ≤ u → B < ratio n u →
      ∀ (k : ℕ) (J : Type) [Fintype J], Fintype.card J = k+2 →
      ∀ V : Finset (Finset (Fin n)), TwoFamilies.ArrayCovers V 2 →
        |density n (terms J V u k) u / forecast n u - 1| < ε := by
  obtain ⟨B,hB⟩ := array_uniform ε he
  refine ⟨B,fun n u hn hu hx k J _ hj V hv => ?_⟩
  rw [exact_rewrite hj hn hu hv]
  exact hB _ _ hn hu hx

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
