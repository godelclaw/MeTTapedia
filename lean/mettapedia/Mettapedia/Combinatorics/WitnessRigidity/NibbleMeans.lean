import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthMean

/-!
# Elementary estimates for a finite distribution
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype X] {g f : X → ℝ}

theorem mean_mono (hm : CrossMass.Distribution μ) (h : ∀ i, f i ≤ g i) :
    mean μ f ≤ mean μ g :=
  mean_support hm fun i _ => h i

theorem mean_sub (μ f g : X → ℝ) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem abs_mean (hm : CrossMass.Distribution μ) (f : X → ℝ) :
    |mean μ f| ≤ mean μ (fun i => |f i|) := by
  unfold mean
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (hm.pos i)]

theorem mean_sq (hm : CrossMass.Distribution μ) (f : X → ℝ) :
    mean μ f ^ 2 ≤ mean μ (fun i => f i ^ 2) := by
  have hh : mean μ (fun i => 2 * mean μ f * f i) ≤
      mean μ (fun i => f i ^ 2 + mean μ f ^ 2) := by
    exact mean_mono hm fun i => by nlinarith [sq_nonneg (f i - mean μ f)]
  rw [mean_smul,mean_add,mean_const hm] at hh
  linarith

theorem mean_abs (hm : CrossMass.Distribution μ) (hf : mean μ (fun i => f i ^ 2) ≤ z) :
    mean μ (fun i => |f i|) ≤ √z := by
  have hh := mean_sq hm (fun i => |f i|)
  simp only [sq_abs] at hh
  exact Real.le_sqrt_of_sq_le (hh.trans hf)

theorem mean_bound (hm : CrossMass.Distribution μ) (hf : ∀ i, |f i - g i| ≤ z) :
    |mean μ f - mean μ g| ≤ z := by
  rw [← mean_sub]
  exact (abs_mean hm _).trans (mean_le hm fun i _ => hf i)

omit [Fintype X] in
theorem hit_le (P : Prop) : hit P ≤ 1 := by unfold hit; split <;> norm_num

omit [Fintype X] in
theorem hit_mul (P Q : Prop) : hit P * hit Q = hit (P ∧ Q) := by
  by_cases h : P <;> simp [h]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
