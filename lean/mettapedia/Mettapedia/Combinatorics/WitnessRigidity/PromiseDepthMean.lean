import Mettapedia.Combinatorics.WitnessRigidity.InterpolationMean
import Mettapedia.Combinatorics.WitnessRigidity.CrossMassAffinity

/-!
# Finite weighted means under independent choices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossMass Concentration
open scoped Classical

noncomputable section

variable {X J I A : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype A]
variable {μ : X → ℝ} {ν : I → A → ℝ} {f g : X → ℝ}

def mean (μ : X → ℝ) (f : X → ℝ) := ∑ x, μ x * f x

theorem mean_const (hm : Distribution μ) (r : ℝ) : mean μ (fun _ => r) = r := by
  rw [mean,← sum_mul,hm.total,one_mul]

theorem mean_add (μ f g : X → ℝ) :
    mean μ (fun x => f x + g x) = mean μ f + mean μ g := by
  simp [mean,mul_add,sum_add_distrib]

theorem mean_smul (μ : X → ℝ) (r : ℝ) (f : X → ℝ) :
    mean μ (fun x => r*f x) = r*mean μ f := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem mean_sum (μ : X → ℝ) (S : Finset J) (f : X → J → ℝ) :
    mean μ (fun x => ∑ i ∈ S, f x i) = ∑ i ∈ S, mean μ (fun x => f x i) := by
  simp only [mean,mul_sum]
  exact sum_comm

theorem mean_support (hm : Distribution μ)
    (h : ∀ x, μ x ≠ 0 → f x ≤ g x) : mean μ f ≤ mean μ g := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : μ x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (h x hx) (hm.pos x)

theorem mean_le (hm : Distribution μ) {r : ℝ} (h : ∀ x, μ x ≠ 0 → f x ≤ r) :
    mean μ f ≤ r :=
  (mean_support (g := fun _ => r) hm h).trans_eq (mean_const hm r)

theorem mean_exists (hm : Distribution μ) (f : X → ℝ) :
    ∃ x, μ x ≠ 0 ∧ f x ≤ mean μ f := by
  by_contra! h
  have he : ∃ x, μ x ≠ 0 := by
    by_contra! hz
    have := hm.total
    simp [hz] at this
  obtain ⟨x,hx⟩ := he
  have hlt : mean μ (fun _ => mean μ f) < mean μ f := by
    refine sum_lt_sum (fun y _ => ?_) ⟨x,mem_univ _,?_⟩
    · by_cases hy : μ y = 0
      · simp [hy]
      exact mul_le_mul_of_nonneg_left (h y hy).le (hm.pos _)
    · exact mul_lt_mul_of_pos_left (h x hx) (lt_of_le_of_ne (hm.pos x) hx.symm)
  exact (mean_const hm _).not_lt hlt

def product (ν : I → A → ℝ) (x : I → A) := ∏ i, ν i (x i)

theorem law (h : ∀ i, Distribution (ν i)) : Distribution (product ν) := by
  refine ⟨fun _ => prod_nonneg (fun i _ => (h i).pos _),?_⟩
  rw [show (∑ x, product ν x) = ∏ i, ∑ a, ν i a from (Fintype.prod_sum ν).symm]
  exact prod_eq_one fun i _ => (h i).total

theorem product_mean (ν f : I → A → ℝ) :
    mean (product ν) (fun x => ∏ i, f i (x i)) = ∏ i, mean (ν i) (f i) := by
  unfold mean product
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => ν i a*f i a)).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
