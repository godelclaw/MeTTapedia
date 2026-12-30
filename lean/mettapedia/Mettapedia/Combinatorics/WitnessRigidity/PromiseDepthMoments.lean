import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthCompletion

/-!
# First and second moments for product coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {X J I A : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype A]
variable {μ : X → ℝ} {ν : I → A → ℝ} {f g : X → ℝ}

theorem site_mean (h : ∀ i, Distribution (ν i)) (i : I) (f : A → ℝ) :
    mean (product ν) (fun x => f (x i)) = mean (ν i) f := by
  let g (j : I) (a : A) := if j = i then f a else 1
  have he (x : I → A) : (∏ j, g j (x j)) = f (x i) := by simp [g]
  have hw (j) : mean (ν j) (g j) = if j = i then mean (ν i) f else 1 := by
    by_cases hj : j = i
    · simp [hj,g]
    simpa [g,hj] using mean_const (h j) 1
  simpa only [he,hw,prod_ite_eq',mem_univ,ite_true] using product_mean ν g

theorem pair_mean (h : ∀ i, Distribution (ν i)) {i j : I} (hij : i ≠ j) (f g : A → ℝ) :
    mean (product ν) (fun x => f (x i)*g (x j)) = mean (ν i) f * mean (ν j) g := by
  let c (k : I) (a : A) := (if k = i then f a else 1)*(if k = j then g a else 1)
  have he (x : I → A) : (∏ k, c k (x k)) = f (x i)*g (x j) := by
    simp only [c,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
  have hw (k) : mean (ν k) (c k) =
      (if k = i then mean (ν i) f else 1)*(if k = j then mean (ν j) g else 1) := by
    by_cases hi : k = i
    · simp [hi,c,hij]
    by_cases hj : k = j
    · simp [hj,c,Ne.symm hij]
    simpa [c,hi,hj] using mean_const (h k) 1
  have ht := product_mean ν c
  simp_rw [he,hw] at ht
  simpa only [prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] using ht

theorem variance_bound {w : A → ℝ} (h : Distribution w) (g : A → ℝ)
    (hz : mean w g = 0) (hg : ∀ a, g a * g a ≤ 1) :
    mean (product (fun _ : I => w)) (fun x => (∑ i, g (x i))^2) ≤ Fintype.card I := by
  let ν := fun _ : I => w
  have he (i j : I) :
      mean (product ν) (fun x => g (x i)*g (x j)) ≤ if j = i then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl,site_mean (ν := ν) (fun _ => h) i (fun a => g a*g a)]
      exact mean_le h fun _ _ => hg _
    rw [pair_mean (ν := ν) (fun _ => h) hij,ite_eq_right (Ne.symm hij)]
    simp [ν,hz]
  have ht := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => he i j))
  simp only [sq,sum_mul,mul_sum,mean_sum]
  rw [sum_comm]
  simpa [ν] using ht

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
