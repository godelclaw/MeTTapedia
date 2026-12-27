import Mettapedia.Combinatorics.WitnessRigidity.LocalDistributionObserver

/-!
# Quantitative obstructions from signed deletion equations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
open Finset SimpleGraph
open scoped Classical

variable {A I Ω : Type*} [Fintype A] [Fintype I] [Fintype Ω]

noncomputable section

/-- Each row records a restriction. The smaller marked outcome is
compared with the sum of all its one-colour extensions. -/
structure Deletion (A Ω : Type*) where
  small : Ω
  full : A → Ω

namespace Deletion

variable (d : Deletion A Ω) (z : Ω → ℚ)

def gap : ℚ := (∑ a : A, z (d.full a)) - z d.small

def basis (x y : Ω) : ℚ := if x = y then 1 else 0

theorem linear : ∑ x, d.gap (basis x) * z x = d.gap z := by
  have one (u : Ω) : ∑ x, basis x u * z x = z u := by simp [basis]
  simp only [gap,sub_mul,sum_sub_distrib,sum_mul]
  rw [sum_comm]
  simp_rw [one]

end Deletion

variable (D : I → Deletion A Ω) (w : I → ℚ) (z : Ω → ℚ)

def price (x : Ω) := ∑ i, w i * (D i).gap (Deletion.basis x)

theorem identity : ∑ i, w i * (D i).gap z = ∑ x, price D w x * z x := by
  unfold price
  simp only [sum_mul,mul_assoc]
  conv => rhs; rw [sum_comm]
  simp only [← mul_sum,Deletion.linear]

theorem bound (eps : I → ℚ) (h : ∀ i, |(D i).gap z| ≤ eps i) :
    ∑ x, price D w x * z x ≤ ∑ i, |w i| * eps i := by
  rw [← identity]
  refine sum_le_sum fun i _ =>
    (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem obstruction (base : Ω) (hb : z base = 1)
    (hz : ∀ x, 0 ≤ z x) (h : ∀ x, z x ≠ 0 → 0 ≤ price D w x)
    (eps : I → ℚ) (he : ∀ i, |(D i).gap z| ≤ eps i) :
    price D w base ≤ ∑ i, |w i| * eps i := by
  have ht := bound D w z eps he
  refine le_trans ?_ ht
  have hh (x : Ω) (_ : x ∈ (univ : Finset Ω)) : 0 ≤ price D w x * z x := by
    by_cases hn : z x = 0
    · simp [hn]
    · exact mul_nonneg (h x hn) (hz x)
  simpa only [hb,mul_one] using single_le_sum hh (mem_univ base)

end

end Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
