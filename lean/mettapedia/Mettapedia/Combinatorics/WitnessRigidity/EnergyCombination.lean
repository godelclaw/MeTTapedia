import Mettapedia.Combinatorics.WitnessRigidity.EnergyPairs

/-!
# Signed combinations of quadratic tests

Each test may use its own vector of quadratic forms and an arbitrary
integer score for each output. A common denominator permits rational
combinations. Only the aggregate must vanish off the target.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I G Y : Type*} [Fintype I] [DecidableEq I] [Fintype G]
  [AddCommGroup Y] [Module F Y] [Fintype Y] [DecidableEq Y]

theorem correlation (P : G → (I → Site) → Y) (q : ∀ g, Quadratic (P g))
    (C : G → Y → ℤ) :
    (∑ x, weight score x * ∑ g, C g (P g x))^2 ≤
      ((Fintype.card G : ℤ) * 144^Fintype.card I) * ∑ g, ∑ y, C g y ^ 2 := by
  let a (p : G × Y) := mass (P p.1) (weight score) p.2
  let b (p : G × Y) := C p.1 p.2
  have t := sum_mul_sq_le_sq_mul_sq univ a b
  simp only [Fintype.sum_prod_type,a,b,transfer] at t
  conv_lhs => simp only [mul_sum]; rw [sum_comm]
  apply t.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  simpa only [energy,sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun g _ => ceiling (q g))

theorem combination (P : G → (I → Site) → Y) (q : ∀ g, Quadratic (P g))
    (C : G → Y → ℤ) (D : ℤ) (pos : 0 ≤ D)
    (live : ∀ x, allowed x → D ≤ ∑ g, C g (P g x))
    (dead : ∀ x, ¬ allowed x → ∑ g, C g (P g x) = 0) :
    (D * 14^Fintype.card I)^2 ≤
      ((Fintype.card G : ℤ) * 144^Fintype.card I) * ∑ g, ∑ y, C g y ^ 2 := by
  have h : D * 14^Fintype.card I ≤ ∑ x, weight score x * ∑ g, C g (P g x) := by
    rw [← total_score I,mul_sum]
    apply sum_le_sum
    intro x _
    by_cases v : allowed x
    · simp only [v,↓reduceIte,legal_score x v]
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (live x v) (by positivity)
    simp [v,dead x v]
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ D * 14^Fintype.card I) h 2).trans
    (correlation P q C)

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
