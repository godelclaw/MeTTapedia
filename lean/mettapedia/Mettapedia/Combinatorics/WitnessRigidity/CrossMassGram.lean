import Mettapedia.Combinatorics.WitnessRigidity.FairCubeBlocks

/-!
# A fourth moment bound for weighted pairs of histories
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossMass
open Finset
open scoped Classical

variable {A B : Type*}

noncomputable section

variable [Fintype A] [Fintype B]

def energy (u : A → ℝ) := ∑ a, u a ^ 2
def act (M : A → B → ℝ) (v : B → ℝ) (a : A) := ∑ b, M a b * v b
def eval (M : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) := ∑ a, u a * act M v a
def gram (M : A → B → ℝ) (b d : B) := ∑ a, M a b * M a d
def fourth (M : A → B → ℝ) := ∑ b, ∑ d, gram M b d ^ 2

theorem positive (u : A → ℝ) : 0 ≤ energy u := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_act (M : A → B → ℝ) (v : B → ℝ) :
    energy (act M v) = ∑ z : B × B, gram M z.1 z.2 * (v z.1 * v z.2) := by
  have he (a : A) : (act M v a) ^ 2 =
      ∑ z : B × B, (M a z.1 * M a z.2) * (v z.1 * v z.2) := by
    rw [sq,act,sum_mul_sum,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro d _
    ring
  simp_rw [energy,he]
  rw [sum_comm]
  simp only [gram,sum_mul]

theorem fourth_bound (M : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) :
    eval M u v ^ 4 ≤ (energy u * energy v)^2 * fourth M := by
  have h₀ : eval M u v ^ 2 ≤ energy u * energy (act M v) :=
    sum_mul_sq_le_sq_mul_sq univ u (act M v)
  have h₁ : energy (act M v) ^ 2 ≤ fourth M * energy v ^ 2 := by
    rw [energy_act]
    refine (sum_mul_sq_le_sq_mul_sq univ (fun z : B × B => gram M z.1 z.2)
      (fun z => v z.1 * v z.2)).trans_eq ?_
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,energy,sq (∑ b, v b ^ 2),sum_mul_sum univ univ (fun i => v i ^ 2) (fun i => v i ^ 2)]
    simp only [fourth,mul_pow]
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₀ 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (energy u))).trans_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossMass
