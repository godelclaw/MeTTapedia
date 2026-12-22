import Mettapedia.Combinatorics.WitnessRigidity.MassBranch
import Mettapedia.Combinatorics.WitnessRigidity.JetPencil

/-!
# Averaging linear tests before counting

There is a common allocation for all three shears of a reading.
The sum of their guarantees is two. Two consecutive applications
can therefore pay for a plane.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset MvPolynomial
open scoped Classical
open Jet

variable {n : ℕ}

def factor (t : F) : ℚ := if t = 0 then 1/3 else 1

def price (a c : F) : ℚ := ∑ u : F, factor (a + u*c)

theorem aligned (a : F) : price a 0 = if a = 0 then 1 else 3 := by
  simp [price,factor]

theorem transverse : ∀ a c : F, c ≠ 0 → price a c = 7/3 := by
  intro a c h
  have b : Function.Bijective (fun u => a + u*c) :=
    Finite.injective_iff_bijective.mp fun u v e =>
      mul_right_cancel₀ h (add_left_cancel e)
  refine (Equiv.sum_comp (Equiv.ofBijective _ b) factor).trans ?_
  have t (u : F) : factor u = 1 - if u = 0 then 2/3 else 0 := by
    unfold factor; split <;> norm_num
  simp_rw [t]
  rw [sum_sub_distrib,sum_const,card_univ,size,sum_ite_eq']
  norm_num

theorem price_pos (a c : F) : 0 < price a c := by
  by_cases z : c = 0
  · rw [z,aligned];split <;> norm_num
  rw [transverse _ _ z]
  norm_num

theorem Funds.grow {μ ν : Point n → ℚ} {b : ℚ} (h : Funds μ b)
    (l : ∀ x, μ x ≤ ν x) : Funds ν b :=
  fun p z => (h p z).trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (l x) (score_pos _ _).le)

theorem Funds.shear {μ : Point n → ℚ} {b : ℚ} (h : Funds μ b)
    (u : ∀ x, 0 ≤ μ x) (t : 0 ≤ b) (A C : Point n → F)
    (e : ∀ j : F, ∃ p : Test n, p ≠ 0 ∧ p.totalDegree ≤ 1 ∧
      ∀ x, eval x p = A x + j * C x) :
    Funds (fun x => μ x * price (A x) (C x)) (b * 2) := by
  have v (j : F) : Funds (fun x => μ x * factor (A x + j*C x)) (b * rate 1) := by
    obtain ⟨p,z,a,l⟩ := e j
    apply (h.mul u t z a).grow
    intro x
    apply mul_le_mul_of_nonneg_left _ (u x)
    unfold factor
    split_ifs with r
    · exact score_zero z ((l x).trans r)
    exact score_le p x
  intro q z
  have a := sum_le_sum (s := univ) (fun j _ => v j q z)
  rw [sum_comm (f := fun j x => μ x * factor (A x + j*C x) * score q x),
    sum_const,card_univ,size,nsmul_eq_mul] at a
  simp_rw [← sum_mul,← mul_sum] at a
  unfold price
  refine le_trans ?_ a
  rw [show rate 1 = 2/3 by norm_num [rate]]
  push_cast
  linarith

theorem affine_test (a c : Point n →ₗ[F] F) (j : F) :
    ∃ p : Test n, p ≠ 0 ∧ p.totalDegree ≤ 1 ∧
      ∀ x, eval x p = 1 + a x + j*c x := by
  let l := a + j • c
  obtain ⟨p,g,b⟩ := Top.affine (1 : F) (fun i => l (Pi.single i 1))
  have r (x : Point n) : eval x p = 1 + a x + j*c x := by
    have d := congrArg l (expand x)
    simp only [map_sum,map_smul,smul_eq_mul] at d
    rw [b,d]
    simp [l,add_assoc]
  refine ⟨p,?_,g,r⟩
  intro z
  have t := r 0
  simp [z] at t

end Mettapedia.Combinatorics.WitnessRigidity.Mass
