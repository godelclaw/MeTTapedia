import Mettapedia.Combinatorics.WitnessRigidity.InterpolationMean

/-!
# Pairwise independent affine samples over a finite field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}


open Concentration

omit [Field F] [Fintype F] in
theorem indicator_sum [Fintype F] (A : Finset F) :
    ∑ x, hit (x ∈ A) = (A.card:ℝ) := by
  rw [← sum_subset (subset_univ A) (f := fun x => hit (x ∈ A)) (by
    intro x _ hx
    exact hit_false hx)]
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (by intro x hx; exact hit_true hx)]
  simp

def bias (A : Finset F) (x : F) := Fintype.card F * hit (x ∈ A) - A.card

omit [Field F] in
theorem bias_sum (A : Finset F) : ∑ x, bias A x = 0 := by
  simp only [bias,sum_sub_distrib,← mul_sum,indicator_sum,sum_const,card_univ,nsmul_eq_mul,sub_self]

omit [Field F] in
theorem bias_sq (A : Finset F) :
    ∑ x, bias A x ^ 2 ≤ (Fintype.card F:ℝ)^2*A.card := by
  have hh (x : F) : bias A x ^ 2 =
      (Fintype.card F:ℝ)^2 * hit (x ∈ A) -
      2*A.card*Fintype.card F*hit (x ∈ A) + (A.card:ℝ)^2 := by
    by_cases h : x ∈ A <;> simp [bias,h,hit]
    ring
  simp only [hh,sum_add_distrib,sum_sub_distrib,← mul_sum,indicator_sum,sum_const,
    card_univ,nsmul_eq_mul]
  linarith [show 0 ≤ (Fintype.card F:ℝ)*A.card^2 by positivity]

def evaluate (u : F × F) (x : F) := u.1*x+u.2

omit [Fintype F] in
theorem two_inj (h : x ≠ y) : Function.Injective
    (fun u : F × F => (evaluate u x, evaluate u y)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ hh
  simp only [evaluate,Prod.mk.injEq] at hh
  have he : a*(x-y) = c*(x-y) := by
    rw [mul_sub,mul_sub,← add_sub_add_right_eq_sub (a*x) _ b,
      hh.1,hh.2,add_sub_add_right_eq_sub]
  have ha := mul_right_cancel₀ (sub_ne_zero.mpr h) he
  subst c
  exact Prod.ext rfl (add_left_cancel hh.1)

theorem off_diag (A : Finset F) (h : x ≠ y) :
    ∑ u : F × F, bias A (evaluate u x) * bias A (evaluate u y) = 0 := by
  let f := fun u : F × F => (evaluate u x,evaluate u y)
  have he : Function.Bijective f :=
    (Finite.injective_iff_bijective).mp (two_inj h)
  calc
    _ = ∑ u : F × F, bias A u.1 * bias A u.2 :=
      Fintype.sum_bijective f he _ _ (by intros; rfl)
    _ = _ := by simp [Fintype.sum_prod_type,← mul_sum,bias_sum]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
