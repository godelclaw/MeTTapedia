import Mettapedia.Combinatorics.WitnessRigidity.LiftFour

/-!
# The integer trace of a ternary character

A local signed measure with a scalar action on translates of the
character trace has a product action. No choice of complex phase
or division by the alphabet size is needed.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

def tr (x : F) : ℤ := if x = 0 then 2 else -1

theorem tr_abs (x : F) : |tr x| ≤ 2 := by revert x; decide

theorem tr_add (x y : F) : tr (x+y) + tr (x-y) = tr x * tr y := by
  revert x y
  decide

def exchange (i : I) : (I → X) × X ≃ (I → X) × X where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

theorem update_sum (i : I) (h : (I → X) → ℤ) :
    (∑ a : I → X, ∑ x : X, h (Function.update a i x)) =
      Fintype.card X * ∑ a : I → X, h a := by
  have g := Fintype.sum_equiv (exchange (X := X) i)
    (fun p => h (Function.update p.1 i p.2)) (fun p => h p.1) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using g

def part (w : I → X → ℤ) (l : I → X → F) (b : F) (S : Finset I) (a : I → X) :=
  (∏ i ∈ S, w i (a i)) * tr (b + ∑ i ∈ S, l i (a i))

theorem sweep {S : Finset I} {i : I} (hi : i ∉ S)
    (w : I → X → ℤ) (l : I → X → F) (t : ℤ)
    (act : ∀ c, ∑ x, w i x * tr (c + l i x) = t * tr c) (b : F) :
    (Fintype.card X : ℤ) * (∑ a, part w l b (insert i S) a) =
      t * ∑ a, part w l b S a := by
  rw [← update_sum i,mul_sum]
  apply sum_congr rfl
  intro a _
  let u := ∏ j ∈ S, w j (a j)
  let c := b + ∑ j ∈ S, l j (a j)
  calc
    _ = u * ∑ x, w i x * tr (c + l i x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      have e (j) (hj : j ∈ S) : Function.update a i x j = a j :=
        Function.update_of_ne (by rintro rfl; contradiction) ..
      have ep := prod_congr (s₁ := S) rfl (fun j hj => congrArg (w j) (e j hj))
      have es := sum_congr (s₁ := S) rfl (fun j hj => congrArg (l j) (e j hj))
      unfold part u c
      rw [prod_insert hi,sum_insert hi,Function.update_self,ep,es,add_comm (l i x),← add_assoc]
      ring
    _ = _ := by rw [act]; unfold part u c; ring

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
