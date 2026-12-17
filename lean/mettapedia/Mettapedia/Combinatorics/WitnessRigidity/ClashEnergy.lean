import Mettapedia.Combinatorics.WitnessRigidity.ClashCompare

/-!
# Vector outputs and collision energy
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy
variable {X I Y : Type*} [Fintype X] [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [DecidableEq Y] [Fintype Y]

def count (P : X → Y) := energy P (fun _ => 1)

omit [Fintype Y] [DecidableEq Y] in
theorem compose {Z : Type*} [AddCommGroup Z] {P : Z → Y} (q : Quadratic P)
    (f : Y →ₗ[F] F) : Quadratic (f ∘ P) := by
  intro u v w
  simpa only [polar,Function.comp_apply,map_add,map_sub] using congrArg f (q u v w)

omit [AddCommGroup Y] [Module F Y] in
theorem size (P : X → Y) (A : Finset Y) (s : ∀ x, P x ∈ A) :
    (Fintype.card X : ℤ)^2 ≤ A.card * count P := by
  simpa [count,s] using on_subset P (fun _ => 1) A

theorem bridges [Fintype (Y →ₗ[F] F)] (P : X → Y) :
    (∑ f : Y →ₗ[F] F, corr (f ∘ P) (f ∘ P)) =
      (2 * Fintype.card (Y →ₗ[F] F) : ℤ) * count P := by
  simp only [corr,Function.comp_apply,← map_sub,count,collision,Fintype.sum_prod_type,one_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [orthogonal]
  simp [sub_eq_zero,mul_ite]

theorem compare_all {P : Palette.Input I → Y} (q : Quadratic P) :
    3^Fintype.card I * count (P ∘ full) ≤
    4^Fintype.card I * ∑ x, count (fun y => P (x,y)) := by
  let := dual Y
  have p := Fintype.card_pos (α := Y →ₗ[F] F)
  apply le_of_mul_le_mul_left _
    (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) p :
      0 < 2 * (Fintype.card (Y →ₗ[F] F) : ℤ))
  have e (x : Lift.Vec I) := bridges (fun y : Lift.Vec I => P (x,y))
  have g := sum_congr (s₁ := univ) rfl (fun x _ => e x)
  rw [← mul_sum,sum_comm] at g
  rw [mul_left_comm,← bridges,mul_left_comm _ ((4:ℤ)^_),← g,mul_sum,mul_sum]
  apply sum_le_sum
  intro f _
  exact compare (Q := f ∘ P) (compose q f)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
