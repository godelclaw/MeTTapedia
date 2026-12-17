import Mettapedia.Combinatorics.WitnessRigidity.ClashObstruction

/-!
# Witness quadratics determining the witness up to sign
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy
variable {X Y Z : Type*} [Fintype Z] [AddCommGroup Z] [Module F Z] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [DecidableEq Y] [AddCommGroup X] [Module F X] {T : X × Z → Y}

def Antipodal (G : Z → Y) : Prop := ∀ a b, G a = G b → a = b ∨ a = -b

omit [Fintype Z] [Fintype Y] [DecidableEq Y] in
theorem antipodal (t : Quadratic T)
    (divides : ∀ a b : Z, polar T (0,a) (0,b) = 0 → a = 0 ∨ b = 0) :
    Antipodal (pure T) := by
  intro a b e
  have g : polar T (0,a-b) (0,a+b) = 0 := by
    have u := t (0,a-b) (0,a) (0,b)
    have v := t.sub (0,a) (0,a) (0,b)
    have w := t.sub (0,b) (0,a) (0,b)
    simp only [Prod.mk_add_mk,Prod.mk_sub_mk,zero_add,sub_zero] at u v w
    rw [u,symmetric (q := T) (0,a-b),symmetric (q := T) (0,a-b),v,w,
      symmetric (q := T) (0,b) (0,a)]
    unfold pure at e
    rw [e]
    abel
  exact (divides _ _ g).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

omit [Module F Z] [Module F Y] [AddCommGroup Y] in
theorem two {G : Z → Y} (v : Antipodal G) :
    count G ≤ 2 * Fintype.card Z := by
  classical
  have u (a : Z) : (∑ b, if G a = G b then (1:ℤ) else 0) ≤ 2 := by
    calc
      _ ≤ ∑ b, ((if a = b then (1:ℤ) else 0) + (if -a = b then 1 else 0)) := by
        apply sum_le_sum
        intro b _
        by_cases e : G a = G b
        · rcases v a b e with rfl|rfl <;> simp [e] <;> split <;> decide
        simp only [e,↓reduceIte]
        split <;> split <;> decide
      _ = 2 := by rw [sum_add_distrib]; simp
  have g := sum_le_sum (s := univ) (fun a _ => u a)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at g
  simpa only [count,collision,Fintype.sum_prod_type,one_mul] using g

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
