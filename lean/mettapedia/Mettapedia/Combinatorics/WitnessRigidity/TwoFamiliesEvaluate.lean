import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPower

/-!
# Packing a product of tests into one homogeneous observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

def observe (w : Fin (b+1) → J → ℝ) (x : ℝ) :=
  ∑ j : Fin (b+1), (x^j.val) • w j

def joint (w : Fin (b+1) → J → ℝ) (F : I → ℝ) (a : ℕ) (A : Finset I) :=
  (∏ i ∈ A, observe w (F i)) * w 0^(a-A.card)

theorem product_mem (w : Fin (b+1) → J → ℝ) (F : I → ℝ) (A : Finset I) (r : ℕ) :
    (∏ i ∈ A, observe w (F i)) * w 0^r ∈ layer w (r+A.card) := by
  induction A using Finset.induction_on with
  | empty => simpa using powers w r
  | @insert x A hx ih =>
    rw [prod_insert hx,card_insert_of_notMem hx,mul_assoc,← add_assoc]
    exact linear (fun j => F x ^ j.val) ih

theorem packed (w : Fin (b+1) → J → ℝ) (F : I → ℝ) (h : A.card ≤ a) :
    joint w F a A ∈ layer w a := by
  have hh := product_mem w F A (a-A.card)
  rwa [Nat.sub_add_cancel h] at hh

theorem occurs (w : Fin (b+1) → J → ℝ) (F : I → ℝ) (A : Finset I) (a : ℕ)
    (x : J) (hw : w 0 x ≠ 0) :
    joint w F a A x ≠ 0 ↔ ∀ i ∈ A, observe w (F i) x ≠ 0 := by
  rw [joint,Pi.mul_apply,Pi.pow_apply,Finset.prod_apply]
  exact ⟨fun h => prod_ne_zero_iff.mp (left_ne_zero_of_mul h),fun h =>
    mul_ne_zero (prod_ne_zero_iff.mpr h) (pow_ne_zero _ hw)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
