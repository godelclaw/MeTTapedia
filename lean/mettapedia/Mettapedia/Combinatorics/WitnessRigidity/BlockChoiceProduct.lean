import Mettapedia.Combinatorics.WitnessRigidity.BlockChoicePositive

/-!
# Composition of alternating tests over any finite number of blocks
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
def sign (x : B → Bool) : ℤ := ∏ b, if x b then 1 else -1

omit [DecidableEq B] in
theorem sign_flip : Alternating (sign (B := B)) := by
  intro i x
  unfold sign
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
    (fun b => if x b then (1 : ℤ) else -1) (mem_univ i)]
  have he : (∏ b ∈ univ.erase i, if ParityFace.flip i x b then (1 : ℤ) else -1) =
      ∏ b ∈ univ.erase i, if x b then (1 : ℤ) else -1 := by
    refine prod_congr rfl fun b hb => ?_
    rw [flip_away (mem_erase.mp hb).1]
  cases h : x i <;> simp [he,h]

def parallel (f : J → (B → Bool) → Bool) (x : J × B → Bool) :=
  decide (∀ j, f j (fun b => x (j,b)) = true)

theorem product_test (f : J → (B → Bool) → Bool) :
    test sign (parallel f) = ∏ j, test sign (f j) := by
  unfold test
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.curry J B Bool)
  intro x
  rw [Fintype.prod_ite_zero]
  simp [parallel,sign,Fintype.prod_prod_type,Equiv.curry]
  rfl

theorem all_sign (B : Type*) [Fintype B] [DecidableEq B] :
    test sign (fun x : B → Bool => decide (∀ b, x b = true)) = 1 := by
  rw [test,sum_eq_single (fun _ => true)]
  · simp [sign]
  · intro x _ h
    have hh : ¬∀ b, x b = true := fun hr => h (funext hr)
    simp [hh]
  simp

theorem negate (f : (B → Bool) → Bool) [Nonempty B] :
    test sign (fun x => !(f x)) = -test sign f := by
  rw [← zero_sub (test sign f),← SeedChoice.zero (sign_flip (B := B)),test,test,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by cases h : f x <;> simp

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
