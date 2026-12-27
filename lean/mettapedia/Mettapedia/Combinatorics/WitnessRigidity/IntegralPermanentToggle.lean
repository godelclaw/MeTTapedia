import Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanentLower

/-!
# Cancellation from a missing column in a signed subset formula
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
open Finset FrameCount
open scoped Classical

variable {n : ℕ} {T : Type*} [Fintype T]

noncomputable section

def sign (S : Finset (Fin n)) (j : Fin n) : ℤ := if j ∈ S then 1 else -1

def factor (S : Finset (Fin n)) (i j : Fin n) : ℤ :=
  if j ∈ S ↔ j ≠ i then sign S j else 0

def weight (S : Finset (Fin n)) : ℤ := ∏ j, sign S j

theorem flip (S : Finset (Fin n)) (a : Fin n) :
    weight (symmDiff S {a}) = -weight S := by
  unfold weight
  rw [← prod_erase_mul univ _ (mem_univ a),← prod_erase_mul univ (sign S) (mem_univ a)]
  have e : ∏ i ∈ univ.erase a, sign (symmDiff S {a}) i =
      ∏ i ∈ univ.erase a, sign S i := by
    refine prod_congr rfl fun i h => ?_
    simp [sign,mem_symmDiff,(mem_erase.mp h).1]
  rw [e]
  by_cases h : a ∈ S <;> simp [sign,mem_symmDiff,h]

theorem missing {u : Fin n → Fin n} (a : Fin n) (h : ∀ i, u i ≠ a) :
    ∑ S : Finset (Fin n), weight S * ∏ i, factor S i (u i) = 0 := by
  apply sum_involution (fun (S : Finset (Fin n)) _ => symmDiff S {a})
  · intro S _
    have e : ∏ i, factor (symmDiff S {a}) i (u i) = ∏ i, factor S i (u i) := by
      exact prod_congr rfl fun i _ => by simp [factor,sign,mem_symmDiff,h i]
    rw [e,flip,neg_mul,add_neg_cancel]
  · intro S _ _ e
    have b : a ∈ symmDiff S {a} ↔ a ∈ S := by rw [e]
    simp [mem_symmDiff] at b
  · exact fun _ _ => mem_univ _
  · exact fun S _ => symmDiff_symmDiff_cancel_right _ _

theorem singleton_zero (a : Fin n) (u : Fin n → Fin n) :
    ∏ i, factor {a} i (u i) = 0 := by
  apply prod_eq_zero (mem_univ a)
  by_cases e : u a = a <;> simp [factor,e]

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
