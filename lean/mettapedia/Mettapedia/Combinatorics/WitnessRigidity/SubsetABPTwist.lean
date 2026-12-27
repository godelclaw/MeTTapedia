import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPOutput

/-!
# Nonzero inversion twists over a field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

def twist (n : ℕ) (t : K) : Weight K n :=
  fun s j => t ^ (s.filter (fun i => j < i)).card

def inversions (x : Fin n → Fin n) : ℕ :=
  ∑ j : Fin n, ((front n j.val).filter fun i => x j < x i).card

theorem twist_full {t : K} (h : t ≠ 0) : Full (twist n t) :=
  fun _ _ _ => pow_ne_zero _ h

theorem amount (t : K) (x : Fin n → Fin n) (h : Function.Injective x) :
    weight (twist n t) x n = t ^ inversions x := by
  rw [weight,complete,inversions,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [twist,seen,filter_image,card_image_of_injective _ h]

theorem twisted (t : K) (x : Fin n → Fin n) :
    series (twist n t) x = if Function.Bijective x then t ^ inversions x else 0 := by
  unfold series
  split
  next h => exact amount t x h.1
  rfl

theorem permanent (x : Fin n → Fin n) :
    series (twist n (1 : K)) x = if Function.Bijective x then 1 else 0 := by
  simp [twisted]

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
