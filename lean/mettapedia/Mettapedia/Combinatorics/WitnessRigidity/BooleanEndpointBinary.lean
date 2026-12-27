import Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpointKernel

/-!
# A forced relation among any one extra binary column in characteristic two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
open Finset Matrix PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {m n : ℕ}

def square (two : (2 : K) = 0) : K →+* K where
  toFun x := x * x
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by intros; ac_rfl
  map_add' x y := by simp [← sq,add_sq,two]

theorem relation {D : Table a (Fin n) K} (two : (2 : K) = 0)
    (bits : ∀ i, ReachableRows.binary (D i)) (all : IndependentColumns D)
    {c : Fin (a+1) → Fin n} (hc : Function.Injective c) (i : Fin a) :
    ∑ j, D i (c j) = 0 := by
  let A := D.submatrix id c
  have fixed : A.map (square two) = A := by
    ext x y
    change D x (c y) * D x (c y) = D x (c y)
    rcases bits x (c y) with h | h <;> simp [h]
  have ones : cof A = 1 := by
    funext j
    have live : cof A j ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (all _ (hc.comp (Fin.succAbove_right_injective (p := j))))
    have eq := map_cof A (square two) j
    rw [fixed] at eq
    exact mul_left_cancel₀ live (eq.trans (mul_one _).symm)
  simpa [dotProduct,A] using (show A i ⬝ᵥ (1 : Row a K) = 0 by
    rw [← ones,annihilates])

theorem odd_of_two (two : (2 : K) = 0) (h : Cube K a n) (wide : a < n) :
    Odd a := by
  obtain ⟨D,⟨i,hi⟩,bits,all⟩ := h
  have sum := relation two bits all (Fin.castLE_injective (Nat.succ_le_of_lt wide)) i
  rcases Nat.even_or_odd a with ⟨k,hk⟩ | odd
  · rw [← two_mul] at hk
    simp [hi,hk,two] at sum
  exact odd

end Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
