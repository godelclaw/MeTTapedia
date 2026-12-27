import Mettapedia.Combinatorics.WitnessRigidity.ArrayWidthNormalize

/-!
# Binary coordinates on a selection with one extra column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
open Finset Matrix WideMinors GenericCompletion SharpPairs DisjointCosets ReachableRows BooleanEndpoint
open scoped Classical

variable {K J : Type*} {r a n : ℕ}

variable [Field K] {B : Table a (Fin n) K} {j : Fin (a+1) → Fin n}

theorem bits_normal {c : Fin a → Fin n} (two : (2 : K) = 0)
    (bits : ∀ i, binary (B i)) (live : minors B c ≠ 0) (i : Fin a) :
    binary (normal B c i) := by
  have fixed : B.map (square two) = B := by
    ext x y
    change B x y * B x y = B x y
    rcases bits x y with h | h <;> simp [h]
  have eq := congrArg (fun M => M.map (square two)) (coordinates live)
  simp only [Matrix.map_mul,← submatrix_map,fixed] at eq
  have same : (normal B c).map (square two) = normal B c := by
    have e := congrArg (fun M => (B.submatrix id c)⁻¹ * M) eq
    rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr live)] at e
    exact e
  intro x
  by_cases zero : normal B c i x = 0
  · exact .inl zero
  refine .inr (mul_left_cancel₀ zero ?_)
  rw [mul_one]
  exact congrArg (fun M => M i x) same

theorem pivot (target : IndependentColumns (B.submatrix id j)) :
    minors B (j ∘ Fin.succ) ≠ 0 :=
  target Fin.succ (Fin.succ_injective a)

theorem at_zero (two : (2 : K) = 0) (bits : ∀ i, binary (B i))
    (target : IndependentColumns (B.submatrix id j)) (i : Fin a) :
    normal B (j ∘ Fin.succ) i (j 0) = 1 := by
  have live := pivot target
  let N := normal B (j ∘ Fin.succ)
  have spark : IndependentColumns (N.submatrix id j) := by
    intro k hk
    exact preserves live (j ∘ k) (target k hk)
  have bit (l) : binary (N.submatrix id j l) :=
    fun x => bits_normal two bits live l (j x)
  have sum := BooleanEndpoint.relation two bit spark Function.injective_id i
  rw [Fin.sum_univ_succ] at sum
  change N i (j 0) + ∑ l, N i ((j ∘ Fin.succ) l) = 0 at sum
  simp only [N,identity live] at sum
  have eq : (1:K) + 1 = 0 := by rwa [one_add_one_eq_two]
  simpa using sum.trans eq.symm

end Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
