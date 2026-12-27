import Mettapedia.Combinatorics.WitnessRigidity.ArrayWidthFour
import Mettapedia.Combinatorics.WitnessRigidity.ArrayWidthBinary

/-!
# A sharp bound on extra columns outside one affine circuit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
open Finset Matrix WideMinors GenericCompletion SharpPairs DisjointCosets ReachableRows BooleanEndpoint
open scoped Classical

variable {K J : Type*} {r a n : ℕ}

variable [Field K] {B : Table a (Fin n) K} {j : Fin (a+1) → Fin n}

theorem confined (two : (2:K) = 0) (bits : ∀ i, binary (B i))
    (target : IndependentColumns (B.submatrix id j)) :
    Local (normal B (j ∘ Fin.succ)) j := by
  intro i k l li lk
  let N := normal B (j ∘ Fin.succ)
  have read (u) (away : l ≠ u) : extended N u (j l) = if l = 0 then 1 else 0 := by
    cases l using Fin.cases with
    | zero =>
      cases u using Fin.cases with
      | zero => exact (away rfl).elim
      | succ u => exact (at_zero two bits target u).trans (ite_eq_left rfl).symm
    | succ p =>
      rw [ite_eq_right p.succ_ne_zero]
      cases u using Fin.cases with
      | zero => rfl
      | succ u =>
        exact (identity (pivot target) u p).trans
          (ite_eq_right (fun e => away (congrArg Fin.succ e.symm)))
  exact (read i li).trans (read k lk).symm

theorem single (two : (2:K) = 0) (large : 3 ≤ a) (test : ArrayTest K a j) :
    n ≤ a+2 := by
  obtain ⟨_,inj,B,one,bits,target,span⟩ := test
  obtain ⟨h,hh⟩ := one (by omega)
  have live := pivot (B := B) (j := j) target
  let s := (univ.image j)ᶜ
  have max : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact outside two large (bits_normal two bits live)
      (Spans.normal span live) (confined two bits target) inj
      (by simpa [s] using hx) (by simpa [s] using hy)
      (by rw [sum_one live hh]; exact one_ne_zero)
  simp only [s,card_compl,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at max
  omega

end Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
