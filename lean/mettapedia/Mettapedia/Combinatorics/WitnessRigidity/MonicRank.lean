import Mettapedia.Combinatorics.WitnessRigidity.MonicMinor
import Mettapedia.Combinatorics.WitnessRigidity.LaurentClasses

/-!
# Rank two forces one side to have at most two projective classes

The statement holds simultaneously for every characteristic. The
auxiliary implication for a vanishing minor uses only that the
matrix has rank at most two and has no zero entries.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Monic
open Matrix Laurent

variable {F I H R J : Type*} [Field F] [Finite R] [Fintype J]

theorem pair_ne {A : Matrix R J F} (nz : ∀ r j, A r j ≠ 0) (rank : A.rank ≤ 2)
    {r : I → R} {s : H → J} (rows : Distinct Aᵀ r) (cols : Distinct A s)
    {x y : I} (ne : x ≠ y) {i j : H} (ij : i ≠ j) :
    A (r x) (s i) * A (r y) (s j) ≠ A (r x) (s j) * A (r y) (s i) := by
  intro eq
  let t := A (r x) (s i) / A (r x) (s j)
  let S := {v | A v (s i) = t * A v (s j)}
  have low : height A S < 2 := (cols.drop ij t (fun _ hv => hv)).trans_le rank
  have hx : r x ∈ S := (div_mul_cancel₀ _ (nz (r x) (s j))).symm
  have hy : r y ∈ S := by
    change A (r y) (s i) = _ / _ * _
    rw [div_mul_eq_mul_div, eq_div_iff (nz _ _), eq, mul_comm]
  apply rows _ _ ne (A (r x) (s j) / A (r y) (s j))
  intro k
  let B := A.submatrix (fun v : S => v.val) id
  let C := B.submatrix ![⟨r x,hx⟩,⟨r y,hy⟩] ![k,s j]
  have zero : C.det = 0 := by
    by_contra h
    have big := (rank_of_det_ne_zero h).symm.trans_le (rank_submatrix_le B _ _)
    exact low.not_ge ((Fintype.card_fin 2).symm.trans_le big)
  rw [det_fin_two, sub_eq_zero] at zero
  rw [transpose_apply, transpose_apply, div_mul_eq_mul_div, eq_div_iff (nz _ _)]
  exact zero

variable (K : Type*) [Field K] {Γ : Type*} [AddCommGroup Γ] [IsAddTorsionFree Γ] [UniqueSums Γ]
  {u : R → J → Γ}

theorem opposed (rank : (matrix K u).rank ≤ 2)
    {r : Fin 3 → R} {s : Fin 3 → J}
    (rows : Distinct (matrix K u)ᵀ r) (cols : Distinct (matrix K u) s) :
    False := by
  have free : NoTie (fun x i => u (r x) (s i)) := by
    intro x y ne i j ij e
    apply pair_ne (A := matrix K u) (fun v t => entry_ne K (u v t)) rank rows cols ne ij
    simp only [matrix, of_apply, ← entry_add]
    exact congrArg (entry K) e
  have det : ((matrix K u).submatrix r s).det ≠ 0 := minor_ne K free
  have le := (rank_submatrix_le (matrix K u) r s).trans rank
  rw [rank_of_det_ne_zero det, Fintype.card_fin] at le
  omega

theorem rank_two (rank : (matrix K u).rank ≤ 2) :
    (¬ ∃ r : Fin 3 → R, Distinct (matrix K u)ᵀ r) ∨
    (¬ ∃ s : Fin 3 → J, Distinct (matrix K u) s) := by
  by_cases h : ∃ r : Fin 3 → R, Distinct (matrix K u)ᵀ r
  · obtain ⟨r, hr⟩ := h
    exact .inr fun ⟨_,hs⟩ => opposed K rank hr hs
  · exact .inl h

end Mettapedia.Combinatorics.WitnessRigidity.Monic
