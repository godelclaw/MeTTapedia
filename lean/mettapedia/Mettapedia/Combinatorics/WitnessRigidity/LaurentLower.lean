import Mettapedia.Combinatorics.WitnessRigidity.LaurentThree
import Mathlib.Combinatorics.Pigeonhole

/-!
# A capacity bound for rank-two parts

Suppose rows are projectively distinct and no ratio of two selected
columns takes any value more than b times. A part of rank at most
two then contains at most max(2,b) rows. Indeed, a larger part
would retain three distinct column directions and collapse to at
most two row directions.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Finset Matrix

variable {Γ R J : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Fintype R] [Fintype J] {u : R → J → Γ} {b k : ℕ}

def Separated (u : R → J → Γ) :=
  ∀ r q, r ≠ q → ∃ i j, u r i + u q j ≠ u r j + u q i

def Frequency (u : R → J → Γ) (b : ℕ) :=
  ∀ i j, i ≠ j → ∀ r, (univ.filter fun q => u q i - u q j = u r i - u r j).card ≤ b

omit [Fintype R] in
theorem Separated.injective (sep : Separated u) (tag : R → Fin k)
    (low : ∀ i, height (matrix u) {r | tag r = i} ≤ 1) : Function.Injective tag := by
  intro r q e
  by_contra ne
  obtain ⟨i,j,h⟩ := sep r q ne
  let S := {v | tag v = tag q}
  let a : Fin 2 → S := ![⟨r,e⟩,⟨q,rfl⟩]
  let M := (matrix u).submatrix (fun v : S => v.val) id
  have det : (M.submatrix a ![i,j]).det ≠ 0 := by
    rw [det_fin_two, sub_ne_zero]
    change term (u r i) * term (u q j) ≠ term (u r j) * term (u q i)
    rw [← term_add, ← term_add]
    exact term_injective.ne h
  have small := (rank_submatrix_le M a ![i,j]).trans (low (tag q))
  rw [rank_of_det_ne_zero det, Fintype.card_fin] at small
  omega

omit [Fintype J] in
theorem Frequency.apart (freq : Frequency u b) (S : Set R) [Fintype S]
    (large : b < Fintype.card S) :
    Distinct (matrix (fun v : S => u v.val)) id := by
  classical
  intro i j ne z hz
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt large)
  let d := u r i - u r j
  have he : z = term d := by
    apply mul_right_cancel₀ (term_ne (u r j))
    exact (hz r).symm.trans (term_ratio rfl)
  let hits := univ.filter fun q => u q i - u q j = d
  have mem (q : S) : q.val ∈ hits := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply sub_eq_iff_eq_add.mpr
    apply term_injective
    rw [term_add, ← he]
    exact hz q
  have le := Fintype.card_le_of_injective (fun q : S => (⟨q.val, mem q⟩ : ↥hits))
    (fun _ _ h => Subtype.ext (congrArg (fun z : ↥hits => z.val) h))
  rw [Fintype.card_coe] at le
  exact large.not_ge (le.trans (freq i j ne r))

theorem capacity (sep : Separated u) (freq : Frequency u b) (three : Fin 3 ↪ J)
    (S : Set R) [Fintype S] (low : height (matrix u) S ≤ 2) :
    Fintype.card S ≤ max 2 b := by
  by_contra! h
  have sep' : Separated (fun v : S => u v.val) :=
    fun r q ne => sep _ _ (fun e => ne (Subtype.ext e))
  have apart := freq.apart S ((le_max_right _ _).trans_lt h)
  let A := matrix (fun v : S => u v.val)
  have cut : Distinct A three := fun i j ne => apart _ _ (three.injective.ne ne)
  have lt : (A.submatrix id three).rank < Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    exact (rank_submatrix_le A id three).trans_lt (Nat.lt_succ_of_le low)
  obtain ⟨tag, small⟩ := from_selection (k := 2) (d := 1) cut lt low (by decide)
  have n := Fintype.card_le_of_injective tag (sep'.injective tag small)
  rw [Fintype.card_fin] at n
  exact h.not_ge (n.trans (le_max_left _ _))

theorem lower (sep : Separated u) (freq : Frequency u b) (three : Fin 3 ↪ J)
    (plane : Partition (matrix u) 2 k) : Fintype.card R ≤ k * max 2 b := by
  classical
  obtain ⟨tag, low⟩ := plane
  by_contra! bad
  obtain ⟨i,hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card tag
    (n := max 2 b) (by rwa [Fintype.card_fin])
  have t := capacity sep freq three _ (low i)
  rw [Fintype.card_subtype] at t
  exact hi.not_ge t

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
