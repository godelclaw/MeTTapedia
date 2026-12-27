import Mettapedia.Combinatorics.WitnessRigidity.CommonItemRestriction

/-!
# A lower bound for disjoint accepting boxes from the pair sections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I J U : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  {A : J → I → Letter U → Prop} {t : Finset J}

variable [Nontrivial I]

theorem pair_average (a : ℕ) (n : I → ℕ)
    (h : ∀ i j, i ≠ j → 2 * a ≤ n i + n j) :
    Fintype.card I * a ≤ ∑ i, n i := by
  have e : Fintype.card I * a = ∑ _ : I, a := by simp
  rw [e]
  by_cases ok : ∀ i, a ≤ n i
  · exact sum_le_sum (fun i _ => ok i)
  push Not at ok
  obtain ⟨i,hi⟩ := ok
  obtain ⟨j,hj⟩ := exists_ne i
  let s := (univ.erase i).erase j
  have u : ∑ _ ∈ s, a ≤ ∑ k ∈ s, n k := by
    refine sum_le_sum fun k hk => ?_
    have b := h k i (mem_erase.mp (mem_erase.mp hk).2).1
    omega
  have decomp (f : I → ℕ) : ∑ k, f k = (∑ k ∈ s, f k) + f j + f i := by
    rw [← sum_erase_add _ f (mem_univ i),← sum_erase_add _ f
      (show j ∈ univ.erase i from mem_erase.mpr ⟨hj,mem_univ _⟩)]
  rw [decomp (fun _ => a),decomp n]
  have b := h i j hj.symm
  omega

/-- For at least two players and one or more items. The bound is exact if
either there are two players or there are at most two items. -/
theorem disjoint_lower {m : ℕ} (size : Fintype.card U = m+1)
    (h : Tiles hit univ t A) : Fintype.card I * (2^m - 1) + 1 ≤ t.card := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨n,e,pairs⟩ := charges h
  rw [← e]
  apply Nat.add_le_add_right
  apply pair_average
  intro i j ne
  have b := pairs i j ne
  rw [size,pow_succ] at b
  omega

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
