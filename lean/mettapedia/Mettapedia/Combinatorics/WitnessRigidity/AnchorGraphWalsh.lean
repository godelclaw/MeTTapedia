import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphTensor

/-!
# Walsh orthogonality on arbitrary finite bit planes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} [Fintype I] {y z : Bits I}

def sign (a b : Bool) : ℤ := if a && b then -1 else 1

def walsh (m y : Bits I) := ∏ i, sign (m i) (y i)

@[simp] theorem trivial_character (y : Bits I) : walsh (origin I) y = 1 := by
  simp [walsh,sign,origin]

@[simp] theorem character_zero (y : Bits I) : walsh y (origin I) = 1 := by
  simp [walsh,sign,origin]

theorem walsh_add (m y z : Bits I) :
    walsh m (add y z) = walsh m y * walsh m z := by
  unfold walsh
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold add
  cases m i <;> cases y i <;> cases z i <;> decide

theorem walsh_sum (y : Bits I) :
    ∑ m, walsh m y = if y = origin I then (Fintype.card (Bits I) : ℤ) else 0 := by
  by_cases hh : y = origin I
  · subst y
    simp
  rw [ite_eq_right hh]
  unfold walsh
  rw [← Fintype.prod_sum (fun i a => sign a (y i))]
  have hn : ∃ i, y i = true := by
    by_contra! h
    exact hh (funext fun i => Bool.eq_false_iff.mpr (h i))
  obtain ⟨i,hi⟩ := hn
  exact prod_eq_zero (mem_univ i) (by simp [hi,sign])

omit [Fintype I] in
theorem zero_iff {y z : Bits I} : add y z = origin I ↔ y = z :=
  ⟨fun h => add_cancel z (h.trans (add_self z).symm),fun h => h ▸ add_self _⟩

theorem orthogonal (y z : Bits I) : ∑ m, walsh m y * walsh m z =
    if y = z then (Fintype.card (Bits I) : ℤ) else 0 := by
  simp_rw [← walsh_add,walsh_sum,zero_iff]

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
