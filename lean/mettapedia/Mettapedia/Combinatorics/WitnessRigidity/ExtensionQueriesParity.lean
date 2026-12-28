import Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Parity of subfamilies covering a prescribed set of labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

noncomputable section

variable {R : Type*} [CommRing R] [CharP R 2]

omit [DecidableEq V] [Fintype V] [Fintype W] in
theorem join (y : W) (t b : Finset W) (r : R) :
    (if t = b then r else 0) + (if t.erase y = b then r else 0) =
      if t = insert y b then r else 0 := by
  by_cases hy : y ∈ t
  · have hh : t = insert y b ↔ t = b ∨ t.erase y = b := by
      constructor
      · rintro rfl
        by_cases hb : y ∈ b
        · exact Or.inl (insert_eq_of_mem hb)
        · exact Or.inr (erase_insert hb)
      rintro (rfl | rfl)
      · exact (insert_eq_of_mem hy).symm
      · exact (insert_erase hy).symm
    have hn : t ≠ t.erase y := fun he => notMem_erase y t (he ▸ hy)
    split_ifs <;> grind
  have hh : t ≠ insert y b := fun he => hy (he.symm ▸ mem_insert_self _ _)
  rw [erase_eq_of_notMem hy,CharTwo.add_self_eq_zero,ite_eq_right hh]

omit [Fintype V] [Fintype W] in
theorem parity (g : V → W) (s : Finset V) (t : Finset W) (r : R) :
    (∑ a ∈ s.powerset, if t ⊆ a.image g then r else 0) =
      if t = s.image g then r else 0 := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp
    split_ifs <;> simp_all
  | @insert x s hx ih =>
    rw [sum_powerset_insert hx,ih,image_insert]
    simp only [image_insert,subset_insert_iff,ih]
    exact join _ _ _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueries
