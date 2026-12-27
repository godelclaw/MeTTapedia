import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftMass

/-!
# Positive column sums on the opposite triangle

A mask of eight Booleans specifies the entire row set. The full graph
and three triangles through the labelled vertex are the only surviving
slopes. Every residual first-bit triple remains available to Bob.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

abbrev Slice := E × U

def residual (x : U) (y : Slice) : ℤ :=
  weight y.1 (bd (y.2 ^^^ (x &&& y.1.2)))

def bill (a : U → Bool) (t : E) : ℤ :=
  oct fun q => max (oct fun x => if a x then residual x (t,q) else 0) 0

def sparse (a : U → Bool) : ℤ :=
  bill a (7,7) + (bill a (6,1) + (bill a (5,2) + bill a (3,4)))

theorem vanish (a : U → Bool) (t : E) (h : t ∉ ({(7,7),(6,1),(5,2),(3,4)} : Finset E)) :
    bill a t = 0 := by
  have none : ∀ (u : E) (x q : U), u ≠ (7,7) → u ≠ (6,1) → u ≠ (5,2) →
      u ≠ (3,4) → residual x (u,q) = 0 := by decide +kernel
  simp only [mem_insert,mem_singleton,not_or] at h
  have e := fun x q => none t x q h.1 h.2.1 h.2.2.1 h.2.2.2
  simp [bill,oct,e]

theorem reduce (A : Finset U) :
    (∑ y : Slice, max (∑ x ∈ A, residual x y) 0) = sparse (fun x => decide (x ∈ A)) := by
  let a := fun x => decide (x ∈ A)
  have e (t : E) : (∑ q : U, max (∑ x ∈ A, residual x (t,q)) 0) = bill a t := by
    unfold bill
    simp_rw [← eight]
    simp [a,sum_ite_mem]
  rw [Fintype.sum_prod_type]
  simp_rw [e]
  rw [← sum_subset (subset_univ ({(7,7),(6,1),(5,2),(3,4)} : Finset E))
    (fun t _ h => vanish a t h)]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
