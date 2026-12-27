import Mettapedia.Combinatorics.WitnessRigidity.VertexLiftStar

/-!
# Column prices on the opposite triangle

For a fixed star slope s the only relevant slopes on the remaining
three edges are s and its complement. At most 16 columns contribute.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexLift
open Finset SignedSearch ClauseLift
open scoped Classical

noncomputable section

def kernel (s : U) (x : U) (y : E) :=
  cost (s,y.1) (bd (y.2 ^^^ (x &&& y.1)))

def part (s d : U) (a : U → Bool) : ℤ :=
  oct fun q => max (oct fun x => if a x then kernel s x (d,q) else 0) 0

def due (s : U) (a : U → Bool) := part s s a + part s (s ^^^ 7) a

theorem none (a : U → Bool) (s d : U) (g : d ≠ s) (h : d ≠ s ^^^ 7) :
    part s d a = 0 := by
  have n : ∀ s d x q : U, d ≠ s → d ≠ s ^^^ 7 → kernel s x (d,q) = 0 := by decide +kernel
  have e := fun x q => n s d x q g h
  simp [part,oct,e]

theorem cut (s : U) (A : Finset U) :
    (∑ y : E, max (∑ x ∈ A, kernel s x y) 0) = due s (fun x => decide (x ∈ A)) := by
  let a := fun x => decide (x ∈ A)
  have e (d : U) : (∑ q : U, max (∑ x ∈ A, kernel s x (d,q)) 0) = part s d a := by
    unfold part
    simp_rw [← eight]
    simp [a,sum_ite_mem]
  rw [Fintype.sum_prod_type]
  simp_rw [e]
  have z (d : U) (_ : d ∈ (univ : Finset U)) (h : d ∉ ({s,s ^^^ 7} : Finset U)) :
      part s d a = 0 := by
    simp only [mem_insert,mem_singleton,not_or] at h
    exact none a s d h.1 h.2
  have ne : ∀ s : U, s ∉ ({s ^^^ 7} : Finset U) := by decide +kernel
  rw [← sum_subset (subset_univ ({s,s ^^^ 7} : Finset U)) z,sum_insert (ne s),sum_singleton]
  rfl

theorem all_prices : ∀ s : U, ∀ b c d e f g h i : Bool, due s (bits b c d e f g h i) ≤ fee s := by
  decide +kernel

theorem prices (s : U) (A : Finset U) :
    (∑ y : E, max (∑ x ∈ A, kernel s x y) 0) ≤ fee s := by
  let a := fun x => decide (x ∈ A)
  have e : bits (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) = a := by
    funext x
    fin_cases x <;> rfl
  rw [cut]
  change due s a ≤ fee s
  rw [← e]
  exact all_prices ..

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexLift
