import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionCells
import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsPrimitive

/-!
# Why one spare column prevents any extra constant row

A relation preserved by every specialization of a row would remain
true if that row read a single coordinate outside a nonzero minor.
The cofactor on that coordinate detects the minor.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {A : Table r J (Poly σ K)} {v : J → Poly σ K}

theorem specialize_member (h : Member A v) (f : Poly σ K →+* Poly σ K)
    (fixed : A.map f = A) : Member A (f ∘ v) := by
  intro c
  have eq := congrArg f (h c)
  simp only [dotProduct,map_sum,map_mul,map_zero,map_cof,← submatrix_map,fixed] at eq
  exact eq

theorem spare [Fintype J] (wide : r < Fintype.card J) (large : Large A)
    (all : ∀ k : J, Member A (fun l => if l = k then 1 else 0)) : False := by
  obtain ⟨j,hj⟩ := large
  obtain ⟨k,hk⟩ : ∃ k, ∀ i, j i ≠ k := by
    by_contra! h
    have le := Fintype.card_le_of_surjective j h
    rw [Fintype.card_fin] at le
    exact wide.not_ge le
  apply hj
  have e := all k (Fin.cons k j)
  rw [dotProduct,Fin.sum_univ_succ] at e
  simpa [hk,WideMinors.root] using e

variable {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K}

theorem closed [Fintype J] (wide : r < Fintype.card J) (large : Large (hybrid s D)) :
    Closed (hybrid s D) s (hybrid s D) := by
  rintro _ ⟨v,rfl⟩ mem i hi big
  let T := (hybrid s D).updateRow i (C ∘ v)
  have sub : Within T (hybrid s D) := by
    intro l
    by_cases h : l = i
    · subst l; rw [show T i = C ∘ v from updateRow_self]; exact mem
    rw [show T l = hybrid s D l from updateRow_ne h]
    exact WideMinors.reflexive _ _
  have row : Member T (hybrid s D i) :=
    (sub.same large big).mp (WideMinors.reflexive _ _)
  apply spare wide (show Large T from big)
  intro k
  let f : Poly (Labels r J) K →+* Poly (Labels r J) K :=
    eval₂Hom C (fun p => if p.1 = i then if p.2 = some k then 1 else 0 else X p)
  have fixed : T.map f = T := by
    apply Matrix.ext
    intro l t
    rw [Matrix.map_apply]
    by_cases h : l = i
    · subst l; simp [T,f]
    by_cases hl : l ∈ s <;> simp [T,h,hybrid,hl,f]
  have at_i : f ∘ hybrid s D i = (fun l => if l = k then 1 else 0) := by
    funext l
    simp [hybrid,hi,f]
  rw [← at_i]
  exact specialize_member row f fixed

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
