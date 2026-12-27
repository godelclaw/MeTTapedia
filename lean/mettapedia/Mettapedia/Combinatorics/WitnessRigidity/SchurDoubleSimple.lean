import Mettapedia.Combinatorics.WitnessRigidity.SchurDoubleUnique

/-!
# One factor distinguishes every pair of columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem no_collision (a : 1 ∈ A) (no : ∀ s, ¬Collision A s) : Function.Injective (column A) := by
  intro i j eq
  by_contra ne
  exact no _ (collision_of_twin a ne (twin_iff.mpr eq))

theorem Shortest.simple_of (p : Shortest o w A B C D E) (h : Collision A s) (f : Free B s) :
    Function.Injective (column B) := by
  apply no_collision p.b.one
  intro t k
  exact k.not_free ((p.shared_pair h k) ▸ f)

theorem Shortest.simple (p : Shortest o w A B C D E) :
    ∃ P Q R S T, Shortest o w P Q R S T ∧ Function.Injective (column P) := by
  by_cases col : ∃ s, Collision A s
  · obtain ⟨s,h⟩ := col
    rcases p.varies h with f | f | f | f
    · exact ⟨_,_,_,_,_,p.swap,p.simple_of h f⟩
    · exact ⟨_,_,_,_,_,p.left.swap,p.left.simple_of h f⟩
    · exact ⟨_,_,_,_,_,p.right.left.swap,p.right.left.simple_of h f⟩
    exact ⟨_,_,_,_,_,p.last.right.left.swap,p.last.right.left.simple_of h f⟩
  exact ⟨_,_,_,_,_,p,no_collision p.a.one (not_exists.mp col)⟩

theorem Shortest.delete_one (p : Shortest o w A B C D E) (h : Collision A s) (hi : i ∈ s)
    (t : Finset I) : Set.InjOn (column A) (t.erase i) ∧ Set.InjOn (column B) (t.erase i) := by
  have good (X : Code I) (one : 1 ∈ X) (all : ∀ u, Collision X u → s = u) :
      Set.InjOn (column X) (t.erase i) := by
    intro j hj k hk e
    by_contra ne
    have eq := all _ (collision_of_twin one ne (twin_iff.mpr e))
    rw [eq] at hi
    rcases mem_insert.mp hi with rfl | m
    · exact notMem_erase i t hj
    exact (mem_erase.mp hk).1 (mem_singleton.mp m).symm
  exact ⟨good A p.a.one (fun _ => p.same h),good B p.b.one (fun _ => p.shared_pair h)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
