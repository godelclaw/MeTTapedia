import Mettapedia.Combinatorics.WitnessRigidity.SchurTripleExclude

/-!
# A pair of positions is either separated or collapsed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

structure Collision (A : Code I) (s : Finset I) : Prop where
  two : s.card = 2
  low : dim A s ≤ 1

omit [Fintype I] in
theorem pair_cases (s : Finset I) (two : s.card = 2) (A : Code I) :
    Free A s ∨ Collision A s := by
  by_cases low : dim A s ≤ 1
  · exact .inr ⟨two,low⟩
  exact .inl (le_antisymm (dim_card _ _) (by omega))

omit [Fintype I] in
theorem Collision.not_free (h : Collision A s) : ¬Free A s := by
  intro f
  have cmp := h.low
  rw [f,h.two] at cmp
  omega

theorem Collision.same (h : Collision A s) (one : 1 ∈ A) (hi : i ∈ s) (hj : j ∈ s) :
    Twin A i j := twin_of_dim one h.low hi hj

theorem Collision.part (h : Collision A s) (one : 1 ∈ A) : SchurCode.part A s = 1 :=
  part_of_one one h.low

theorem Collision.eq (h : Collision A s) (p : Shortest o w A B C D E) (hi : i ∈ s) :
    s = Cell A i :=
  eq_of_subset_of_card_le (fun _ m => mem_cell.mpr (h.same p.a.one hi m))
    (h.two.symm ▸ p.double i)

theorem Collision.sub (h : Collision A s) (a : Letter A o) : s ⊆ Ordinary o := by
  obtain ⟨i,j,n,e⟩ := card_eq_two.mp h.two
  have ij := h.same a.one (show i ∈ s by simp [e]) (show j ∈ s by simp [e])
  rw [e]
  apply insert_subset _ (singleton_subset_iff.mpr _)
  · rw [ordinary_iff]
    rintro rfl
    exact a.distinct n.symm ij.symm
  rw [ordinary_iff]
  rintro rfl
  exact a.distinct n ij

theorem Collision.disjoint (h : Collision A s) (k : Collision A t)
    (p : Shortest o w A B C D E) (ne : s ≠ t) : Disjoint s t :=
  disjoint_left.mpr fun _ m n => ne ((h.eq p m).trans (k.eq p n).symm)

theorem collision_of_twin (one : 1 ∈ A) (ne : i ≠ j) (h : Twin A i j) :
    Collision A {i,j} := by
  have no := mt (not_twin one).mpr (not_not.mpr h)
  refine ⟨card_eq_two.mpr ⟨i,j,ne,rfl⟩,?_⟩
  rw [dim_eq_of_depend no,single (Full.of_one one),card_singleton]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
