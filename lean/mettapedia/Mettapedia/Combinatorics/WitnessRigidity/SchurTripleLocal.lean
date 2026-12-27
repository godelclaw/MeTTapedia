import Mettapedia.Combinatorics.WitnessRigidity.SchurRepeatSix

/-!
# A product of dimension at most two is already visible in a factor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem part_one (one : 1 ∈ A) (s : Finset I) : 1 ∈ part A s := ⟨_,one,rfl⟩

omit [Fintype I] in
theorem part_constant (one : 1 ∈ A) (constant : ∀ i ∈ s, ∀ j ∈ s, Twin A i j) :
    part A s = 1 := by
  apply le_antisymm _ (Submodule.one_le.mpr (part_one one _))
  rintro _ ⟨x,hx,rfl⟩
  rw [Submodule.one_eq_span]
  apply mem_span_singleton.mpr
  rcases s.eq_empty_or_nonempty with h | ⟨j,hj⟩
  · exact ⟨0,funext fun i => False.elim (by have m := i.property; simp [h] at m)⟩
  exact ⟨x j,funext fun i => by
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact constant j hj i i.property x hx⟩

theorem part_of_one (one : 1 ∈ A) (small : dim A s ≤ 1) : part A s = 1 :=
  part_constant one (fun _ hi _ hj => twin_of_dim one small hi hj)

theorem part_cell (one : 1 ∈ A) (i : I) : part A (Cell A i) = 1 :=
  part_constant one (fun _ hi _ hj => (mem_cell.mp hi).symm.trans (mem_cell.mp hj))

theorem part_factor (a : 1 ∈ A) (b : 1 ∈ B) (small : dim (A*B) s ≤ 2) :
    part (A*B) s = part A s ∨ part (A*B) s = part B s := by
  by_cases low : dim A s ≤ 1
  · exact Or.inr (by rw [part_mul,part_of_one a low,one_mul])
  exact Or.inl (same (map_mono (left_sub b A))
    (show dim (A*B) s ≤ dim A s by omega)).symm

theorem Shortest.free (p : Shortest o w A B C D E) (hi : i ≠ o) :
    Free (B*C*(D*E)) (Cell A i) := by
  have n : o ∉ Cell A i := fun m => p.a.distinct hi (mem_cell.mp m)
  have f := p.circuit.free n
  unfold Free dim at f ⊢
  rw [part_mul,part_cell p.a.one,one_mul] at f
  rwa [mul_assoc B C]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
