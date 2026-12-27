import Mettapedia.Combinatorics.WitnessRigidity.SchurRepeatSmall

/-!
# One full-support contraction and a short fibre in its complement
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem full_cut (one : 1 ∈ A) (i : I) :
    ∃ x ∈ A, x i = 0 ∧ ∀ j ∈ (Cell A i)ᶜ, x j ≠ 0 := by
  let p : ↥((Cell A i)ᶜ : Finset I) → Code I := fun j => (LinearMap.proj j.val).ker
  have proper (j) : ¬cut A {i} ≤ p j := by
    have d : ¬Twin A j.val i :=
      fun h => mem_compl.mp j.property (mem_cell.mpr h.symm)
    obtain ⟨x,hx,n⟩ := (not_twin one).mp d
    exact fun inc => n (inc hx)
  obtain ⟨x,hx,r⟩ := avoid p proper
  obtain ⟨m,z⟩ := mem_cut.mp hx
  exact ⟨x,m,z i (mem_singleton_self _),fun j hj => r ⟨j,hj⟩⟩

theorem Shape.fiber (a : Shape A o) (hi : i ≠ o) (big : 2 ≤ (Cell A i).card) :
    ∃ g ∈ A, g i = 0 ∧
      let s := (Cell A i)ᶜ.filter fun j => g j = 0
      s.Nonempty ∧ s ⊆ Ordinary o ∧ s.card ≤ 2 := by
  obtain ⟨v,h⟩ := a.chart
  obtain ⟨j,hj,diff⟩ := a.out h i
  have jo := ordinary_iff.mp hj
  obtain ⟨g,hg,nz⟩ := h.cross hi jo diff
  obtain ⟨m,z⟩ := mem_cut.mp hg
  have gi := z i (by simp)
  have out : j ∉ Cell A i := fun e => diff ((h.twin hi jo).mp (mem_cell.mp e)).1
  let s := (Cell A i)ᶜ.filter fun k => g k = 0
  have st : s ⊆ Ordinary o := fun k hk =>
    ordinary_iff.mpr (fun e => nz (e ▸ (mem_filter.mp hk).2))
  refine ⟨g,m,gi,⟨j,mem_filter.mpr ⟨mem_compl.mpr out,z j (by simp)⟩⟩,st,?_⟩
  have d : Disjoint (Cell A i) s :=
    disjoint_left.mpr fun _ l r => mem_compl.mp (mem_filter.mp r).1 l
  have kill : Detect A (Cell A i ∪ s) o := by
    refine ⟨g,mem_cut.mpr ⟨m,?_⟩,nz⟩
    intro k hk
    rcases mem_union.mp hk with f | f
    · exact ((mem_cell.mp f).symm g m).trans gi
    exact (mem_filter.mp f).2
  have room := a.room _ (union_subset (a.cell hi) st) kill
  rw [card_union_of_disjoint d] at room
  have le := a.few
  change s.card ≤ 2
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
