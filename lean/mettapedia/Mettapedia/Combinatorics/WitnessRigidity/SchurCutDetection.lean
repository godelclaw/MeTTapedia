import Mettapedia.Combinatorics.WitnessRigidity.SchurCutRank

/-!
# A new direction is witnessed by a function that vanishes on the previous sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}

def Detect (A : Code I) (s : Finset I) (i : I) := ∃ x ∈ cut A s, x i ≠ 0

theorem Detect.shrink (h : Detect A t i) (st : s ⊆ t) : Detect A s i := by
  obtain ⟨x,hx,ne⟩ := h
  exact ⟨x,cut_anti A st hx,ne⟩

theorem Detect.fresh (h : Detect A s i) : i ∉ s := by
  obtain ⟨x,hx,ne⟩ := h
  exact fun m => ne ((mem_cut.mp hx).2 i m)

theorem Detect.mul (h : Detect A s i) (k : Detect B t i) : Detect (A*B) (s ∪ t) i := by
  obtain ⟨x,hx,ne⟩ := h
  obtain ⟨y,hy,n⟩ := k
  obtain ⟨a,u⟩ := mem_cut.mp hx
  obtain ⟨b,v⟩ := mem_cut.mp hy
  refine ⟨x*y,mem_cut.mpr ⟨mul_mem_mul a b,?_⟩,mul_ne_zero ne n⟩
  intro j hj
  rcases mem_union.mp hj with m | m
  · rw [Pi.mul_apply,u j m,zero_mul]
  rw [Pi.mul_apply,v j m,mul_zero]

theorem cut_insert (A : Code I) (s : Finset I) (i : I) :
    cut A (insert i s) = cut (cut A s) {i} := by
  rw [cut_cut,union_comm,singleton_union]

theorem Detect.strict (h : Detect A s i) : cut A (insert i s) < cut A s := by
  obtain ⟨x,hx,ne⟩ := h
  exact lt_of_le_not_ge (cut_anti A (subset_insert _ _)) fun le =>
    ne ((mem_cut.mp (le hx)).2 _ (mem_insert_self _ _))

theorem same_cut (h : ¬Detect A s i) : cut A (insert i s) = cut A s := by
  refine le_antisymm (cut_anti A (subset_insert _ _)) ?_
  intro x hx
  rw [cut_insert]
  exact mem_cut.mpr ⟨hx,by simpa using (by_contra fun ne => h ⟨x,hx,ne⟩ : x i = 0)⟩

variable [Fintype I]

theorem detect_iff : Detect A s i ↔ dim A s < dim A (insert i s) := by
  have d := short A s
  have e := short A (insert i s)
  constructor
  · intro h
    have le : Rank (cut A (insert i s)) < Rank (cut A s) := finrank_lt_finrank_of_lt h.strict
    omega
  intro le
  by_contra no
  rw [same_cut no] at e
  omega

theorem dim_insert_le (A : Code I) (s : Finset I) (i : I) :
    dim A (insert i s) ≤ dim A s + 1 := by
  rw [← singleton_union,union_comm,dim_union]
  exact Nat.add_le_add_left (by simpa using dim_card (cut A s) {i}) _

theorem Detect.gain (h : Detect A s i) : dim A (insert i s) = dim A s + 1 :=
  le_antisymm (dim_insert_le A s i) (detect_iff.mp h)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
