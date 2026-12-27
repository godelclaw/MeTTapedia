import Mettapedia.Combinatorics.WitnessRigidity.SchurCutSites

/-!
# Removing two columns in general position
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

/-- A projective plane code in linear general position on the indicated sites. -/
structure Plane (A : Code I) (t : Finset I) : Prop where
  general : General A t 2
  rank : dim A t = 3

omit [Fintype I] in
theorem part_down (le : part A t ≤ part B t) (st : s ⊆ t) : part A s ≤ part B s := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,h⟩ := mem_part.mp (le (show restrict t x ∈ part A t from ⟨x,hx,rfl⟩))
  exact mem_part.mpr ⟨y,hy,fun i => h ⟨i,st i.property⟩⟩

theorem Plane.form (a : Plane A t) (st : s ⊆ t) (size : s.card = 2) :
    ∃ x ∈ cut A s, ∀ i ∈ t \ s, x i ≠ 0 := by
  obtain ⟨i,hi,x,hx,ne⟩ := extend_one (show dim A s < dim A t by
    rw [a.rank]
    exact (dim_card _ _).trans_lt (by omega))
  refine ⟨x,hx,?_⟩
  intro j hj z
  obtain ⟨jt,out⟩ := mem_sdiff.mp hj
  have sm := insert_subset jt st
  have card : (insert j s).card = 3 := by rw [card_insert_of_notMem out,size]
  have eq : dim A (insert j s) = dim A t := by rw [a.general _ sm card.le,card,a.rank]
  apply ne
  exact zero_of_dim sm eq (cut_le A s hx) (by
    simp only [mem_insert,or_imp,forall_and,forall_eq]
    exact ⟨z,(mem_cut.mp hx).2⟩) i hi

theorem Plane.scaled (b : Plane B t) (st : s ⊆ t) (size : s.card = 2)
    (many : 5 ≤ t.card) (nz : ∀ i ∈ t \ s, x i ≠ 0) :
    3 ≤ dim (SchurCode.scaled B x) t := by
  have h : t \ s ⊆ t := sdiff_subset
  have cmp := dim_mono (SchurCode.scaled B x) h
  rw [dim_scaled_on B nz] at cmp
  exact le_trans (b.general.lower (by rw [card_sdiff_of_subset st]; omega) h) cmp

theorem Plane.fill (a : Plane A t) (b : Plane B t) (st : s ⊆ t) (size : s.card = 2)
    (many : 5 ≤ t.card) (small : dim (A*B) t ≤ 5)
    (hx : x ∈ cut A s) (nz : ∀ i ∈ t \ s, x i ≠ 0) :
    part (SchurCode.scaled B x) t = part (cut (A*B) s) t := by
  obtain ⟨h,z⟩ := mem_cut.mp hx
  apply same (map_mono (cut_product z h))
  have eq := dim_union (A*B) s t
  rw [union_eq_right.mpr st,(a.general.mul b.general) _ st (by omega),size] at eq
  have low := b.scaled st size many nz
  change dim (cut (A*B) s) t ≤ dim (SchurCode.scaled B x) t
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
