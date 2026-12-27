import Mettapedia.Combinatorics.WitnessRigidity.SchurMDSGap

/-!
# A direct product bound with one factor in general position
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem Detect.up (d : Detect A s i) (h : A ≤ B) : Detect B s i := by
  obtain ⟨x,hx,nx⟩ := d
  obtain ⟨a,z⟩ := mem_cut.mp hx
  exact ⟨x,mem_cut.mpr ⟨h a,z⟩,nx⟩

omit [Fintype I] in
theorem detect_cut : Detect (cut A s) u i ↔ Detect A (s ∪ u) i := by
  unfold Detect
  rw [cut_cut]

theorem grow_one {n : ℕ} (a : Full A) (b : General B t n)
    (h : Free A s) (st : s ⊆ t) (ut : u ⊆ t) (small : u.card < n) (hi : i ∈ t)
    (out : i ∉ s ∪ u) : Detect (A*B) (s ∪ u) i := by
  have iu : i ∉ u := fun m => out (mem_union_right _ m)
  have f : Detect (cut B u) ∅ i := by
    rw [detect_cut,union_empty]
    exact b.pick ut small.le hi iu
  have e : ∀ j ∈ s, Detect (cut B u) {j} i := by
    intro j hj
    rw [detect_cut,union_comm,singleton_union]
    apply b.pick (insert_subset (st hj) ut) ((card_insert_le _ _).trans small) hi
    simp only [mem_insert,not_or]
    exact ⟨fun eq => out (mem_union_left _ (eq.symm ▸ hj)),iu⟩
  have det := h.product_gain (full_detect a i) f e
  rw [mul_comm] at det
  rw [union_comm,mul_comm,← detect_cut]
  exact det.up (cut_mul B A u)

theorem grow_many {n : ℕ} (a : Full A) (b : General B t n) (hb : Full B)
    (h : Free A s) (st : s ⊆ t) (ut : u ⊆ t) (small : u.card ≤ n) :
    Free (A*B) (s ∪ u) := by
  induction u using Finset.induction_on with
  | empty =>
    rw [union_empty]
    apply le_antisymm (dim_card _ _)
    rw [← h,mul_comm]
    exact dim_product hb _ _
  | @insert i u no ih =>
    rw [card_insert_of_notMem no] at small
    rw [union_insert]
    obtain ⟨hi,v⟩ := insert_subset_iff.mp ut
    have old := ih v (by omega)
    by_cases m : i ∈ s ∪ u
    · rwa [insert_eq_of_mem m]
    exact old.insert (grow_one a b h st v small hi m)

theorem General.growth {n : ℕ} (a : Full A) (b : General B t n) (hb : Full B) :
    min t.card (dim A t + n) ≤ dim (A*B) t := by
  obtain ⟨s,st,f,c⟩ := get_free A (le_refl (dim A t))
  obtain ⟨u,us,size⟩ := exists_subset_card_eq (min_le_left (t \ s).card n)
  have ut := us.trans sdiff_subset
  have d : Disjoint s u := disjoint_left.mpr fun _ h k => (mem_sdiff.mp (us k)).2 h
  have le := dim_mono (A*B) (union_subset st ut)
  rw [grow_many a b hb f st ut (by omega),card_union_of_disjoint d,size,
    card_sdiff_of_subset st] at le
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
