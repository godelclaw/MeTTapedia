import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingRank

/-!
# Invertible mixing within each group of sparse rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

variable {K W X : Type*} [Field K] [Fintype W] [DecidableEq W]

open Submodule

def family (root : W → W) (w : W) := univ.filter (fun v => root v = root w)

def base (root : W → W) (u : W → K) (A : Matrix W X K) (w : W) : X → K :=
  ∑ v ∈ family root w, u v • A.row v

def mix (root : W → W) (u v : W → K) (A : Matrix W X K) : Matrix W X K :=
  of (fun w => base root u A w + (if w = root w then 0 else v w - u w) • A.row w)

variable (root : W → W) (u v : W → K) (A : Matrix W X K)

theorem mix_row (w : W) :
    (mix root u v A).row w =
      base root u A w + (if w = root w then 0 else v w - u w) • A.row w := rfl

theorem mix_base (idemp : ∀ w, root (root w) = root w) (w : W) :
    (mix root u v A).row (root w) = base root u A w := by
  simp only [mix_row,idemp,↓reduceIte,zero_smul,add_zero]
  unfold base family
  simp only [idemp]

theorem mix_le : span K (Set.range (mix root u v A).row) ≤ span K (Set.range A.row) := by
  apply span_le.mpr
  rintro _ ⟨w,rfl⟩
  rw [mix_row]
  refine add_mem (sum_mem (fun i _ => smul_mem _ _ ?_)) (smul_mem _ _ ?_)
  · exact subset_span ⟨i,rfl⟩
  · exact subset_span ⟨w,rfl⟩

theorem mix_other (idemp : ∀ w, root (root w) = root w) (diff : ∀ i, v i ≠ u i)
    (w : W) (ne : w ≠ root w) :
    A.row w ∈ span K (Set.range (mix root u v A).row) := by
  have e : (mix root u v A).row w - (mix root u v A).row (root w) =
      (v w - u w) • A.row w := by
    rw [mix_base root u v A idemp,mix_row]
    simp [ne]
  have ok : (v w - u w) • A.row w ∈ span K (Set.range (mix root u v A).row) :=
    e ▸ sub_mem (subset_span ⟨w,rfl⟩) (subset_span ⟨root w,rfl⟩)
  simpa only [inv_smul_smul₀ (sub_ne_zero.mpr (diff w))] using
    (smul_mem _ (v w - u w)⁻¹ ok)

theorem mix_ge (idemp : ∀ w, root (root w) = root w) (hu : ∀ i, u i ≠ 0)
    (diff : ∀ i, v i ≠ u i) :
    span K (Set.range A.row) ≤ span K (Set.range (mix root u v A).row) := by
  apply span_le.mpr
  rintro _ ⟨w,rfl⟩
  by_cases e : w = root w
  · let U := span K (Set.range (mix root u v A).row)
    have ok : base root u A w ∈ U := by
      rw [← mix_base root u v A idemp]
      exact subset_span ⟨_,rfl⟩
    have rem : (∑ i ∈ (family root w).erase w, u i • A.row i) ∈ U := by
      refine sum_mem (fun i h => smul_mem _ _ (mix_other root u v A idemp diff i ?_))
      obtain ⟨ne,hg⟩ := mem_erase.mp h
      exact fun he => ne (he.trans ((mem_filter.mp hg).2.trans e.symm))
    unfold base at ok
    rw [← add_sum_erase _ _ (show w ∈ family root w by simp [family])] at ok
    have t : u w • A.row w ∈ U := by simpa only [add_sub_cancel_right] using sub_mem ok rem
    change A.row w ∈ U
    simpa only [inv_smul_smul₀ (hu w)] using (smul_mem U (u w)⁻¹ t)
  exact mix_other root u v A idemp diff w e

theorem mix_rank [Fintype X] (idemp : ∀ w, root (root w) = root w)
    (hu : ∀ i, u i ≠ 0) (diff : ∀ i, v i ≠ u i) :
    (mix root u v A).rank = A.rank := by
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row,
    le_antisymm (mix_le root u v A) (mix_ge root u v A idemp hu diff)]

/-- If only one member of the group can have an entry, the mixed value
is that entry multiplied by one of two scalars, with no sum. -/
theorem mix_apply (w z : W) (x : X) (same : root z = root w)
    (only : ∀ i, root i = root w → A i x ≠ 0 → i = z) :
    mix root u v A w x = (if w = z ∧ w ≠ root w then v z else u z) * A z x := by
  have b : base root u A w x = u z * A z x := by
    unfold base
    rw [Finset.sum_apply,sum_eq_single_of_mem z (by simp [family,same])]
    · rfl
    intro i hi ne
    have e : A i x = 0 := by_contra (fun nz => ne (only _ (mem_filter.mp hi).2 nz))
    simp [Matrix.row,e]
  change base root u A w x + (if w = root w then 0 else v w - u w) * A w x = _
  rw [b]
  by_cases e : w = z
  · subst z
    by_cases h : w = root w
    · simp [← h]
    simp [h]
    ring
  have zero : A w x = 0 := by_contra (fun nz => e (only _ rfl nz))
  simp [zero,e]

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
