import Mettapedia.Combinatorics.WitnessRigidity.InteriorSaturation

/-!
# Localizing a centered reading to the subsets of a pair
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


variable {D : Finset (Finset ι)}

theorem Saturated.zero_pair (a : Saturated V Y D) (hu : u ∈ V)
    (ht : T ⊆ Y) (sz : T.card = 2)
    (z : ∀ d ∈ D, d ∩ Y = T → u d = 0) (hx : x ∩ Y = T) : u x = 0 := by
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
  have iy := ht (mem_insert_self i _)
  have jy := ht (show j ∈ ({i,j} : Finset ι) by simp)
  have ix := (mem_inter.mp (hx.symm ▸ mem_insert_self .. : i ∈ x ∩ Y)).1
  have jx : j ∈ x := (mem_inter.mp (show j ∈ x ∩ Y by rw [hx]; simp)).1
  obtain ⟨w,hw,e⟩ := a.can (fun d => if i ∈ d.val then u d.val else 0)
  have of_j : w x = 0 := by
    apply a.off hw jy jx
    intro d hd jd
    rw [show w d = _ from e ⟨d,hd⟩]
    dsimp only
    split
    · rename_i h
      exact z d hd (eq_of_subset_of_card_le
        (show ({i,j} : Finset ι) ⊆ d ∩ Y from
          insert_subset (mem_inter.mpr ⟨h,iy⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨jd,jy⟩)))
        (by rw [a.pair d hd,card_insert_of_notMem (by simpa using ne : i ∉ ({j} : Finset ι)),
          card_singleton])).symm
    rfl
  have of_i := a.off (V.sub_mem hu hw) iy ix (by
    intro d hd id
    rw [Pi.sub_apply,show w d = _ from e ⟨d,hd⟩]
    simp [id])
  simpa [of_j] using of_i

theorem Saturated.local_reading (a : Saturated V Y D) (hu : u ∈ V)
    (ht : T ⊆ Y) (sz : T.card = 2) :
    ∃ w ∈ V, (∀ x, w x ≠ 0 → x ∩ Y ⊆ T) ∧ (∀ x, x ∩ Y = T → w x = u x) := by
  obtain ⟨w,hw,e⟩ := a.can (fun d => if d.val ∩ Y = T then u d.val else 0)
  refine ⟨w,hw,a.only hw ?_,fun x hx => sub_eq_zero.mp
    (a.zero_pair (V.sub_mem hw hu) ht sz ?_ hx)⟩
  · intro d hd nd
    by_contra v
    exact nd ((e ⟨d,hd⟩).trans (ite_eq_right (fun k => v k.subset)))
  intro d hd t
  exact sub_eq_zero.mpr ((e ⟨d,hd⟩).trans (ite_eq_left t))

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
