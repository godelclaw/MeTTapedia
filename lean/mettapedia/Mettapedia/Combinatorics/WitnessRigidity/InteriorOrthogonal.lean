import Mettapedia.Combinatorics.WitnessRigidity.InteriorHidden

/-!
# Orthogonality on the nonempty labels

Interpolation charges one independent constraint per residual seen
away from the empty label.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


def outerSet (f : Finset ι → F) (Y : Finset ι) :=
  univ.filter (fun x => f x ≠ 0 ∧ x ∩ Y ≠ ∅)

theorem outer_card (f : Finset ι → F) (Y) :
    (outerSet f Y).card + (cell f Y ∅).card = weight f := by
  have e := card_filter_add_card_filter_not (s := univ.filter (fun x => f x ≠ 0))
    (fun x => x ∩ Y = ∅)
  rw [add_comm]
  simpa [filter_filter,outerSet,cell,weight] using e

def orthogonalTo (f : Finset ι → F) (Y : Finset ι) : Submodule F (Finset ι → F) where
  carrier := {u | (∀ x, u x ≠ 0 → x ∈ outerSet f Y) ∧
    ∀ g, Centered f Y g → ∑ x, u x * g x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,du⟩ ⟨hv,dv⟩
    refine ⟨fun x hx => ?_,fun g hg => ?_⟩
    · by_cases z : u x = 0
      · exact hv x (by simpa [z] using hx)
      exact hu x z
    simp [add_mul,sum_add_distrib,du g hg,dv g hg]
  smul_mem' := by
    rintro c u ⟨h,d⟩
    refine ⟨fun x hx => h _ (right_ne_zero_of_mul hx),fun g hg => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,d g hg,mul_zero]

theorem seen_support (hu : u ∈ seen Y (residualSpace f Y)) (hx : u x ≠ 0) :
    x ∈ outerSet f Y := by
  obtain ⟨_,⟨g,_,rfl⟩,rfl⟩ := hu
  have t := keep_ne.mp hx
  exact mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul t.2,t.1⟩

theorem orthogonal_bound (f : Finset ι → F) (Y) :
    finrank F (orthogonalTo f Y) + visibleRank f Y ≤ (outerSet f Y).card := by
  classical
  obtain ⟨D,s,z⟩ := samples (seen Y (residualSpace f Y))
  obtain ⟨size,r⟩ := interpolate_sample z s
  let S := outerSet f Y
  have sub : D ⊆ S := by
    intro x hx
    obtain ⟨u,h,e⟩ := r (fun _ => 1)
    exact seen_support h ((e ⟨x,hx⟩).trans_ne one_ne_zero)
  let L : orthogonalTo f Y →ₗ[F] (↥(S \ D) → F) :=
    (LinearMap.funLeft F F Subtype.val).comp (orthogonalTo f Y).subtype
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨u,hu⟩ k
    have off (x) (hx : x ∉ D) : u x = 0 := by
      by_contra v
      exact v (congrFun k ⟨x,mem_sdiff.mpr ⟨hu.1 x v,hx⟩⟩)
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ D
    · obtain ⟨_,⟨_,⟨g,c,rfl⟩,rfl⟩,pick⟩ := r (fun y => if y.val = x then 1 else 0)
      have read (y) (hy : y ∈ D) : f y * g y = if y = x then 1 else 0 := by
        have nz := (mem_filter.mp (sub hy)).2.2
        simpa [outside,keep,nz] using pick ⟨y,hy⟩
      have m := hu.2 g c
      rw [sum_eq_single x] at m
      · exact (mul_eq_zero.mp m).resolve_right (right_ne_zero_of_mul
          ((read x hx).trans_ne (by simp)))
      · intro y _ yx
        by_cases yd : y ∈ D
        · have e := read y yd
          rw [ite_eq_right yx] at e
          rw [(mul_eq_zero.mp e).resolve_left (mem_filter.mp (sub yd)).2.1,mul_zero]
        rw [off y yd,zero_mul]
      simp
    exact off x hx
  have d := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe,card_sdiff_of_subset sub] at d
  change _ + finrank F (seen Y (residualSpace f Y)) ≤ S.card
  have := card_le_card sub
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
