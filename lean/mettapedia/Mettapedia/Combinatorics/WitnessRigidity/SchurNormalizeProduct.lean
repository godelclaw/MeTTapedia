import Mettapedia.Combinatorics.WitnessRigidity.SchurNormalizeScale

/-!
# The active sites of a product are exactly the common active sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def Active (A : Code I) (i : I) := ∃ x ∈ A, x i ≠ 0

omit [Fintype I] in
theorem active_mul : Active (A*B) i ↔ Active A i ∧ Active B i := by
  constructor
  · rintro ⟨z,hz,nz⟩
    by_contra no
    apply nz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      by_contra ne
      exact no ⟨⟨x,hx,left_ne_zero_of_mul ne⟩,⟨y,hy,right_ne_zero_of_mul ne⟩⟩
    intro x y h k
    rw [Pi.add_apply,h,k,add_zero]
  rintro ⟨⟨x,hx,nx⟩,⟨y,hy,ny⟩⟩
  exact ⟨_,mul_mem_mul hx hy,mul_ne_zero nx ny⟩

theorem Spike.active (a : Spike A o) : Active A o := by
  obtain ⟨x,hx,nz⟩ := a
  exact (active_mul.mp (show Active (A*A*A) o from ⟨x,cut_le _ _ hx,nz⟩)).2

omit [Fintype I] in
theorem part_full (f : ∀ i ∈ s, Active A i) : Full (part A s) := by
  intro i
  obtain ⟨x,hx,ne⟩ := f i i.property
  exact ⟨_,⟨x,hx,rfl⟩,ne⟩

theorem Spike.restrictTo (a : Spike A o) (ho : o ∈ s) :
    Spike (part A s) (⟨o,ho⟩ : s) := by
  obtain ⟨x,hx,nz⟩ := a
  obtain ⟨m,z⟩ := mem_cut.mp hx
  unfold Spike
  rw [← part_mul,← part_mul]
  exact ⟨restrict s x,mem_cut.mpr ⟨⟨x,m,rfl⟩,fun i hi =>
    z i (ordinary_iff.mpr (fun e => ordinary_iff.mp hi (Subtype.ext e)))⟩,nz⟩

def live (w : I → ℚ) (A : Code I) := univ.filter (fun i => w i ≠ 0 ∧ Active A i)

theorem mem_live : i ∈ live w A ↔ w i ≠ 0 ∧ Active A i := by simp [live]

theorem Relation.trim (h : Relation w A) :
    Relation (restrict (live w A) w) (part A (live w A)) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [tally_part]
  refine Eq.trans ?_ (h x hx)
  exact sum_subset (subset_univ _) (fun i _ n => by
    by_contra ne
    exact n (mem_live.mpr ⟨left_ne_zero_of_mul ne,x,hx,right_ne_zero_of_mul ne⟩))

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
