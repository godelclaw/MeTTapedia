import Mettapedia.Combinatorics.WitnessRigidity.SchurCircuitModel

/-!
# Restricting all five codes to the support of a shorter relation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Letter.restrictTo (a : Letter A o) (ho : o ∈ s) :
    Letter (part A s) (⟨o,ho⟩ : s) := by
  refine ⟨⟨_,a.one,rfl⟩,?_⟩
  obtain ⟨x,hx,nz⟩ := a.spike
  obtain ⟨m,z⟩ := mem_cut.mp hx
  refine ⟨restrict s x,mem_cut.mpr ⟨?_,?_⟩,nz⟩
  · rw [← part_mul,← part_mul]
    exact ⟨_,m,rfl⟩
  intro i hi
  exact z i (ordinary_iff.mpr (fun e => ordinary_iff.mp hi (Subtype.ext e)))

theorem Relation.restrictTo (h : Relation w A) (z : ∀ i ∉ s, w i = 0) :
    Relation (restrict s w) (part A s) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [tally_part,tally_sum,sum_subset (subset_univ s) (f := fun i => w i * x i)
    (fun i _ n => by rw [z i n,zero_mul])]
  exact h x hx

theorem Five.restrictTo (p : Five o w A B C D E) (ho : o ∈ s) (z : ∀ i ∉ s, w i = 0) :
    Five (⟨o,ho⟩ : s) (restrict s w) (part A s) (part B s) (part C s) (part D s) (part E s) := by
  refine ⟨p.a.restrictTo ho,p.b.restrictTo ho,p.c.restrictTo ho,p.d.restrictTo ho,p.e.restrictTo ho,
    p.target,?_⟩
  simp only [← part_mul]
  exact p.rel.restrictTo z

theorem smaller_of_sparse (no : ¬Dense o) :
    ∃ (s : Finset I), s.card < Fintype.card I ∧
    ∃ p : s, ∃ w A B C D E, Five p w A B C D E := by
  unfold Dense at no
  push Not at no
  obtain ⟨w,A,B,C,D,E,h,i,zero⟩ := no
  have oi : o ≠ i := fun e => h.target (e.symm ▸ zero)
  have ho : o ∈ Ordinary i := ordinary_iff.mpr oi
  have z : ∀ j ∉ Ordinary i, w j = 0 := by
    intro j n
    have e := not_not.mp (mt ordinary_iff.mpr n)
    exact e.symm ▸ zero
  exact ⟨Ordinary i,by have n := ordinary_size i; omega,_,_,_,_,_,_,_,h.restrictTo ho z⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
