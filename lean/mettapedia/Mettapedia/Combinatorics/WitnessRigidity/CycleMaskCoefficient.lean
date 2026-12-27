import Mettapedia.Combinatorics.WitnessRigidity.CycleMaskCompatibility

/-!
# The sign coefficient in the signed conversion of Houston, Goucher and Johnston
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleMask
open Finset OrderedBlocks BlockMobius Equiv
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

def weight (p : Parts I) : ℤ := (p.card.factorial : ℤ) * ∏ b ∈ p, signBlock ℤ b

theorem join_filter (σ : Perm I) :
    (families I).filter (fun p => compatible p σ) =
    (partials (allowed σ) σ.support).filter (fun p => σ.support \ cover p = ∅) := by
  ext p
  rw [mem_filter,mem_filter,families,member,member,compatible,sdiff_eq_empty_iff_subset]
  constructor
  · rintro ⟨⟨a,d⟩,e,g⟩
    refine ⟨⟨?_,d⟩,e.ge⟩
    intro b hb
    obtain ⟨_,v,w⟩ := block.mp (a hb)
    refine block.mpr ⟨?_,v,w,g _ hb⟩
    rw [← e]
    exact fun i hi => covered.mpr ⟨b,hb,hi⟩
  rintro ⟨⟨a,d⟩,e⟩
  refine ⟨⟨?_,d⟩,Subset.antisymm (contained (member.mpr ⟨a,d⟩)) e,?_⟩
  · intro b hb
    obtain ⟨_,v,w,_⟩ := block.mp (a hb)
    exact block.mpr ⟨subset_univ _,v,w⟩
  exact fun b hb => (block.mp (a hb)).2.2.2

theorem aggregate (σ : Perm I) :
    (∑ p ∈ families I with compatible p σ, weight p) = (σ.sign : ℤ) := by
  rw [join_filter,← full σ,exactCost,evaluate,ordered,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases a : σ.support \ cover p = ∅ <;> simp [a,weight]

theorem coefficient (σ : Perm I) :
    (∑ p ∈ families I, weight p * ∏ i, mask p i (σ i)) = (σ.sign : ℤ) := by
  rw [← aggregate σ,sum_filter]
  apply sum_congr rfl
  intro p hp
  rw [entry]
  by_cases h : compatible p σ
  · rw [ite_eq_left h,ite_eq_left ((cycles hp).mpr h),mul_one]
  rw [ite_eq_right h,ite_eq_right (mt (cycles hp).mp h),mul_zero]

theorem transpose (σ : Perm I) :
    (∑ p ∈ families I, weight p * ∏ i, mask p (σ i) i) = (σ.sign : ℤ) := by
  simp_rw [project,coefficient,Perm.sign_inv]

end

end Mettapedia.Combinatorics.WitnessRigidity.CycleMask
