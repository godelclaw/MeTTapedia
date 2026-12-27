import Mettapedia.Combinatorics.WitnessRigidity.InvariantMaskDifference

/-!
# The exact coefficient polynomial when covered rows receive individual weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {R : Type*} [CommRing R] {f : I → I}

def marked (f : I → I) (z : I → R) :=
  observe f fun s => ∏ i ∈ s, z i

theorem marker (a : targets f ⊆ moved f) (z : I → R) :
    marked f z = (-1:R)^((targets f).card + classes f) *
      (∏ i ∈ targets f, z i) * ∏ i ∈ free f, (1-z i) := by
  rw [marked,difference a,prod_sub (fun _ => 1) z,mul_assoc]
  apply congrArg (_ * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [prod_union (apart ht),prod_const_one,mul_one]
  ac_rfl

theorem missed {i : I} : i ∈ free f ↔ ∀ x, f x ≠ i := by
  constructor
  · intro h x e
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    subst i
    have d : f x ≠ x := fun v => (mem_filter.mp a).2 (by rw [v,v])
    exact b (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,d⟩))
  intro h
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h i⟩,?_⟩
  intro b
  obtain ⟨x,_,e⟩ := mem_image.mp b
  exact h x e

theorem eliminate {i : I} (a : ∀ x, f x ≠ i) (z : I → R) (v : z i = 1) :
    marked f z = 0 := by
  by_cases h : targets f ⊆ moved f
  · rw [marker h,prod_eq_zero (missed.mpr a) (by rw [v,sub_self]),mul_zero]
  exact impossible h _

end

end Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
