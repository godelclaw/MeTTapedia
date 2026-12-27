import Mettapedia.Combinatorics.WitnessRigidity.InvariantMaskSign

/-!
# Dependence on coverage is a finite difference on missed images
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {R : Type*} [CommRing R] {f : I → I}

def free (f : I → I) := moved f \ targets f

def observe (f : I → I) (g : Finset I → R) :=
  ∑ p ∈ (families I).filter (fun p => passes p f), (weight p : R) * g (cover p)

theorem by_cover (f : I → I) (g : Finset I → R) :
    observe f g = ∑ s ∈ possible f, (-1:R)^(s.card + classes f) * g s := by
  have a : ∀ p ∈ (families I).filter (fun p => passes p f), cover p ∈ possible f :=
    fun p h => mem_filter.mpr ⟨mem_univ _,sandwiched (mem_filter.mp h).2⟩
  rw [observe,← sum_fiberwise_of_maps_to a]
  apply sum_congr rfl
  intro s hs
  have v := congrArg (Int.cast : ℤ → R) (subtotal (mem_filter.mp hs).2)
  simp only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one] at v
  rw [← v,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem impossible (a : ¬ targets f ⊆ moved f) (g : Finset I → R) :
    observe f g = 0 := by
  rw [by_cover]
  apply sum_eq_zero
  intro s hs
  obtain ⟨u,v⟩ := (mem_filter.mp hs).2
  exact False.elim (a (u.trans v))

theorem apart {t : Finset I} (a : t ∈ (free f).powerset) : Disjoint t (targets f) :=
  (subset_sdiff.mp (mem_powerset.mp a)).2

theorem difference (a : targets f ⊆ moved f) (g : Finset I → R) :
    observe f g = (-1:R)^((targets f).card + classes f) *
      ∑ t ∈ (free f).powerset, (-1:R)^t.card * g (t ∪ targets f) := by
  rw [by_cover,mul_sum]
  symm
  refine sum_bij' (fun t _ => t ∪ targets f) (fun s _ => s \ targets f) ?_ ?_ ?_ ?_ ?_
  · intro t h
    exact mem_filter.mpr ⟨mem_univ _,subset_union_right,
      union_subset ((mem_powerset.mp h).trans sdiff_subset) a⟩
  · intro s hs
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hs).2.2 Subset.rfl)
  · exact fun t h => union_sdiff_cancel_right (apart h)
  · exact fun s hs => sdiff_union_of_subset (mem_filter.mp hs).2.1
  intro t h
  rw [card_union_of_disjoint (apart h),← mul_assoc,← pow_add,
    show (targets f).card + classes f + t.card = t.card+(targets f).card+classes f by omega]

end

end Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
