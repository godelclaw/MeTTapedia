import Mettapedia.Combinatorics.WitnessRigidity.ReadPartitionCover

/-!
# Every monotone additive price and every subset of cached inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
open Finset
open scoped Classical

variable {I J A B : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable section

variable {P : Finset I} {F : (I → A) → J → B} {f g : I → A}
  {D L : J → Finset I} {i : I} {j : J}

variable [Nonempty J]

variable {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]

omit [DecidableEq I] in
theorem Local.weighted (h : Local F f D) (hf : Detects P F)
    (w : I → M) (hw : ∀ a, 0 ≤ w a) :
    ∑ a ∈ P, w a ≤ ∑ j, ∑ a ∈ D j, w a := by
  obtain ⟨c,hc⟩ := h.assign hf
  rw [← sum_fiberwise P c w]
  exact sum_le_sum (fun j _ => sum_le_sum_of_subset_of_nonneg (hc j) (fun a _ _ => hw a))

omit [DecidableEq I] [Preorder M] [AddLeftMono M] in
theorem Tight.weighted (h : Tight P F f D) (hf : Detects P F) (w : I → M) :
    ∑ j, ∑ a ∈ D j, w a = ∑ a ∈ P, w a := by
  obtain ⟨c,hc⟩ := h.partition hf
  simp_rw [hc]
  exact sum_fiberwise P c w

omit [DecidableEq J] [Nonempty J] in
theorem Local.cache (h : Local F f D) (hf : Detects P F) (cache : Finset I) :
    P \ cache ⊆ (univ.biUnion D) \ cache := by
  apply sdiff_subset_sdiff_left
  intro i hi
  obtain ⟨j,hj⟩ := h.need hf hi
  exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadPartition
