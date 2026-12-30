import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveGraph

/-!
# Trace sets of complemented Hamming balls
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

variable {l r : ℕ}


def cap (R : Finset I) (l : ℕ) := R.powerset.filter fun D => (R \ D).card ≤ l

theorem mem_cap : D ∈ cap R l ↔ D ⊆ R ∧ (R \ D).card ≤ l := by
  rw [cap,mem_filter,mem_powerset]

theorem cap_size (R : Finset I) (l : ℕ) :
    (cap R l).card = binomialSum R.card (l+1) := by
  have he : cap R l = (initial R (l+1)).image (R \ ·) := by
    ext D
    rw [mem_cap,mem_image]
    constructor
    · rintro ⟨hd,hc⟩
      exact ⟨_,mem_initial.mpr ⟨sdiff_subset,Nat.lt_succ_of_le hc⟩,relative_complement hd⟩
    rintro ⟨T,ht,rfl⟩
    obtain ⟨ht,hc⟩ := mem_initial.mp ht
    exact ⟨sdiff_subset,by rw [relative_complement ht]; omega⟩
  rw [he,card_image_iff.mpr,initial_size]
  exact fun A ha B hb h => (relative_complement (mem_initial.mp ha).1).symm.trans
    ((congrArg (R \ ·) h).trans (relative_complement (mem_initial.mp hb).1))

theorem top_extension (hr : R ⊆ S) (hd : D ⊆ R) :
    (D ∪ (S \ R)) ∩ R = D ∧ S \ (D ∪ (S \ R)) = R \ D := by
  constructor <;> ext <;> simp only [mem_sdiff,mem_union,mem_inter] <;> grind

theorem tail_traces (hn : S.card = k+l+1) (hr : R ⊆ S) :
    restrictTo R (tailFamily S k) = insert ∅ (cap R l) := by
  ext D
  rw [restrictTo,mem_image,mem_insert,mem_cap]
  constructor
  · rintro ⟨E,he,rfl⟩
    rcases mem_tail.mp he with rfl|⟨hs,hc⟩
    · exact .inl (empty_inter _)
    refine .inr ⟨inter_subset_right,(card_le_card (show R \ (E ∩ R) ⊆ S \ E from ?_)).trans ?_⟩
    · intro i hi
      simp only [mem_sdiff,mem_inter] at *
      grind
    rw [card_sdiff_of_subset hs]
    omega
  rintro (rfl|⟨hd,hc⟩)
  · exact ⟨∅,mem_tail.mpr (.inl rfl),empty_inter _⟩
  obtain ⟨he,h⟩ := top_extension hr hd
  have hs := union_subset (hd.trans hr) (sdiff_subset (s := S) (t := R))
  refine ⟨_,mem_tail.mpr (.inr ⟨hs,?_⟩),he⟩
  rw [← h,card_sdiff_of_subset hs] at hc
  omega

theorem trace_size (hn : S.card = k+l+1) (hr : R ⊆ S) :
    (restrictTo R (tailFamily S k)).card =
      binomialSum R.card (l+1) + if l < R.card then 1 else 0 := by
  rw [tail_traces hn hr,← cap_size]
  by_cases hh : l < R.card
  · rw [ite_eq_left hh,card_insert_of_notMem]
    simp [mem_cap,hh.not_ge]
  rw [ite_eq_right hh,add_zero,insert_eq_of_mem (by simp [mem_cap,not_lt.mp hh])]

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
