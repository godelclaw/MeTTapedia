import Mettapedia.Combinatorics.WitnessRigidity.LabelSmallTail

/-!
# Reserving the small columns still leaves one-quarter loss per entry
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {Ω P : Type*} [Fintype Ω] {g : Ω → Y → P}

structure Allocation (F : K → Finset Y) (J U : Finset K) (d : Y)
    (R : L → Finset Y) : Prop where
  reps : Representatives F U d R
  limit : U.card ≤ 65536
  large : ∀ j ∈ J \ U, 12288 * Fintype.card L ≤ (rest (F j) d R).card
  half : ∀ j ∈ J \ U, (F j).card ≤ 2 * (rest (F j) d R).card

theorem Affordable.allocate (h : Affordable F (Fintype.card L) J)
    (hq : 0 < Fintype.card L) :
    ∃ (U : Finset K) (R : L → Finset Y), Allocation F J U d R := by
  obtain ⟨n,hlo,hhi,hcut⟩ := h.cutoff
  let U := below F J (n * Fintype.card L)
  have hu : U ⊆ J := filter_subset _ _
  obtain ⟨R,hr⟩ := (h.sub hu).reserve d
  have hs (j : K) (hj : j ∈ J \ U) : n * Fintype.card L < (F j).card := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hj
    exact lt_of_not_ge (fun hl => hn (mem_filter.mpr ⟨hi,hl⟩))
  have he (j : K) (hj : j ∈ J \ U) := hr.rest_size hcut hq (hs j hj)
  refine ⟨U,R,hr,show U.card ≤ 65536 by unfold U;omega,?_,he⟩
  intro j hj
  have hh := he j hj
  have hb := (Nat.mul_le_mul_right _ hlo).trans_lt (hs j hj)
  omega

theorem Allocation.miss (h : Affordable F (Fintype.card L) J) (hd : ∀ j ∈ J, d ∈ F j)
    (hr : Allocation F J U d R) (hg : SmallTail g (Fintype.card L))
    (a : P) :
    4 * (∑ w, tick (overlooked g F J U d R a w)) ≤ Fintype.card Ω := by
  have he (w : Ω) : tick (overlooked g F J U d R a w) ≤
      ∑ j ∈ J \ U, tick (hits g (rest (F j) d R) a w = 0) := by
    by_cases hw : overlooked g F J U d R a w
    · rw [tick_true hw]
      obtain ⟨j,hj,hz⟩ := hw
      apply le_trans _ (single_le_sum (f := fun i =>
        tick (hits g (rest (F i) d R) a w = 0)) (fun _ _ => Nat.zero_le _) hj)
      simp [hz]
    rw [tick_false hw]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  rw [← mul_assoc,show 6*4 = 24 by decide]
  apply le_trans (Nat.mul_le_mul_left 24 (sum_le_sum (s := univ) (fun w _ => he w)))
  rw [sum_comm]
  have hh := sum_le_sum (s := J \ U) (fun j hj => hg.cut (hr.large j hj)
    (hr.half j hj) (card_pos.mpr ⟨_,hd j (mem_sdiff.mp hj).1⟩) a)
  rw [← sum_mul,← mul_sum,← Nat.cast_sum,← mul_sum] at hh
  have hl := (h.sub (U := J \ U) sdiff_subset).bound.le
  have hu := hh.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
  exact_mod_cast hu

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
