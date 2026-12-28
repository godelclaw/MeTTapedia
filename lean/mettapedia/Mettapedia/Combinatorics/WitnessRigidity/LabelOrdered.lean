import Mettapedia.Combinatorics.WitnessRigidity.LabelBlocks

/-!
# Two labels admit an optimal family of ordered cuts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y : Type*} [LinearOrder Y]

def extremes (S : Finset Y) :=
  S.filter (fun d => ¬ ((∃ a ∈ S, a < d) ∧ (∃ b ∈ S, d < b)))

theorem endpoints (S : Finset Y) : (extremes S).card ≤ 2 := by
  by_cases hs : S.Nonempty
  · have he : extremes S ⊆ {S.min' hs,S.max' hs} := by
      intro d hd
      obtain ⟨h,h'⟩ := mem_filter.mp hd
      by_contra hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      exact h' ⟨⟨_,min'_mem _ _,lt_of_le_of_ne (min'_le _ _ h) (Ne.symm hn.1)⟩,
        ⟨_,max'_mem _ _,lt_of_le_of_ne (le_max' _ _ h) hn.2⟩⟩
    exact (card_le_card he).trans ((card_insert_le _ _).trans (by simp))
  · simp [extremes,not_nonempty_iff_eq_empty.mp hs]

def cut (d y : Y) := decide (d < y)

theorem cut_complete {F : K → Finset Y} {d : Y} (h : ∀ k, d ∉ extremes (F k)) :
    Complete (cut d) F d := by
  intro k hd a
  obtain ⟨⟨y,hy,h₁⟩,⟨z,hz,h₂⟩⟩ :
      (∃ a ∈ F k, a < d) ∧ (∃ b ∈ F k, d < b) :=
    Classical.byContradiction (fun hn => h k (mem_filter.mpr ⟨hd,hn⟩))
  cases a
  · exact ⟨y,hy,h₁.ne,by simp [cut,h₁.not_gt]⟩
  · exact ⟨z,hz,h₂.ne',by simp [cut,h₂]⟩

theorem cuts [Fintype K] (S : Finset Y) (hs : Fintype.card K * 2 < S.card) :
    Universal K (fun d : ↥S => d.val) (fun d => cut d.val) := by
  intro F
  let U := univ.biUnion (fun k => extremes (F k))
  have hu : U.card ≤ Fintype.card K * 2 := by
    refine card_biUnion_le.trans ?_
    apply le_trans (sum_le_sum (s := univ) (fun k _ => endpoints (F k)))
    simp
  obtain ⟨d,hd,h⟩ := exists_mem_notMem_of_card_lt_card (hu.trans_lt hs)
  refine ⟨⟨d,hd⟩,cut_complete ?_⟩
  exact fun k hk => h (mem_biUnion.mpr ⟨k,mem_univ _,hk⟩)

theorem binary_exact [Fintype K] (S : Finset Y) :
    Universal K (fun d : ↥S => d.val) (fun d => cut d.val) ↔
      Fintype.card K * 2 < S.card := by
  refine ⟨fun h => ?_,cuts S⟩
  simpa only [Fintype.card_bool,Fintype.card_coe] using universal_lower h

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
