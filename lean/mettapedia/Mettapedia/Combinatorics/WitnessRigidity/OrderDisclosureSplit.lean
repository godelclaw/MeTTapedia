import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureThreshold

/-!
# Indispensable directions already have witnesses with two budget levels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

def splitAt (s : Finset I) (a b : ℝ) (i : I) := if i ∈ s then a else b

def scale (I : Type*) [Fintype I] := (Fintype.card I : ℝ) ^ 2 + 1

variable {ε : I → ℝ} {F : Finset (I → ℝ)} {s t : Finset I}
  {R : (I → ℝ) → Prop}

theorem gap (s : Finset I) : (s.card : ℝ) - 1 < scale I := by
  have hh : (s.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ s
  rw [scale]
  nlinarith [sq_nonneg ((Fintype.card I : ℝ) - 1)]

theorem pair_exposure (hs : 1 < s.card) :
    Exposes ends unitWeight s (splitAt s (s.card - (1:ℝ)) (scale I)) := by
  have hp (i : I) : 0 < splitAt s (s.card - (1:ℝ)) (scale I) i := by
    have hh : 0 < (s.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hs)
    unfold splitAt
    split
    · exact hh
    exact hh.trans (gap s)
  have he (t : Finset I) (h : t ⊆ s) :
      ∑ i ∈ t, splitAt s (s.card - (1:ℝ)) (scale I) i =
        t.card * ((s.card : ℝ) - 1) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [splitAt,h hi]
  refine ⟨hp,(pairs_count s).trans (he s (Subset.refl s)).symm,?_⟩
  intro t ht hn
  rw [pairs_count]
  by_cases hh : t ⊆ s
  · rw [he t hh]
    have hl := card_lt_card (show t ⊂ s from ⟨hh,fun h => hn (Subset.antisymm hh h)⟩)
    exact mul_lt_mul_of_pos_left (by gcongr) (by exact_mod_cast card_pos.mpr ht)
  obtain ⟨i,hi,his⟩ := not_subset.mp hh
  apply lt_of_lt_of_le _ (single_le_sum (fun j _ => (hp j).le) hi)
  simp only [splitAt,his,ite_false,scale]
  have hl : (t.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ t
  nlinarith [show 0 ≤ (t.card : ℝ) by positivity]

theorem split_separator (hs : 1 < s.card) (hF : ∀ p ∈ F, ∀ i, 0 ≤ p i)
    (hn : ∀ p ∈ F, ¬ OnRay s p) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ p ∈ F, Passes (splitAt s a b) p) ∧
      ¬ Allowed (splitAt s a b) := by
  obtain ⟨c,hc,hl,hh⟩ := discount (pair_exposure hs) hF hn
  let d := (s.card : ℝ) - 1
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hs)
  refine ⟨c*d,c*scale I,mul_pos hc hd,mul_lt_mul_of_pos_left (gap s) hc,?_,?_⟩
  · intro p hp
    apply (full_price pairs_avoid pairs_nn (hF p hp)).mpr
    simpa [cost,splitAt,d,mul_sum,mul_ite,mul_left_comm c] using hh p hp
  rw [Allowed,transfer pairs_avoid pairs_nn]
  intro ht
  have he : ∑ i ∈ s, splitAt s (c*d) (c*scale I) i = s.card * (c*d) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ hi => by simp [splitAt,hi]
  have hp := ht s
  rw [he,pairs_count] at hp
  exact (mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hd hl)
    (by exact_mod_cast lt_trans Nat.zero_lt_one hs : (0:ℝ) < s.card)).not_ge hp

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
