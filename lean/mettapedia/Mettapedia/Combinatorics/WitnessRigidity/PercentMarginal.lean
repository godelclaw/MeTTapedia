import Mettapedia.Combinatorics.WitnessRigidity.PercentDark

/-!
# Conditioned inclusion probabilities when many neighbors remain unpinned
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {x y z : Bits I}
variable {i j : I} {S T U : Finset I} {m : Bits I → ℝ}

theorem grow {q : ℝ} (hq : 0 ≤ q) (S T : Finset I) (hd : Disjoint T S)
    (hh : ∀ i ∈ T, ∀ U ⊆ S ∪ T, i ∉ U →
      q * bulk m (Dark U) ≤ bulk m (Dark (insert i U))) :
    q ^ T.card * bulk m (Dark S) ≤ bulk m (Dark (S ∪ T)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨hn,ht⟩ := disjoint_insert_left.mp hd
    have hu : S ∪ T ⊆ S ∪ insert i T := union_subset_union (Subset.refl _) (subset_insert _ _)
    have he := ih ht (fun j hj U hk => hh j (mem_insert_of_mem hj) U (hk.trans hu))
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc,union_insert]
    exact (mul_le_mul_of_nonneg_left he hq).trans
      (hh i (mem_insert_self _ _) _ hu (by simp [hi,hn]))

theorem Law.floor (h : Law G ∅ z 179 m) (S T : Finset I) :
    (179 / 180 : ℝ)^T.card * bulk m (Dark S) ≤ bulk m (Dark (S ∪ T)) := by
  have he := grow (m := m) (by norm_num : (0:ℝ) ≤ 179/180) S (T \ S)
    sdiff_disjoint (fun _ _ _ _ hi => h.extend hi)
  have hh : S ∪ (T \ S) = S ∪ T := by ext; simp
  rw [hh] at he
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card sdiff_subset))
    (bulk_pos h.pos _)) he

theorem Law.ceiling (h : Law G ∅ z 179 m) (hd : ∀ i, (nb G i).card ≤ 100) (hi : i ∉ S) :
    bulk m (Dark (insert i S)) ≤ 49841/50000 * bulk m (Dark S) := by
  have he : (159/50000:ℝ) * 180 ≤ (179/180:ℝ)^(nb G i).card :=
    le_trans (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hd i))
  have hg := (mul_le_mul_of_nonneg_right he (bulk_pos h.pos (Dark S))).trans (h.floor S _)
  rw [h.zero_step hi]
  linarith only [hg]

theorem Law.cap (h : Law G ∅ z 179 m) (hd : ∀ i, (nb G i).card ≤ 100)
    (hd' : Disjoint T S) :
    bulk m (Dark (S ∪ T)) ≤ (49841/50000:ℝ)^T.card * bulk m (Dark S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨hn,ht⟩ := disjoint_insert_left.mp hd'
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc,union_insert]
    exact (h.ceiling hd (by simp [hi,hn] : i ∉ S ∪ T)).trans
      (mul_le_mul_of_nonneg_left (ih ht) (by norm_num))

theorem Law.improved (h : Law G ∅ z 179 m) (hd : ∀ i, (nb G i).card ≤ 100)
    (hi : i ∉ S) (hr : 98 ≤ (nb G i \ S).card) :
    9959 / 10000 * bulk m (Dark S) ≤ bulk m (Dark (insert i S)) := by
  have hh : S ∪ (nb G i \ S) = S ∪ nb G i := by ext; simp
  have hu := h.cap hd (show Disjoint (nb G i \ S) S from sdiff_disjoint)
  rw [hh] at hu
  have he : (49841/50000:ℝ)^(nb G i \ S).card ≤ 41/10000 * 180 :=
    le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr) (by norm_num)
  rw [h.zero_step hi]
  linarith only [hu.trans (mul_le_mul_of_nonneg_right he (bulk_pos h.pos (Dark S)))]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
