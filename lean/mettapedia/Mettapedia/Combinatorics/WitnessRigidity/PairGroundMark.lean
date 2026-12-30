import Mettapedia.Combinatorics.WitnessRigidity.PairGroundEarly

/-!
# Exact inclusion probabilities and lower bounds for prescribed orders
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F F₀ : ((I → ℕ) → ℝ) → ℝ} {f g : (I → ℕ) → ℝ}
variable {K : I → ((I → ℕ) → ℝ) → ℝ} {q w : I → ℕ}

theorem draw_marked (hf : Average F₀) (hk : ∀ i ∈ S, Sample (S.erase i) M (K i))
    (ha : A ⊆ S) (hn : A.Nonempty) : draw S M F₀ K (seen S.card A) = weight A.card M := by
  have hp := card_pos.mpr hn
  have hs : (0 : ℝ) < S.card := Nat.cast_pos.mpr (hp.trans_le (card_le_card ha))
  have hz : (fun w : I → ℕ => seen S.card A (fun i => S.card + w i)) = fun _ => 0 := by
    funext w
    simp [seen,bit,no_early hn]
  have h (i) (hi : i ∈ S) :
      K i (fun w => seen S.card A (first i w)) = weight (A.erase i).card M := by
    have he : (fun w => seen S.card A (first i w)) =
        seen (S.erase i).card (A.erase i) := by
      funext w
      simp only [seen,early_first hi]
    rw [he,(hk _ hi).marked _ (erase_subset_erase i ha)]
  rw [draw,hz,hf.const,mul_zero,add_zero,div_eq_iff (by positivity),sum_congr rfl h,
    ← sum_sdiff ha,sum_congr rfl (fun i hi => by
      rw [erase_eq_of_notMem (mem_sdiff.mp hi).2] :
        ∀ i ∈ S \ A, weight (A.erase i).card M = weight A.card M)]
  rw [sum_congr (s₁ := A) rfl (fun i hi => by rw [card_erase_of_mem hi] :
    ∀ i ∈ A, weight (A.erase i).card M = weight (A.card-1) M)]
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset ha,
    Nat.cast_sub (card_le_card ha),predecessor hp]
  ring

theorem oneOrder_step (ha : 0 < a) (M : ℕ) :
    oneOrder (a-1) M = ((a:ℝ)+M) * oneOrder a M := by
  have hh := predecessor ha M
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_sub_one] at hh
  rw [oneOrder,oneOrder,Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul]
  have hn : (0 : ℝ) < b.succ := by positivity
  rw [← mul_div_assoc,← hh]
  exact (mul_div_mul_left _ _ hn.ne').symm

theorem draw_sorted (hf : Average F₀) (hk : ∀ i ∈ S, Sample (S.erase i) M (K i))
    (ha : A ⊆ S) (hn : A.Nonempty) (q : I → ℕ) :
    oneOrder A.card M ≤ draw S M F₀ K (inOrder S.card A q) := by
  have hp := card_pos.mpr hn
  have hs : (0 : ℝ) < S.card := Nat.cast_pos.mpr (hp.trans_le (card_le_card ha))
  let f := fun i => K i (fun w => inOrder S.card A q (first i w))
  have h (i) (hi : i ∈ S) (hq : ∀ j ∈ A, i ∈ A → q i ≤ q j) :
      oneOrder (A.erase i).card M ≤ f i := by
    refine ((hk i hi).sorted _ (erase_subset_erase i ha) q).trans
      ((hk i hi).mono _ _ (fun w => bit_mono ?_))
    exact fun hh => ⟨(early_first hi).mpr hh.1,sorted_first hq hh.2⟩
  have hout : ((S \ A).card:ℝ) * oneOrder A.card M ≤ ∑ i ∈ S \ A, f i := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    simpa only [erase_eq_of_notMem hni] using h i hi (by simp [hni])
  obtain ⟨i,hi,hq⟩ := exists_min_image A q hn
  have hin : oneOrder (A.card-1) M ≤ ∑ i ∈ A, f i := by
    rw [← card_erase_of_mem hi]
    exact (h i (ha hi) (fun j hj _ => hq j hj)).trans
      (single_le_sum (f := f) (fun j hj => nonneg (hk _ (ha hj)).toAverage fun _ =>
        bit_nonneg _) hi)
  have he := add_le_add hout hin
  rw [sum_sdiff ha,card_sdiff_of_subset ha,Nat.cast_sub (card_le_card ha),oneOrder_step hp] at he
  rw [draw,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg M)
    (nonneg hf (fun _ => bit_nonneg _))))
  convert he using 1
  ring

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
