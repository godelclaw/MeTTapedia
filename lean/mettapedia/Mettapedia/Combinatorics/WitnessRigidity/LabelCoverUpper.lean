import Mettapedia.Combinatorics.WitnessRigidity.LabelRandom

/-!
# A simultaneous family from independent directed labelings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {B K L : Type*} [Fintype B] [Fintype L]

def spoiled (g : B → B → L) (U : Finset B) := U.filter (fun i => Fails id g i U)

theorem spoil_subset {g : B → B → L} {S U : Finset B} (h : S ⊆ spoiled g U) :
    g ∈ badMatrix S := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : i ∈ S
  · simp only [hi,ite_true,deficient,mem_biUnion,mem_univ,true_and]
    obtain ⟨_,_,a,ha⟩ := mem_filter.mp (h hi)
    refine ⟨a,mem_miss.mpr ?_⟩
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact ha j (mem_filter.mp (h hj')).1 hne
  · simp [hi]

def bad (B L : Type*) [Fintype B] [Fintype L] (n : ℕ) : Finset (B → B → L) :=
  (univ.powersetCard (n+1)).biUnion badMatrix

theorem bad_count (n : ℕ) :
    (bad B L n).card * (Fintype.card L^n)^(n+1) ≤
      (Fintype.card B * (Fintype.card L * (Fintype.card L-1)^n))^(n+1) *
        Fintype.card (B → B → L) := by
  apply (Nat.mul_le_mul_right _ (card_biUnion_le (s := univ.powersetCard (n+1))
    (t := badMatrix))).trans
  rw [sum_mul]
  have h (S : Finset B) (hS : S ∈ univ.powersetCard (n+1)) :
      (badMatrix S : Finset (B → B → L)).card * (Fintype.card L^n)^(n+1) ≤
        (Fintype.card L * (Fintype.card L-1)^n)^(n+1) * Fintype.card (B → B → L) := by
    have hc := (mem_powersetCard.mp hS).2
    simpa only [hc] using matrix_count (L := L) hc
  apply (sum_le_sum h).trans
  rw [sum_const,card_powersetCard,card_univ,smul_eq_mul,← mul_assoc,mul_pow (Fintype.card B)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

theorem few [Nonempty L] {n : ℕ}
    (h : Fintype.card B * (Fintype.card L * (Fintype.card L - 1)^n) < Fintype.card L^n) :
    ∃ g : B → B → L, ∀ U, (spoiled g U).card ≤ n := by
  have he := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h (Nat.succ_ne_zero n))
    (Fintype.card_pos (α := B → B → L))
  have hl := (bad_count (B := B) (L := L) n).trans_lt he
  rw [mul_comm _ (Fintype.card (B → B → L))] at hl
  have hb : (bad B L n).card < Fintype.card (B → B → L) := Nat.lt_of_mul_lt_mul_right hl
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card
    (hb.trans_eq (card_univ (α := B → B → L)).symm)
  refine ⟨g,fun U => ?_⟩
  by_contra! hbad
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show n+1 ≤ (spoiled g U).card from hbad)
  exact hg (mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,spoil_subset hs⟩)

omit [Fintype L] in
theorem unblocked [Fintype K] {g : B → B → L} {n : ℕ}
    (hv : ∀ U, (spoiled g U).card ≤ n) (hk : Fintype.card K * n < Fintype.card B) :
    Universal K id g := by
  intro F
  let V := univ.biUnion (fun k => spoiled g (F k))
  have hv' : V.card ≤ Fintype.card K * n := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (s := univ) (fun k _ => hv (F k))).trans (by simp)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    ((hv'.trans_lt hk).trans_eq (card_univ (α := B)).symm)
  refine ⟨i,?_⟩
  intro k hd a
  by_contra he
  apply hi
  refine mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨hd,hd,a,?_⟩⟩
  exact fun y hy hne hya => he ⟨y,hy,hne,hya⟩

theorem probabilistic [Fintype K] [Nonempty L] {n : ℕ}
    (h : Fintype.card B * (Fintype.card L * (Fintype.card L - 1)^n) < Fintype.card L^n)
    (hk : Fintype.card K * n < Fintype.card B) :
    ∃ g : B → B → L, Universal K id g := by
  obtain ⟨g,hg⟩ := few h
  exact ⟨g,unblocked hg hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
