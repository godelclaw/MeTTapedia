import Mettapedia.Combinatorics.WitnessRigidity.Grouping

/-!
# Optimal physical reading order for one ternary check

The maximum number of live classes across cuts of the best order
is three, four or six. The number of repeated checked labels alone
decides which. This remains exact over all fields for sums of products
and for nondegenerate independent two-bias queries.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {M H B : Finset J} {o : ι → ℕ} {a : F}
  {j : J} {i : ι} {r n : ℕ}

theorem Grouped.cost (h : Grouped D o (priority D H B))
    (hb : B ⊆ repeated D H) (size : B.card = (repeated D H).card/2)
    (hd : D.Covers M) (a : F) :
    orderBound D M H a o (threshold (repeated D H).card) := by
  intro n
  rcases (seen D o n ∩ remaining D o n).eq_empty_or_nonempty with e|⟨j,hj⟩
  · apply (ternaryWidth.upper ..).trans
    rw [e,inter_empty,card_empty,pow_zero,one_mul]
    unfold threshold
    split_ifs <;> omega
  obtain ⟨hl,hr⟩ := mem_inter.mp hj
  rcases h.private_count hl hr M with l|l
  · apply (ternaryWidth.single (h.one n) _).trans
    unfold threshold
    split_ifs <;> omega
  · rw [ternaryWidth.swap (seen_cover hd _ _)]
    apply (ternaryWidth.single (by rw [inter_comm]; exact h.one n) _).trans
    rw [card_sdiff_of_subset hb] at l
    unfold threshold
    split_ifs <;> omega

theorem order_iff [Fintype J] (hd : D.Covers M) (hH : H ⊆ M) (hk : 4 ≤ H.card) :
    (∃ o, Function.Injective o ∧ orderBound D M H a o r) ↔
      threshold (repeated D H).card ≤ r := by
  constructor
  · rintro ⟨o,ho,h⟩
    exact h.lower hd hH hk ho
  · intro h
    obtain ⟨B,hb,hs⟩ := exists_subset_card_eq (Nat.div_le_self (repeated D H).card 2)
    obtain ⟨o,ho⟩ := grouped_exists D (priority D H B)
    exact ⟨o,ho.inj,fun n => (ho.cost hb hs hd a n).trans h⟩

variable {K : Type*} [Field K]

def LinearWidth (f : Finset ι → K) (r : ℕ) :=
  ∃ o : ι → ℕ, Function.Injective o ∧ ∀ n : ℕ,
    FactorsAcross (Fin r) (before o n) (before o n)ᶜ f

theorem CopyMap.Covers.cut_iff (hd : D.Covers M) :
    FactorsAcross (Fin r) (before o n) (before o n)ᶜ (truth K ((slice M H a).image D.out)) ↔
      ternaryWidth M H (seen D o n) (remaining D o n) a ≤ r := by
  have b := hd.blocks (U := before o n) (V := (before o n)ᶜ)
    disjoint_compl_right (by simp) (checks H) a
  rw [slice_eq_fibre]
  have h := b.iff (K := K) (J := Fin r)
  rw [Fintype.card_fin] at h
  exact h

theorem CopyMap.Covers.width_iff [Fintype J] (hd : D.Covers M)
    (hH : H ⊆ M) (hk : 4 ≤ H.card) :
    LinearWidth (truth K ((slice M H a).image D.out)) r ↔
      threshold (repeated D H).card ≤ r := by
  simp only [LinearWidth,hd.cut_iff]
  exact order_iff hd hH hk

variable {A : Finset (Finset ι)}

theorem LinearWidth.iff_bias {p q : ι → K} (hne : ∀ i, p i ≠ q i) :
    LinearWidth (fun x => partition A (bernoulli (Channel.chooseBias p q x))) r ↔
      LinearWidth (truth K A) r := by
  unfold LinearWidth
  have h (U : Finset ι) := FactorsAcross.iff_bias (J := Fin r) A p q hne
    (U := U) (V := Uᶜ) disjoint_compl_right (by simp)
  simp only [h]

theorem CopyMap.Covers.bias_width_iff [Fintype J] (hd : D.Covers M)
    (hH : H ⊆ M) (hk : 4 ≤ H.card) {p q : ι → K} (hne : ∀ i, p i ≠ q i) :
    LinearWidth (fun x =>
      WitnessRigidity.partition ((slice M H a).image D.out) (bernoulli (Channel.chooseBias p q x))) r ↔
      threshold (repeated D H).card ≤ r :=
  (LinearWidth.iff_bias hne).trans (hd.width_iff hH hk)

end Mettapedia.Combinatorics.WitnessRigidity
