import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionDefect

/-!
# All repeated contacts are paid for by one column's excess
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def contact (V : Finset (Finset I)) (i j : I) := affected (column V i) (rivals V i) j
def multiple (V : Finset (Finset I)) (i : I) :=
  univ.filter fun j => 1 < (contact V i j).card
def defect (V : Finset (Finset I)) (i : I) (k : ℕ) :=
  (k-1)*(column V i).card-(Fintype.card I-1)

omit [Fintype I] in
theorem contact_card (hv : CoverTwo V) (hne : i ≠ j) : 1 ≤ (contact V i j).card := by
  obtain ⟨T,ht,hi,hj⟩ := hv _ _ hne
  exact card_pos.mpr ⟨⟨T,ht⟩,mem_filter.mpr ⟨column_mem.mpr hi,hne,hj⟩⟩

theorem count_contacts (V : Finset (Finset I)) (i : I) :
    ∑ j ∈ univ.erase i, (contact V i j).card =
      ∑ x ∈ column V i, (x.val.card-1) := by
  let Z (x : ↥V) := x.val.erase i
  have hh (j : I) : degree (column V i) Z j = (contact V i j).card := by
    unfold degree contact affected
    apply congrArg Finset.card
    ext x
    rw [mem_filter,mem_filter]
    simp [Z,rivals,ne_comm]
  have hz : contact V i i = ∅ := by simp [contact,affected,rivals]
  have he := weight_eq (column V i) Z
  simp_rw [hh] at he
  rw [← sum_erase_add _ _ (mem_univ i),hz,card_empty,add_zero] at he
  rw [← he]
  exact sum_congr rfl fun x hx => card_erase_of_mem (column_mem.mp hx)

theorem repeated (hv : CoverTwo V) (hw : ∀ T ∈ V, T.card ≤ k) (i : I) :
    ∑ j ∈ univ.erase i, ((contact V i j).card-1) ≤ defect V i k := by
  have hh := sum_congr (s₁ := univ.erase i) (s₂ := univ.erase i) rfl
    (fun j hj => Nat.sub_add_cancel (contact_card hv (mem_erase.mp hj).1.symm))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),
    card_univ,count_contacts] at hh
  have hc := sum_le_sum (s := column V i) (fun x _ => Nat.sub_le_sub_right (hw _ x.property) 1)
  rw [sum_const,smul_eq_mul,mul_comm] at hc
  unfold defect
  omega

theorem size_multiple (hv : CoverTwo V) (hw : ∀ T ∈ V, T.card ≤ k) (i : I) :
    (multiple V i).card ≤ defect V i k ∧
    ((multiple V i).biUnion (contact V i)).card ≤ 2*defect V i k := by
  have hs : multiple V i ⊆ univ.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    have he := (mem_filter.mp hj).2
    rintro rfl
    simp [contact,affected,rivals] at he
  have hh := (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
    Nat.zero_le ((contact V i j).card-1))).trans (repeated hv hw i)
  have he := sum_le_sum (s := multiple V i) (fun j hj =>
    show 1 ≤ (contact V i j).card-1 by have := (mem_filter.mp hj).2; omega)
  rw [sum_const,smul_eq_mul,mul_one] at he
  refine ⟨he.trans hh,card_biUnion_le.trans ?_⟩
  have ht := sum_congr (s₁ := multiple V i) (s₂ := multiple V i) rfl
    (fun j hj => Nat.sub_add_cancel (contact_card hv (mem_erase.mp (hs hj)).1.symm))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at ht
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
