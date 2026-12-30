import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorMoment

/-!
# Contacts with a shortest column supply the two moments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {P : Finset (Finset J)} {τ : J → Fin r} {G : Finset I}
variable {F : Finset J → Mask r l → Fin t → Finset I}
variable {Z : I → Finset J} {X Y : Finset J}

variable {z : I → ℕ} {H : Finset I}

variable [Fintype I] {o : I}


def contacts (V : Finset (Finset I)) (o i : I) := column V o ∩ column V i

omit [Fintype I] in
theorem contact_nonempty (hv : Recognizes V u) (o i : I) :
    (contacts V o i).Nonempty := by
  obtain ⟨T,ht,ho,hi⟩ := hv.meets o i
  exact ⟨⟨T,ht⟩,mem_inter.mpr ⟨column_mem.mpr ho,column_mem.mpr hi⟩⟩

omit [Fintype I] in
theorem contact_degree (hv : Recognizes V u) (G : Finset I) (o : I) (j : ↥V) :
    (G.filter fun i => j ∈ contacts V o i).card ≤ u := by
  apply le_trans _ (hv.small _ j.property)
  apply card_le_card
  intro i hi
  exact column_mem.mp (mem_inter.mp (mem_filter.mp hi).2).2

theorem contact_moment (hv : Recognizes V u) (o : I) :
    (∑ i, ((contacts V o i).card-1)) + Fintype.card I ≤ (column V o).card*u := by
  have hh (i : I) (_ : i ∈ (univ : Finset I)) :
      (contacts V o i).card - 1 + 1 = (contacts V o i).card :=
    Nat.sub_add_cancel (card_pos.mpr (contact_nonempty hv o i))
  have he := sum_congr rfl hh
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at he
  rw [he]
  have hw (x : ↥V) : degree univ (column V) x ≤ u :=
    (degree_le (T := x.val) (fun _ hi => column_mem.mp hi)).trans (hv.small _ x.property)
  have hc := overlap_bound hw (column V o)
  apply le_trans _ hc
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro x hx
  let : DecidableEq (↥V) := fun a b => Classical.propDecidable (a = b)
  exact mem_inter.mpr (by unfold contacts at hx; simpa only [mem_inter] using hx)

theorem excess_moment (hv : Recognizes V u) (hd : ∀ i, d ≤ (column V i).card)
    (hm : V.card ≤ k^2) :
    (∑ i, excess V d i) + d*Fintype.card I ≤ k^2*u := by
  have hh := excess_sum hv hd
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at hh
  linarith [Nat.mul_le_mul_right u hm]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
