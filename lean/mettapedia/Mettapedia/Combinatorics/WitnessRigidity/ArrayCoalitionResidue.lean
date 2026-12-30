import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionCore

/-!
# A single repeated incidence fixes all positive budgets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


theorem meets_twice (h : ∀ x ∈ column V i, x.val.card = k)
    (hd : (k-1)*(column V i).card = Fintype.card I) :
    ∃ j, 1 < (contact V i j).card := by
  by_contra! h'
  have he := sum_le_sum (s := univ.erase i) (fun j _ => h' j)
  rw [count_contacts,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ] at he
  have hh := sum_congr (s₁ := column V i) (s₂ := column V i) rfl
    (fun x hx => congrArg (fun z => z-1) (h x hx))
  simp only [sum_const,smul_eq_mul,mul_comm (column V i).card,hd] at hh
  have hp := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  omega

theorem one_label {X Y : Type} (A : Finset X) (R : X → Y → Prop) (j : Y) :
    (affected A R j).card + (exposed A R {j}).card = A.card := by
  have hh := accounting A R {j}
  rwa [singleton_biUnion] at hh

theorem repeated_shortens (hi : ({i} : Finset I) ∉ V)
    (hh : 1 < (contact V i j).card) : cost V i < (column V i).card := by
  have he := (maskable hi).augment {j}
  have hc := one_label (column V i) (rivals V i) j
  change (affected (column V i) (rivals V i) j).card > 1 at hh
  rw [card_singleton] at he
  unfold cost
  omega

theorem unit_curve (hv : CoverTwo V) (hk : 2 ≤ k) (hw : ∀ T ∈ V, T.card ≤ k)
    (h : ∀ x ∈ column V i, x.val.card = k)
    (hd : (k-1)*(column V i).card = Fintype.card I) (ht : 0 < t) :
    visible V i t = (column V i).card-1-t := by
  have hi : ({i} : Finset I) ∉ V := by
    intro hi
    have := h ⟨{i},hi⟩ (column_mem.mpr (mem_singleton_self _))
    simp at this
    omega
  have hl := cost_lower hv hk hw hi
  obtain ⟨j,hj⟩ := meets_twice h hd
  have hu := repeated_shortens hi hj
  rw [linear hv hk hw hi (by omega)]
  rw [show k-1 = k-2+1 by omega,add_mul,one_mul] at hd
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
