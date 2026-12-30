import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionInside

/-!
# Recovering diagonal counts from two repeated contacts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]

variable {f g : I → I} {witness : I → Bool}


theorem diagonal (h : ∀ T ∈ V, T.card = 4) (hn : Fintype.card I+1 = 3*d)
    {x y : I} (hx : i ≠ x) (hy : i ≠ y) (hd : x ≠ y)
    (hc : ∀ j, i ≠ j → joint V i j = if j = x ∨ j = y then 2 else 1) :
    joint V i i = d := by
  let e (j : I) := if j = x ∨ j = y then 1 else 0
  have he : ((univ.erase i).filter fun j => j = x ∨ j = y) = {x,y} := by
    ext j
    simp only [mem_filter,mem_erase,mem_univ,and_true,mem_insert,mem_singleton]
    exact ⟨And.right,fun hh => ⟨hh.elim (fun h => h ▸ hx.symm) (fun h => h ▸ hy.symm),hh⟩⟩
  have hes : ∑ j ∈ univ.erase i, e j = 2 := by
    unfold e
    rw [← sum_filter,he,sum_const,card_pair hd]
    decide
  have ht := sum_congr (s₁ := univ.erase i) (s₂ := univ.erase i) rfl
    (fun j hj => show (contact V i j).card = 1+e j by
      have hh := (mem_erase.mp hj).1.symm
      rw [contact_joint _ hh,hc j hh]
      unfold e
      split <;> decide)
  rw [count_contacts,sum_add_distrib,hes,sum_const,smul_eq_mul,mul_one,
    card_erase_of_mem (mem_univ _),card_univ] at ht
  have hh (t : ↥V) := h _ t.property
  simp only [hh,sum_const,smul_eq_mul,weight_joint] at ht
  have := Fintype.card_pos_iff.mpr (Nonempty.intro i)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
