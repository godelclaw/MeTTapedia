import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeTwoDigits

/-!
# Pair coverage limits the total excess above the mandatory column weight
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}

variable [Fintype I]


theorem Recognizes.floor_weight (h : Recognizes V u) (hu : 0 < u) :
    ∃ d : ℕ, Fintype.card I ≤ d*u ∧ ∀ i, d ≤ (column V i).card := by
  have he : ∃ d : ℕ, Fintype.card I ≤ d*u := ⟨_,Nat.le_mul_of_pos_right _ hu⟩
  refine ⟨Nat.find he,Nat.find_spec he,fun i => Nat.find_min' he ?_⟩
  have hs : (univ : Finset I) ⊆ (column V i).biUnion Subtype.val := by
    intro j _
    obtain ⟨R,hr,hi,hj⟩ := h.meets i j
    exact mem_biUnion.mpr ⟨⟨R,hr⟩,column_mem.mpr hi,hj⟩
  rw [← card_univ]
  exact (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum fun r _ => h.small _ r.property).trans_eq (by simp)))

def excess (V : Finset (Finset I)) (d : ℕ) (i : I) := (column V i).card - d

omit [Fintype I] in
theorem excess_lt (V : Finset (Finset I)) (d : ℕ) (i : I) :
    excess V d i < V.card+1 := by
  have hh := card_le_univ (column V i)
  rw [Fintype.card_coe] at hh
  unfold excess
  omega

theorem excess_sum (h : Recognizes V u) (hd : ∀ i, d ≤ (column V i).card) :
    (∑ i, (2*excess V d i+1)) + 2*Fintype.card I*d ≤ 2*V.card*u+Fintype.card I := by
  have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun (i : I) _ =>
    Nat.sub_add_cancel (hd i))
  have hs := h.total univ
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at ht
  simp only [excess,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one]
  linarith

theorem loss_budget (h : Recognizes V u) (hn : Fintype.card I ≤ d*u)
    (hd : ∀ i, d ≤ (column V i).card) :
    2*(loss (excess V d) u (V.card+1))^2 + 2*(Fintype.card I)^2 ≤
      2*V.card*u^2+Fintype.card I*u := by
  have hh := loss_sq (u := u) (excess_lt V d)
  have he := Nat.mul_le_mul_right u (excess_sum h hd)
  have hg := Nat.mul_le_mul_left (Fintype.card I) hn
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
