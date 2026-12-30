import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorPhase

/-!
# Bounding the error by weighted intersections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {C : Type} [Fintype C] [AddCommGroup C] {P : Finset (Finset I)}
variable {shift : Finset I → (I → C) → C} {L : Finset I → C → ℕ}

variable {W : Finset I → ℕ}


theorem neighbors (hw : ∀ i, ∑ T ∈ P, (if i ∈ T then W T else 0) ≤ u)
    (hs : S.card ≤ b) :
    ∑ T ∈ P, (if Disjoint S T then 0 else W T) ≤ b*u := by
  calc
    _ ≤ ∑ T ∈ P, ∑ i ∈ S, (if i ∈ T then W T else 0) := by
      apply sum_le_sum
      intro T _
      split_ifs with h
      · exact Nat.zero_le _
      obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
      exact le_trans (by rw [ite_eq_left hj]) (single_le_sum
        (f := fun i => if i ∈ T then W T else 0) (by intros; omega) hi)
    _ ≤ b*u := by
      rw [sum_comm]
      exact (sum_le_sum (s := S) fun i _ => hw i).trans (by simpa using Nat.mul_le_mul_right u hs)

variable [Fintype I]

theorem covariance (hl : Local P shift) (hs : S ∈ P) (ht : T ∈ P)
    (hf : ∀ T ∈ P, ∑ y, L T y ≤ W T) (x : C) :
    ∑ σ, err shift L x S σ * err shift L x T σ ≤
      (Fintype.card (I → C):ℤ)*(Fintype.card C:ℤ)^2*W S*
        ((if Disjoint S T then 0 else W T : ℕ):ℤ) := by
  split_ifs with hd
  · simp [cancel hl hs ht hd]
  have hb (U) (hu : U ∈ P) (σ : I → C) :
      |err shift L x U σ| ≤ (Fintype.card C:ℤ)*W U :=
    (centered_bound _ _).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hf U hu) (by positivity))
  apply le_trans (sum_le_sum (s := univ) (fun σ _ =>
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul (hb S hs σ) (hb T ht σ) (abs_nonneg _) (by positivity)))))
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
