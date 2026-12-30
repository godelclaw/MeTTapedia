import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorCovariance

/-!
# A simultaneous squared error estimate for all coordinates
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

variable [Fintype I]


theorem energy (hl : Local P shift) (hf : ∀ S ∈ P, ∑ y, L S y ≤ W S)
    (hw : ∀ i, ∑ T ∈ P, (if i ∈ T then W T else 0) ≤ u)
    (hs : ∀ S ∈ P, S.card ≤ b) (hn : ∑ S ∈ P, W S ≤ n) (x : C) :
    ∑ σ, (∑ S ∈ P, err shift L x S σ)^2 ≤
      (Fintype.card (I → C):ℤ)*(Fintype.card C:ℤ)^2*n*(b*u:ℕ) := by
  let a := (Fintype.card (I → C):ℤ)*(Fintype.card C:ℤ)^2
  have ha : 0 ≤ a := by unfold a; positivity
  have he (S) (hh : S ∈ P) :
      ∑ σ, ∑ T ∈ P, err shift L x S σ * err shift L x T σ ≤
        a*W S*(b*u:ℕ) := by
    rw [sum_comm]
    apply (sum_le_sum (s := P) (fun T ht => covariance hl hh ht hf x)).trans
    rw [← mul_sum,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast neighbors hw (hs S hh)) (by positivity)
  have he' := sum_le_sum he
  rw [← sum_mul,← mul_sum,← Nat.cast_sum, sum_comm] at he'
  have hg (σ : I → C) : (∑ S ∈ P, err shift L x S σ)^2 =
      ∑ S ∈ P, ∑ T ∈ P, err shift L x S σ * err shift L x T σ := by
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [hg]
  apply he'.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) ha) (by positivity)

theorem simultaneous (hl : Local P shift) (hf : ∀ S ∈ P, ∑ y, L S y ≤ W S)
    (hw : ∀ i, ∑ T ∈ P, (if i ∈ T then W T else 0) ≤ u)
    (hs : ∀ S ∈ P, S.card ≤ b) (hn : ∑ S ∈ P, W S ≤ n) :
    ∃ σ, ∀ x, (∑ S ∈ P, err shift L x S σ)^2 ≤
      (Fintype.card C:ℤ)^3*n*(b*u:ℕ) := by
  let f := fun σ => ∑ x, (∑ S ∈ P, err shift L x S σ)^2
  have he : ∑ σ, f σ ≤ (Fintype.card (I → C):ℤ)*((Fintype.card C:ℤ)^3*n*(b*u:ℕ)) := by
    unfold f
    rw [sum_comm]
    apply (sum_le_sum fun x _ => energy hl hf hw hs hn x).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨σ,_,hσ⟩ := univ.exists_min_image f univ_nonempty
  have hh := (sum_le_sum hσ).trans he
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  refine ⟨σ,fun x => ?_⟩
  apply le_trans _ (le_of_mul_le_mul_left hh
    (by exact_mod_cast Fintype.card_pos (α := I → C)))
  exact single_le_sum (f := fun x => (∑ S ∈ P, err shift L x S σ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ x)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
