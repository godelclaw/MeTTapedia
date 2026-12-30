import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandTotal

/-!
# Charging the original incidence budget once across all bands
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}

open Real

variable {x y δ α β ε ρ κ : ℝ}

variable [Fintype I]


theorem weight_cost (hv : Recognizes V u) (hd : ∀ i, d ≤ (column V i).card) :
    (∑ i, (excess V d i:ℝ))+(Fintype.card I:ℝ)*d ≤ (V.card:ℝ)*u := by
  have he : (∑ i, excess V d i)+Fintype.card I*d ≤ V.card*u := by
    have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun (i : I) _ =>
      Nat.sub_add_cancel (hd i))
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hh
    exact hh.le.trans (hv.total _)
  exact_mod_cast he

theorem charges (hv : Recognizes V u) (hd : ∀ i, d ≤ (column V i).card)
    (hn : Fintype.card I ≤ d*u) (hu : 0 < u)
    (he : x*u = Fintype.card I) (hp : 0 ≤ ρ) (b : ℕ) :
    ∑ i, charge V d b ρ i ≤ ((1+4/b)*x+ρ*(V.card-x^2))*u := by
  have hx : x ≤ d := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < u by exact_mod_cast hu)
    rw [he]
    exact_mod_cast hn
  have ht := weight_cost hv hd
  have hh : ∑ i, (excess V d i:ℝ) ≤ ((V.card:ℝ)-x^2)*u := by
    have hl := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    rw [← he] at hl ht
    linarith
  simp only [charge,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← he]
  linarith [mul_le_mul_of_nonneg_left hh hp]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
