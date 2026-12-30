import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandBalance

/-!
# Local translations and cancellation for disjoint supports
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


def phase (S : Finset I) (y : C) : I → C := fun i => if i ∈ S then y else 0

def Local (P : Finset (Finset I)) (shift : Finset I → (I → C) → C) : Prop :=
  ∀ S ∈ P, ∀ T ∈ P, ∀ σ y,
    (S = T → shift S (σ + phase T y) = shift S σ + y) ∧
    (Disjoint S T → shift S (σ + phase T y) = shift S σ)

def centered (f : C → ℕ) (x : C) : ℤ :=
  (Fintype.card C:ℤ)*f x - (∑ y, f y : ℕ)

theorem centered_sum (f : C → ℕ) (x : C) :
    ∑ y, centered f (x+y) = 0 := by
  have hh : ∑ y, f (x+y) = ∑ y, f y := Equiv.sum_comp (Equiv.addLeft x) f
  simp only [centered,sum_sub_distrib,← mul_sum,← Nat.cast_sum,hh,sum_const,
    card_univ,nsmul_eq_mul]
  simp

theorem centered_bound (f : C → ℕ) (x : C) :
    |centered f x| ≤ (Fintype.card C:ℤ)*(∑ y, f y : ℕ) := by
  have hh : f x ≤ ∑ y, f y := single_le_sum (f := f) (by intros; omega) (mem_univ x)
  have hc : (1:ℤ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  have ht : (0:ℤ) ≤ Fintype.card C := by omega
  unfold centered
  rw [abs_le]
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℤ) |>.mpr hh) ht
  exact ⟨by nlinarith,by linarith [Nat.cast_nonneg (α := ℤ) (∑ y, f y)]⟩

def err (shift : Finset I → (I → C) → C) (L : Finset I → C → ℕ)
    (x : C) (S : Finset I) (σ : I → C) := centered (L S) (x+shift S σ)

variable [Fintype I]

theorem cancel (hl : Local P shift) (hs : S ∈ P) (ht : T ∈ P)
    (hd : Disjoint S T) (L : Finset I → C → ℕ) (x : C) :
    ∑ σ, err shift L x S σ * err shift L x T σ = 0 := by
  let f := fun σ => err shift L x S σ * err shift L x T σ
  have hh (σ : I → C) : ∑ y, f (σ+phase S y) = 0 := by
    have he (y : C) : f (σ+phase S y) =
        centered (L S) ((x+shift S σ)+y) * err shift L x T σ := by
      unfold f err
      rw [(hl S hs S hs σ y).1 rfl,(hl T ht S hs σ y).2 hd.symm,add_assoc]
    simp_rw [he]
    rw [← sum_mul,centered_sum,zero_mul]
  have he (y : C) : ∑ σ, f (σ+phase S y) = ∑ σ, f σ :=
    Equiv.sum_comp (Equiv.addRight (phase S y)) f
  have hz : ∑ y, ∑ σ, f (σ+phase S y) = 0 := by
    rw [sum_comm]
    simp [hh]
  simp_rw [he] at hz
  rw [sum_const,card_univ,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (Fintype.card_pos (α := C)).ne')

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
