import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportSavings

/-!
# Equality at the upper bound for unit prices
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {d : I → X → Y → ℝ}

theorem saving_formula (d : I → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    saving d p q = value p q (price d) - ∑ i, value p q (d i) := by
  simp [saving,gap,price]

theorem maximum_iff (hp : Law p) (hq : Law q) (hd : ∀ i, UnitPrice (d i))
    (hk : 1 < Fintype.card I) :
    saving d p q = (Fintype.card I : ℝ) - 1 ↔
      (∀ i, value p q (d i) = 0) ∧ value p q (price d) = (Fintype.card I : ℝ) - 1 := by
  constructor
  · intro h
    have hu := by_agreement hp hq hd
    rw [h,mul_comm _ ((Fintype.card I : ℝ)-1)] at hu
    have ha : (0:ℝ) < Fintype.card I - 1 := sub_pos.mpr (by exact_mod_cast hk)
    have he := le_antisymm (separate_le hp hq hd) (le_of_mul_le_mul_left hu ha)
    simp only [separate,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
    have hz : ∑ i, value p q (d i) = 0 := by linarith
    have hv (i) := value_nn hp hq (fun x y => (hd i x y).1)
    rw [saving_formula,hz,sub_zero] at h
    exact ⟨fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).mp hz i (mem_univ _),h⟩
  rintro ⟨h,hc⟩
  simp [saving_formula,h,hc]

theorem second_hit (hp : Law p) (hq : Law q) (hd : ∀ i, UnitPrice (d i))
    {π : X × Y → ℝ} (hj : Joint p q π) {i j : I} (hne : j ≠ i)
    (hi : cost π (d i) = 0) (hh : cost π (d j) < 1) :
    value p q (price d) < (Fintype.card I : ℝ) - 1 := by
  apply lt_of_le_of_lt (value_le hp hq hj _)
  rw [price,cost_total,← sum_erase_add _ _ (mem_univ i),one_mul,hi,add_zero]
  have hn := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  apply lt_of_lt_of_eq (b := ∑ _ ∈ univ.erase i, (1:ℝ))
  · simp only [one_mul]
    exact sum_lt_sum (fun k _ => cost_le_one hp hj (hd k))
      ⟨j,mem_erase.mpr ⟨hne,mem_univ _⟩,hh⟩
  simp [card_erase_of_mem,Nat.cast_sub (show 1 ≤ Fintype.card I from hn)]

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
