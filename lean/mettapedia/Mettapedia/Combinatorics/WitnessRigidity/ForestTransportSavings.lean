import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportThreshold

/-!
# The sum of separately attainable agreement probabilities bounds the saving
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

abbrev price (d : I → X → Y → ℝ) := total d univ (fun _ => 1)

def saving (d : I → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :=
  gap p q d univ (fun _ => 1)

def separate (d : I → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :=
  ∑ i, (1 - value p q (d i))

variable {p : X → ℝ} {q : Y → ℝ} {d : I → X → Y → ℝ}
variable (hp : Law p) (hq : Law q) (hd : ∀ i, UnitPrice (d i))

theorem saving_eq (d : I → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    saving d p q = value p q (price d) - (Fintype.card I - separate d p q) := by
  simp [saving,gap,separate,sum_sub_distrib,price]

include hp hq hd in
theorem choose_one (i : I) :
    value p q (price d) ≤ Fintype.card I - 1 + value p q (d i) := by
  obtain ⟨π,hπ,he⟩ := attained hp hq (d i)
  apply le_trans (value_le hp hq hπ _)
  rw [price,cost_total,← sum_erase_add _ _ (mem_univ i),one_mul,he]
  refine add_le_add_left ?_ _
  have hn := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  apply le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun j _ => ?_))
  · simp [card_erase_of_mem,Nat.cast_sub (show 1 ≤ Fintype.card I from hn)]
  rw [one_mul]
  exact cost_le_one hp hπ (hd j)

include hp hq hd in
theorem by_agreement :
    (Fintype.card I : ℝ) * saving d p q ≤ (Fintype.card I - 1 : ℝ) * separate d p q := by
  have hh (i : I) : saving d p q ≤ separate d p q - (1 - value p q (d i)) := by
    rw [saving_eq]
    linarith [choose_one hp hq hd i]
  have hs := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  rw [sub_mul,one_mul]
  exact hs

include hp hq hd in
theorem separate_le : separate d p q ≤ Fintype.card I := by
  have hs := sum_le_sum (s := univ) (fun i _ => sub_le_self (1:ℝ)
    (value_nn hp hq (fun x y => (hd i x y).1)))
  simpa [separate] using hs

include hp hq hd in
theorem maximum [Nonempty I] : saving d p q ≤ (Fintype.card I : ℝ) - 1 := by
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h : (0:ℝ) ≤ Fintype.card I - 1 := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_comm _ ((Fintype.card I : ℝ) - 1)]
  exact (by_agreement hp hq hd).trans (mul_le_mul_of_nonneg_left (separate_le hp hq hd) h)

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
