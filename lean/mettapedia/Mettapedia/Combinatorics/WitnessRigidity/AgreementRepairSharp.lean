import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairPath
import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairLayers

/-!
# Sharpness on a common space with the same readings on both sides
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical

namespace Path

variable {m : ℕ}

theorem price (hm : 0 < m) :
    (m:ℝ) * loss (Z := fun _ => ℕ) observe observe (group m true) (group m false) ≤ 1 := by
  let d (i : Fin 2) := miss (observe (m := m) i) (observe (m := m) i)
  have he : value (group m true) (group m false) (d 0) = 0 := by
    have hh := pair_list (injective m true) (injective m false) hm (d 0)
    apply le_antisymm _ (value_nn (law hm _) (law hm _) fun x y => (unit_miss _ _ x y).1)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
    rw [mul_zero]
    exact hh.trans (by simp [d,observe,miss,side])
  have hh := pair_list (injective m true)
    ((injective m false).comp (finRotate m).injective) hm (d 1)
  rw [relabel] at hh
  change (m:ℝ) * (∑ i, value _ _ (d i)) ≤ 1
  rw [Fin.sum_univ_two,he,zero_add]
  apply hh.trans
  cases m with
  | zero => omega
  | succ k =>
    rw [sum_eq_single (Fin.last k)]
    · exact (unit_miss _ _ _ _).2
    · rintro ⟨i,hi⟩ _ h
      have hh' : i < k := by
        have hn : i ≠ k := fun he => h (Fin.ext he)
        omega
      simp [d,observe,miss,side,finRotate_of_lt hh']
    · simp

theorem sharp (hm : 0 < m) {C : ℝ} :
    Repair (Z := fun _ => ℕ) (observe (m := m)) (observe (m := m)) C ↔ (m:ℝ) ≤ C := by
  rw [criterion]
  constructor
  · intro h
    have hh := h _ _ (law hm true) (law hm false) (blocked m)
    exact le_of_mul_le_mul_right ((price hm).trans hh) ((blocked m).positive (law hm _) (law hm _))
  intro h p q hp hq hb
  have he := (criterion _).mp (common_two (T := fun _ => ℕ) observe) _ _ hp hq hb
  simp [Fintype.card_prod] at he
  exact he.trans (mul_le_mul_of_nonneg_right h (loss_nn hp hq _ _))

end Path

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
