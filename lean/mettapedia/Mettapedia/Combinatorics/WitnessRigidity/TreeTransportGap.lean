import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportValue

/-!
# Testing for a benefit from learning the price before choosing a plan
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {d : I → X → Y → ℝ} {s : Finset I} {w : I → ℝ}

theorem gap_eq (hp : Law p) (hq : Law q) (hw : ∀ i ∈ s, 0 < w i) :
    gap p q d s w = 0 ↔ ∃ π, Joint p q π ∧ ∀ i ∈ s, Best p q π (d i) := by
  obtain ⟨π,hj,he⟩ := attained hp hq (total d s w)
  constructor
  · intro h
    refine ⟨π,hj,fun i hi ρ hρ => ?_⟩
    apply le_trans _ (value_le hp hq hρ (d i))
    by_contra! hbad
    have hh : ∑ j ∈ s, w j * value p q (d j) < ∑ j ∈ s, w j * cost π (d j) :=
      sum_lt_sum (fun j hj' => mul_le_mul_of_nonneg_left (value_le hp hq hj _) (hw j hj').le)
        ⟨i,hi,mul_lt_mul_of_pos_left hbad (hw i hi)⟩
    rw [gap,← he,cost_total] at h
    exact (sub_pos.mpr hh).ne' h
  rintro ⟨ρ,hρ,h⟩
  apply le_antisymm _ (gap_nn hp hq d fun i hi => (hw i hi).le)
  rw [gap,sub_nonpos]
  apply le_trans (value_le hp hq hρ _)
  rw [cost_total]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(h i hi).value_eq hρ])

variable [Fintype I]

theorem gap_zero (hp : Law p) (hq : Law q) (hw : ∀ i, 0 < w i) :
    gap p q d univ w = 0 ↔ Common d p q := by
  rw [gap_eq hp hq (fun i _ => hw i)]
  simp [Common]

theorem zero_all {f : I → X → X → ℝ} (hf : ∀ i, Four (f i)) (hw : ∀ i, 0 < w i) :
    (∀ p q, Law p → Law q → gap p q f univ w = 0) ↔ ∀ i j, Four (f i + f j) := by
  rw [← universal_four hf]
  exact ⟨fun h p q hp hq => (gap_zero hp hq hw).mp (h p q hp hq),
    fun h p q hp hq => (gap_zero hp hq hw).mpr (h p q hp hq)⟩


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
