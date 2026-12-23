import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawOptimal

/-!
# Randomizing among plans preserves both marginals
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y Z T : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {f : X → Z} {g : Y → Z}
variable {I : Type*} [Fintype I]

def blend (u : I → ℝ) (P : I → X × Y → ℝ) (z : X × Y) := ∑ i, u i * P i z

theorem blend_joint {u : I → ℝ} (hu : Law u) {P : I → X × Y → ℝ}
    (h : ∀ i, Joint p q (P i)) : Joint p q (blend u P) := by
  constructor
  · intro z
    exact sum_nonneg fun i _ => mul_nonneg (hu.nn i) ((h i).nn z)
  · intro x
    unfold blend
    rw [sum_comm]
    simp_rw [← mul_sum,fun i => (h i).row x]
    rw [← sum_mul,hu.total,one_mul]
  · intro y
    unfold blend
    rw [sum_comm]
    simp_rw [← mul_sum,fun i => (h i).col y]
    rw [← sum_mul,hu.total,one_mul]

theorem blend_mean (u : I → ℝ) (P : I → X × Y → ℝ) (w : X × Y → ℝ) :
    mean (blend u P) w = ∑ i, u i * mean (P i) w := by
  simp only [mean,blend,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem exchange (u : I → ℝ) (p : X → ℝ) (a : I → X → ℝ) :
    ∑ i, u i * mean p (a i) = mean p (fun x => ∑ i, u i * a i x) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
