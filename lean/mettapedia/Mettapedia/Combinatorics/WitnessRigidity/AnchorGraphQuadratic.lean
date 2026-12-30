import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphFlip
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphTensor

/-!
# Comparing a signed certificate with a real quadratic form
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y M A K : Type*} [Fintype M] {R : Y → Y → Prop}
variable {c : M → ℤ} {u : M → Y → ℤ} {o : M} {D : ℤ}

variable [Fintype Y] {H : Y → Y → ℝ}

def quad (H : Y → Y → ℝ) (v : Y → ℝ) := ∑ y, ∑ z, H y z * (v y * v z)

def entries (H : Y → Y → ℝ) := ∑ y, ∑ z, H y z

def trace (H : Y → Y → ℝ) := ∑ y, H y y

def Gram (c : M → ℤ) (u : M → Y → ℤ) (y z : Y) := (form c u y z : ℝ)

def Positive (H : Y → Y → ℝ) := ∀ v, 0 ≤ quad H v

theorem pairing (c : M → ℤ) (u : M → Y → ℤ) (H : Y → Y → ℝ) :
    (∑ y, ∑ z, H y z * Gram c u y z) =
      ∑ m, c m * quad H (fun y => (u m y : ℝ)) := by
  unfold Gram form quad
  simp only [Int.cast_sum,Int.cast_mul,mul_sum]
  have he (y) : (∑ z, ∑ m, H y z * (c m * u m y * (u m z : ℝ))) =
      ∑ m, ∑ z, H y z * (c m * u m y * (u m z : ℝ)) := sum_comm
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  ring

theorem gram_positive (hc : ∀ m, 0 ≤ c m) (u : M → Y → ℤ) :
    Positive (Gram c u) := by
  intro v
  have he : quad (Gram c u) v =
      (∑ y, ∑ z, v y * v z * Gram c u y z) := by
    unfold quad
    simp_rw [mul_comm (Gram c u _ _)]
  rw [he,pairing c u (fun y z => v y * v z)]
  apply sum_nonneg
  intro m _
  apply mul_nonneg (by exact_mod_cast hc m)
  unfold quad
  simp_rw [show ∀ y z, v y * v z * ((u m y : ℝ) * u m z) =
    (v y * u m y) * (v z * u m z) from fun _ _ => by ring,← mul_sum,← sum_mul,← sq]
  exact sq_nonneg _

theorem Certificate.floor (h : Certificate R c u o D) (hh : Positive H) :
    (c o : ℝ) * entries H ≤ ∑ y, ∑ z, H y z * Gram c u y z := by
  rw [pairing]
  have he : quad H (fun y => (u o y : ℝ)) = entries H := by simp [quad,h.one,entries]
  rw [← he]
  exact single_le_sum (f := fun m => c m * quad H (fun y => (u m y : ℝ)))
    (fun m _ => mul_nonneg (by exact_mod_cast h.nonnegative m) (hh _)) (mem_univ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
