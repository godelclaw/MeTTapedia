import Mettapedia.Combinatorics.WitnessRigidity.SpliceStable
import Mettapedia.Combinatorics.WitnessRigidity.SpliceTilt

/-!
# The pair criterion preserves every row of neutral tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

open PercentRead CrossMass

variable {I : Type*} [Fintype I] {U : Bits I → Finset I} {T : I → Bits I → ℝ}
variable {m : Bits I → ℝ} {S : Finset I} {i j : I} {x y : Bits I}

theorem adjusted_mean (hr : Row m T) (y : Bits I) (U : Bits I → Finset I) (S : Finset I) :
    (∑ x, m x * picked (mask U) (adjusted T S x) y) = m y * observedProduct T U y := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_eq_single y]
    · have he : U y = univ.filter (fun i => i ∈ U y) := by ext; simp
      unfold observedProduct
      conv_rhs => rhs; arg 1; rw [he]
      simp [picked,adjusted,mask]
    · intro x _ hx
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i)
        (by simp [adjusted,Ne.symm hi]))
    · simp
  | @insert i S hi ih => exact (erase_adjustment hr hi y (mask U y)).trans ih

/-- Neither product input laws nor positive weights are necessary.
Local neutrality suffices, even if the mask is unstable. -/
theorem normalize (h : Separated (mask U)) (hm : Distribution m) (hr : Row m T) :
    (∑ y, m y * observedProduct T U y) = 1 := by
  simp_rw [← adjusted_mean hr _ U univ]
  rw [sum_comm]
  apply Eq.trans _ hm.total
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,h.resolves.conserve (adjusted_total T x),mul_one]

theorem normalize_minus (hv : Separated (mask U)) (ho : Stable V)
    (hm : Distribution m) (hr : Row m T) :
    (∑ y, m y * observedProduct T (minus U V) y) = 1 :=
  normalize (subtract hv ho) hm hr

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
