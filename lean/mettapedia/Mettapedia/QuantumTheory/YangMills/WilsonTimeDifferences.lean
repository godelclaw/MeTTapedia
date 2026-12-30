import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain

/-!
# Comparing time differences at the scale of each discarded variance

Take a different pair of original marks at each depth. For a common
difference the integrated conditional variances, together with the
variance of the final projected difference, sum to its original variance.
Therefore measuring one term on each of several different time differences
costs the sum of their original variances. There is no iterated loss from
the projections. The final time comparison needs an additional lower
bound on the measured terms.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain

open WilsonDyadicGeometry SU2WilsonAveragedBlock WilsonBlockElimination

/-- Each contribution to the diagonal covariance is nonnegative, also
after any number of changes to the prior. -/
theorem contribution_nonneg (n : ℕ) (s : ℝ) : ∀ j (W : C(Field (scaleIndex n j), ℝ))
    (hW : ∀ U, 0 < W U) (F : C(Field (scaleIndex n j), ℝ)) (i : Fin j),
    0 ≤ contribution n s j W hW F F i := by
  intro j
  induction j with
  | zero => intro W hW F i; exact Fin.elim0 i
  | succ j ih =>
    intro W hW F i
    let V := coarseDensity (scaleIndex n j) s W
    let hV := coarseDensity_pos (scaleIndex n j) s W hW
    let P := project (scaleIndex n j) s W hW
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · have h := WilsonKernelTransport.averaged_abs_remainder_le_variances volume volume
        (kernel (scaleIndex n j) s) W hW F F
      let R := P (F*F)-P F*P F
      change expectation volume V |R| ≤
        (expectation volume V R + expectation volume V R)/2 at h
      have hh := expectation_nonneg volume V |R| hV (fun x ↦ abs_nonneg _)
      simp only [contribution,Fin.cases_zero]
      change 0 ≤ expectation volume V R
      linarith
    · simpa only [contribution,Fin.cases_succ] using ih V hV (P F) k

variable (n j : ℕ) (s : ℝ) (W : C(Field (scaleIndex n j), ℝ))
    (hW : ∀ U, 0 < W U)

/-- Slot zero is the final field. Successor slots are the successive
discarded variances, starting with the input step. -/
def varianceSlot (F : C(Field (scaleIndex n j), ℝ)) : Fin (j+1) → ℝ :=
  Fin.cases (covariance volume (density n s j W) (mark n s j W hW F) (mark n s j W hW F))
    (contribution n s j W hW F F)

theorem varianceSlot_nonneg (F : C(Field (scaleIndex n j), ℝ)) (i : Fin (j+1)) :
    0 ≤ varianceSlot n j s W hW F i := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp only [varianceSlot, Fin.cases_zero]
    exact covariance_self_nonneg _ _ _ (density_pos n s j W hW)
  · simpa only [varianceSlot, Fin.cases_succ] using contribution_nonneg n s j W hW F k

theorem sum_varianceSlot (F : C(Field (scaleIndex n j), ℝ)) :
    ∑ i, varianceSlot n j s W hW F i = covariance volume W F F := by
  simp only [varianceSlot, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
  exact (covariance_ledger n s j W hW F F).symm

theorem varianceSlot_le (F : C(Field (scaleIndex n j), ℝ)) (i : Fin (j+1)) :
    varianceSlot n j s W hW F i ≤ covariance volume W F F := by
  rw [← sum_varianceSlot n j s W hW F]
  exact single_le_sum (fun k _ ↦ varianceSlot_nonneg n j s W hW F k) (mem_univ i)

/-- Half the variance of a difference in the selected slot. -/
def differenceSlot (F G : C(Field (scaleIndex n j), ℝ)) (i : Fin (j+1)) :=
  varianceSlot n j s W hW (F-G) i / 2

theorem sum_differenceSlot (F G : C(Field (scaleIndex n j), ℝ)) :
    ∑ i, differenceSlot n j s W hW F G i =
      (covariance volume W F F + covariance volume W G G)/2 - covariance volume W F G := by
  simp only [differenceSlot, ← sum_div, sum_varianceSlot, covariance_sub_self]
  ring

/-- The diagonal of the array of projected differences is controlled
by the original time comparisons. The weights may depend on depth. -/
theorem weighted_difference_le (F : C(Field (scaleIndex n j), ℝ))
    (G : Fin (j+1) → C(Field (scaleIndex n j), ℝ)) (w : Fin (j+1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * differenceSlot n j s W hW F (G i) i ≤
      ∑ i, w i * ((covariance volume W F F + covariance volume W (G i) (G i))/2 -
        covariance volume W F (G i)) := by
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [← sum_differenceSlot n j s W hW F (G i)]
  exact single_le_sum (fun k _ ↦ div_nonneg
    (varianceSlot_nonneg n j s W hW (F-G i) k) (by norm_num)) (mem_univ i)

/-- A sufficient inequality on each step. The permitted errors are
fractions of the original variance. The same estimate allows errors
proportional to a smaller, transported variance. -/
theorem difference_lower_of_slots (F : C(Field (scaleIndex n j), ℝ))
    (G : Fin (j+1) → C(Field (scaleIndex n j), ℝ)) (w e : Fin (j+1) → ℝ)
    {ε : ℝ} (he : ∑ i, e i ≤ ε)
    (h : ∀ i, varianceSlot n j s W hW F i ≤
        w i * differenceSlot n j s W hW F (G i) i + e i * covariance volume W F F) :
    (1-ε) * covariance volume W F F ≤
      ∑ i, w i * differenceSlot n j s W hW F (G i) i := by
  have H := sum_le_sum (s := univ) (fun i _ ↦ h i)
  rw [sum_varianceSlot, sum_add_distrib, ← sum_mul] at H
  linarith [mul_le_mul_of_nonneg_right he (covariance_self_nonneg volume W F hW)]

/-- A common time comparison needs only the sum of the prices times
the lags. An additive error is retained for finite time circles. -/
theorem time_difference_bound (F : C(Field (scaleIndex n j), ℝ))
    (G : Fin (j+1) → C(Field (scaleIndex n j), ℝ)) (w h : Fin (j+1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) {c δ : ℝ} (err : Fin (j+1) → ℝ)
    (hlower : c * covariance volume W F F ≤
      ∑ i, w i * differenceSlot n j s W hW F (G i) i)
    (hupper : ∀ i, (covariance volume W F F + covariance volume W (G i) (G i))/2 -
      covariance volume W F (G i) ≤ h i * δ + err i) :
    c * covariance volume W F F ≤
      (∑ i, w i * h i) * δ + ∑ i, w i * err i := by
  refine hlower.trans ((weighted_difference_le n j s W hW F G w hw).trans ?_)
  rw [sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (hupper i) (hw i)).trans_eq
    (by ring)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain
