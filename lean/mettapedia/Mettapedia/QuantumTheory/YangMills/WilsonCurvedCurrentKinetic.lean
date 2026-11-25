import Mettapedia.ProbabilityTheory.LocalConvexityPartition
import Mettapedia.QuantumTheory.YangMills.WilsonCollarWindingSource
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedHistoryHessian

/-!
# Localizing the current kinetic reserve

The aligned Wilson Gram controls current mass at every flat retained
field. A curvature comparison on a squared partition of the rooted
directions transfers this estimate with a debit on full history mass.
For the exact two-kernel cost, the complete winding tilt and the
curvature contact fit that debit. The positive joint floor restores
a current reserve and a separate complementary mass reserve.
-/

noncomputable section
set_option autoImplicit false

open Finset
open scoped Classical ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvedCurrentKinetic

open StrongCouplingCrossing (Plaquette holonomy linkAt)
open WilsonDyadicGeometry (doubleIndex scaleIndex)
open SU2WilsonCoordinates (quaternion haarPotential contDiffAt_haarPotential
  norm_haarPotential_hessian_le)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRooted (RootIndex Tangent rootedChart)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedRootedHistory (NoiseIndex)
open SU2WilsonAveragedSmallFieldHessian (fixedChartCost fixedLogHamiltonian)
open WilsonHaarCompensation (contDiff_fixedChartCost)
open WilsonBoundaryScoreForcing (coarsestL currentRate)
open WilsonKernelForceRemainder (coarsestRoots)
open WilsonCurrentScoreForcing (topL)
open WilsonCurvedHistoryHessian (gram)
open WilsonHistoryLocalConfinement (curvedHessianRate curvedRegularRadius)
open WilsonHistoryLocalConfinement (curvedHessianRate_pos curvedRegularRadius_pos)
open WilsonCollarWindingSource (sourcedLogHamiltonian sourcedLogHamiltonian_entry_wide_weighted_gap)
open WilsonConditionalReference
  (referenceWeightedHessianBudget referenceWeightedHessianBudget_pos)
open WilsonKineticWinding (integerEnergy)
open WilsonConditionalWinding (integerEnergy_smooth)
open WilsonKineticResponse (sourceRate)
open Mettapedia.ProbabilityTheory.LocalConvexity
open Mettapedia.ProbabilityTheory.LogConcave (hessian_comp_linear_apply_on_open)

/-- The leading aligned Gram includes every history layer, while
the right kinetic quantity counts the coarsest eliminated roots. -/
theorem currentRate_mass_le_flat_gram (n j : ℕ) {α : ℝ} (hα : 4 ≤ α)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (A : HistoryTangent n j) :
    currentRate * mass (coarsestL n j A) ≤ gram n j α V A := by
  rw [WilsonCurvedHistoryHessian.gram_eq_rows n j (by linarith) V hV A]
  exact WilsonBoundaryScoreForcing.coarsest_kinetic_gap hα n j V hV A

/-- Full normalized group cost in log directions, with the complete
selected current source. The log Haar correction is added separately
when considering the Lebesgue density of rooted logarithms. -/
def sourcedChartCost (n k : ℕ) (β β' t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : HistoryTangent n 1) : ℝ :=
  fixedChartCost n 1 β 4 V B - (t * β') * integerEnergy k T (rootedChart n V (coarsestL n 1 B))

private theorem coarsest_mass_le (n : ℕ) (A : HistoryTangent n 1) :
    mass (coarsestL n 1 A) ≤ mass A := by
  let e := coarsestRoots n 1
  change (∑ i : RootIndex n, ‖A (e i)‖^2) ≤ ∑ i : NoiseIndex n 1, ‖A i‖^2
  rw [← sum_map univ e (fun i => ‖A i‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem top_mass_le (n : ℕ) (A : HistoryTangent n 1) :
    mass (topL n 1 A) ≤ mass A := by
  let e : RootIndex (scaleIndex n 1) ↪ NoiseIndex n 1 :=
    ⟨fun i => .inr i, fun _ _ h => Sum.inr.inj h⟩
  change (∑ i : RootIndex (scaleIndex n 1), ‖A (e i)‖^2) ≤ ∑ i : NoiseIndex n 1, ‖A i‖^2
  rw [← sum_map univ e (fun i => ‖A i‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem coarsest_energy_hessian_at_zero (n k : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : HistoryTangent n 1) :
    let E (B : HistoryTangent n 1) := integerEnergy k T (rootedChart n V (coarsestL n 1 B))
    |fderiv ℝ (fderiv ℝ E) 0 A A| ≤ referenceWeightedHessianBudget * mass A := by
  intro E
  let L := coarsestL n 1
  let F (B : Tangent n) := integerEnergy k T (rootedChart n V B)
  have hF : ContDiffOn ℝ 2 F (Metric.ball 0 1) :=
    (integerEnergy_smooth n k V T).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hz : L 0 ∈ Metric.ball (0 : Tangent n) 1 := by simp
  rw [show E = (fun B => F (L B)) by rfl,
    hessian_comp_linear_apply_on_open F L Metric.isOpen_ball hF 0 A A hz, map_zero]
  have h := WilsonConditionalWindingSource.integerEnergy_weighted_hessian_bound_ratio
    n k V T 0 (L A) (by simp) (fun _ => 1) (fun _ => zero_lt_one)
    (a := 0) le_rfl (by positivity [WilsonKineticReference.factorDecayRate_pos])
    (by simp) (by simp [WilsonConditionalCenter.centerRate_pos.le])
  have h' : |fderiv ℝ (fderiv ℝ F) 0 (L A) (L A)| ≤
      referenceWeightedHessianBudget * mass (L A) := by
    have hun : ∀ B : Tangent n, scale (fun _ => 1) B = B := fun B =>
      funext (fun _ => one_smul ℝ _)
    simpa only [one_pow, hun] using h
  exact h'.trans (mul_le_mul_of_nonneg_left (coarsest_mass_le n A)
    referenceWeightedHessianBudget_pos.le)

private theorem contDiffAt_coarsest_energy (n k : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ContDiffAt ℝ 2 (fun B : HistoryTangent n 1 =>
      integerEnergy k T (rootedChart n V (coarsestL n 1 B))) 0 := by
  let L := coarsestL n 1
  let F (B : Tangent n) := integerEnergy k T (rootedChart n V B)
  have hF : ContDiffOn ℝ 2 F (Metric.ball 0 1) :=
    (integerEnergy_smooth n k V T).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hz : L 0 ∈ Metric.ball (0 : Tangent n) 1 := by simp
  exact (hF.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).comp 0 L.contDiff.contDiffAt

private theorem group_cost_hessian_sub (n k : ℕ) (β β' t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : HistoryTangent n 1) :
    fderiv ℝ (fderiv ℝ (sourcedChartCost n k β β' t V T)) 0 A A =
      fderiv ℝ (fderiv ℝ (fixedChartCost n 1 β 4 V)) 0 A A -
        (t * β') * fderiv ℝ (fderiv ℝ (fun B : HistoryTangent n 1 =>
          integerEnergy k T (rootedChart n V (coarsestL n 1 B)))) 0 A A := by
  have hH := ((contDiff_fixedChartCost n 1 β 4 V).of_le
    (by norm_num : (2 : ℕ∞ω) ≤ ω)).contDiffAt (x := 0)
  have hF := contDiffAt_coarsest_energy n k V T
  have h := iteratedFDeriv_sub_apply hH (hF.const_smul (t * β'))
  rw [iteratedFDeriv_const_smul_apply' (a := t * β') hF] at h
  have hh := congrArg (fun L : HistoryTangent n 1 [×2]→L[ℝ] ℝ => L ![A,A]) h
  rw [show sourcedChartCost n k β β' t V T =
      fixedChartCost n 1 β 4 V - fun B =>
        (t * β') * integerEnergy k T (rootedChart n V (coarsestL n 1 B)) by rfl]
  simpa only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hh

private theorem contDiffAt_root_haar (n : ℕ) (i : NoiseIndex n 1) :
    ContDiffAt ℝ 2 (fun B : HistoryTangent n 1 => haarPotential (B i)) 0 := by
  let L : HistoryTangent n 1 →L[ℝ] SU2WilsonCoordinates.Vector := ContinuousLinearMap.proj i
  have h := contDiffAt_haarPotential
    (show ‖L 0‖ < Real.pi by simp [Real.pi_pos])
  exact (h.of_le (by norm_num)).comp 0 L.contDiff.contDiffAt

private theorem haar_hessian_le (n : ℕ) (A : HistoryTangent n 1) :
    fderiv ℝ (fderiv ℝ (fun B : HistoryTangent n 1 =>
      ∑ i : NoiseIndex n 1, haarPotential (B i))) 0 A A ≤ 64 * Real.exp 2 * mass A := by
  have hreg : ‖(0 : SU2WilsonCoordinates.Vector)‖ ≤ (1 : ℝ) := by simp
  have hd := iteratedFDeriv_fun_sum_apply (x := (0 : HistoryTangent n 1))
    (fun i (_ : i ∈ (univ : Finset (NoiseIndex n 1))) => contDiffAt_root_haar n i)
  have he := congrArg (fun L : HistoryTangent n 1 [×2]→L[ℝ] ℝ => L ![A,A]) hd
  simp only [_root_.sum_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at he
  rw [he]
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let L : HistoryTangent n 1 →L[ℝ] SU2WilsonCoordinates.Vector := ContinuousLinearMap.proj i
  have hreg' : L 0 ∈ Metric.ball 0 Real.pi := by simp [Real.pi_pos]
  have hg : ContDiffOn ℝ 2 haarPotential (Metric.ball 0 Real.pi) := by
    intro a ha
    exact ((contDiffAt_haarPotential
      (by simpa only [Metric.mem_ball, dist_zero_right] using ha)).of_le (by norm_num)).contDiffWithinAt
  change fderiv ℝ (fderiv ℝ (fun B => haarPotential (L B))) 0 A A ≤ _
  rw [hessian_comp_linear_apply_on_open _ L Metric.isOpen_ball hg 0 A A hreg', map_zero]
  have h := (iteratedFDeriv ℝ 2 haarPotential (0 : SU2WilsonCoordinates.Vector)).le_of_opNorm_le
    (norm_haarPotential_hessian_le hreg) ![A i,A i]
  exact (le_abs_self _).trans (by
    simpa only [iteratedFDeriv_two_apply, Fin.prod_univ_two, Real.norm_eq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_two, L,
      ContinuousLinearMap.proj_apply] using h)

private theorem sourced_hessian_decomposition (n k : ℕ) (β β' t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : HistoryTangent n 1) :
    fderiv ℝ (fderiv ℝ (sourcedLogHamiltonian n 1 k β β' t V T)) 0 A A =
      fderiv ℝ (fderiv ℝ (sourcedChartCost n k β β' t V T)) 0 A A +
        fderiv ℝ (fderiv ℝ (fun B : HistoryTangent n 1 =>
          ∑ i : NoiseIndex n 1, haarPotential (B i))) 0 A A := by
  let H := sourcedChartCost n k β β' t V T
  let J := fun B : HistoryTangent n 1 => ∑ i : NoiseIndex n 1, haarPotential (B i)
  have h : sourcedLogHamiltonian n 1 k β β' t V T = H + J := by
    funext B
    change (fixedChartCost n 1 β 4 V B + J B) -
        (t * β') * integerEnergy k T (rootedChart n V (coarsestL n 1 B)) =
      (fixedChartCost n 1 β 4 V B -
        (t * β') * integerEnergy k T (rootedChart n V (coarsestL n 1 B))) + J B
    ring
  have hH := ((contDiff_fixedChartCost n 1 β 4 V).of_le
    (by norm_num : (2 : ℕ∞ω) ≤ ω)).contDiffAt (x := (0 : HistoryTangent n 1))
  have hH' : ContDiffAt ℝ 2 H 0 :=
    hH.sub (contDiffAt_const.mul (contDiffAt_coarsest_energy n k V T))
  have hJ : ContDiffAt ℝ 2 J 0 := by
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_root_haar n i
  rw [h]
  have hh := congrArg (fun L : HistoryTangent n 1 [×2]→L[ℝ] ℝ => L ![A,A])
    (iteratedFDeriv_add_apply hH' hJ)
  simpa only [_root_.add_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hh

/-- Transfer a localized Gram comparison to the literal sourced
two-kernel group cost at alignment, retaining a separate full mass
reserve. The Gram comparison itself is the geometric input. -/
theorem sourcedChartCost_hessian_lower_of_gram (n k : ℕ) {β β' t θ : ℝ}
    (hβ : 1 ≤ β) (hβ' : 0 ≤ β') (hscale : β' ≤ β)
    (ht : 0 ≤ t) (ht' : t ≤ sourceRate)
    (hthermal : 4 * (4194304 + 64 * Real.exp 2) / curvedHessianRate 4 1 ≤ β)
    (hhaar : 16 * (64 * Real.exp 2) ≤ β * curvedHessianRate 4 1)
    (hθ : 0 ≤ θ) (hθsmall : θ ≤ curvedHessianRate 4 1 / 1728)
    (hcontact : 216 * θ ≤ curvedHessianRate 4 1 / 64)
    (V : Field n)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖ ≤ θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : HistoryTangent n 1)
    (hgram : currentRate * mass (coarsestL n 1 A) - (curvedHessianRate 4 1 / 64) * mass A ≤
      gram n 1 4 V A) :
    (β * currentRate / 2) * mass (coarsestL n 1 A) + (β * curvedHessianRate 4 1 / 64) * mass A ≤
      fderiv ℝ (fderiv ℝ (sourcedChartCost n k β β' t V T)) 0 A A := by
  let h := curvedHessianRate 4 1
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hm : 0 ≤ mass A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hg := mul_le_mul_of_nonneg_left hgram hβ0
  have hc := WilsonCurvedHistoryHessian.hessian_lower n 1 hβ0 (by norm_num : (0 : ℝ) ≤ 4)
    hθ V hV A
  have hct : 216 * β * θ * SU2HaarLaplace.coordinateMass (topL n 1 A) ≤ β * (h / 64) * mass A := by
    have hh := mul_le_mul_of_nonneg_right hcontact hm
    have hh' := mul_le_mul_of_nonneg_left (top_mass_le n A) (show 0 ≤ 216 * β * θ by positivity)
    change 216 * β * θ * mass (topL n 1 A) ≤ _
    apply hh'.trans
    have hh'' := mul_le_mul_of_nonneg_left hh hβ0
    linarith only [hh'']
  have he := (abs_le.mp (coarsest_energy_hessian_at_zero n k V T A)).2
  have hs := mul_le_mul_of_nonneg_left he (mul_nonneg ht hβ')
  have hs1 := mul_le_mul_of_nonneg_right hscale
    (show 0 ≤ t * referenceWeightedHessianBudget * mass A by
      positivity [referenceWeightedHessianBudget_pos])
  have hs2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht'
    referenceWeightedHessianBudget_pos.le |>.trans
      WilsonCollarWindingSource.sourceRate_weightedHessian_le_entry)
    (show 0 ≤ β * mass A from mul_nonneg hβ0 hm)
  have hmassShift := sourcedLogHamiltonian_entry_wide_weighted_gap n k hβ hβ' hscale ht ht'
    hthermal V T 0 A (fun _ => by simp [curvedRegularRadius_pos (by norm_num : (0 : ℝ) < 4) 1 |>.le])
    (fun p => (hV p).trans hθsmall) (fun _ => 0) (fun _ _ => by
      simp [mul_nonneg, WilsonGaussianSourceLocality.frozenSpatialRate_pos.le, dist_nonneg])
  have hhaarUpper := haar_hessian_le n A
  have hhaarPay := mul_le_mul_of_nonneg_right hhaar hm
  have hun : scale (fun _ => 1) A = A := funext (fun _ => one_smul ℝ _)
  simp only [Real.exp_zero, one_pow, hun] at hmassShift
  rw [sourced_hessian_decomposition n k β β' t V T A] at hmassShift
  have hbasic :
      (β * h / 8) * mass A ≤ fderiv ℝ (fderiv ℝ (sourcedChartCost n k β β' t V T)) 0 A A := by
    dsimp [h]
    linarith only [hmassShift, hhaarUpper, hhaarPay]
  have hsharp :
      β * currentRate * mass (coarsestL n 1 A) - (3 * β * h / 32) * mass A ≤
        fderiv ℝ (fderiv ℝ (sourcedChartCost n k β β' t V T)) 0 A A := by
    rw [group_cost_hessian_sub]
    dsimp [h] at hct ⊢
    linarith only [hg, hc, hct, hs, hs1, hs2]
  linarith only [hbasic, hsharp]

end Mettapedia.QuantumTheory.YangMills.WilsonCurvedCurrentKinetic
