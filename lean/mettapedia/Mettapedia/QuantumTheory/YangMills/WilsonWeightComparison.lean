import Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination

/-!
# Comparison of normalized positive weights

Two positive continuous weights on a compact probability space determine an
exact normalized density ratio. Bounds in both directions compare expectations
and centered variances without replacing a variance by an uncentered moment.
The squared change of a mean is bounded by the original variance times the
squared oscillation bound for the normalized ratio.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory
open scoped Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonWeightComparison

open WilsonBlockElimination
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- Exact density ratio of the two normalized laws. -/
def ratio (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) : C(X, ℝ) :=
  ⟨fun x => (V x/W x)*((∫ y, W y ∂μ)/(∫ y, V y ∂μ)),
    (V.continuous.div W.continuous (fun x => (hW x).ne')).mul_const _⟩

lemma ratio_pos (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x) (x : X) :
    0<ratio μ W V hW x :=
  mul_pos (div_pos (hV x) (hW x)) (div_pos (partition_pos μ W hW) (partition_pos μ V hV))

lemma ratio_reverse (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x) (x : X) :
    ratio μ W V hW x * ratio μ V W hV x = 1 := by
  dsimp [ratio]
  field_simp [(hW x).ne', (hV x).ne', (partition_pos μ W hW).ne', (partition_pos μ V hV).ne']

lemma expectation_ratio (W V F : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x) :
    expectation μ W (ratio μ W V hW*F) = expectation μ V F := by
  unfold expectation
  have he (x : X) : W x*((ratio μ W V hW*F) x) =
      ((∫ y, W y ∂μ)/(∫ y, V y ∂μ))*(V x*F x) := by
    simp only [ContinuousMap.mul_apply, ratio, ContinuousMap.coe_mk]
    field_simp [(hW x).ne']
  simp_rw [he]
  rw [integral_const_mul]
  field_simp [(partition_pos μ W hW).ne', (partition_pos μ V hV).ne']

lemma ratio_le_of_weights (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {a : ℝ} (ha : 0 ≤ a) (hVW : ∀ x, V x ≤ a*W x) (hWV : ∀ x, W x ≤ a*V x) (x : X) :
    ratio μ W V hW x ≤ a^2 := by
  have hz : (∫ y, W y ∂μ) ≤ a*(∫ y, V y ∂μ) := by
    rw [←integral_const_mul]
    exact integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ W.continuous)
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)) hWV
  exact (mul_le_mul ((div_le_iff₀ (hW x)).mpr (hVW x))
    ((div_le_iff₀ (partition_pos μ V hV)).mpr hz)
    (div_nonneg (partition_pos μ W hW).le (partition_pos μ V hV).le) ha).trans_eq (by ring)

lemma expectation_le_of_ratio (W V F : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {C : ℝ} (hR : ∀ x, ratio μ W V hW x ≤ C) (hF : ∀ x, 0 ≤ F x) :
    expectation μ V F ≤ C*expectation μ W F := by
  rw [←expectation_ratio μ W V F hW hV, ←expectation_const_mul]
  exact expectation_mono μ W _ _ hW (fun x => mul_le_mul_of_nonneg_right (hR x) (hF x))

lemma abs_ratio_sub_one (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {C : ℝ} (hC : 1 ≤ C) (hR : ∀ x, ratio μ W V hW x ≤ C)
    (hS : ∀ x, ratio μ V W hV x ≤ C) (x : X) :
    |ratio μ W V hW x-1| ≤ C-1 := by
  have hp:0<ratio μ W V hW x:=ratio_pos μ W V hW hV x
  have he:=ratio_reverse μ W V hW hV x
  have hh:=mul_le_mul_of_nonneg_left (hS x) hp.le
  rw [he] at hh
  apply abs_le.mpr
  constructor
  · by_cases h:ratio μ W V hW x ≤ 1
    · have hc:=mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hC)
      nlinarith only [hh, hc]
    · linarith only [hC, le_of_not_ge h]
  · linarith only [hR x]

lemma abs_expectation_sub (W V F : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {C : ℝ} (hC : 1 ≤ C) (hR : ∀ x, ratio μ W V hW x ≤ C)
    (hS : ∀ x, ratio μ V W hV x ≤ C) :
    |expectation μ V F-expectation μ W F| ≤
      (C-1)*expectation μ W ⟨fun x => |F x|, F.continuous.abs⟩ := by
  rw [←expectation_ratio μ W V F hW hV, ←expectation_sub]
  have h:=abs_expectation_le_of_pointwise μ W (ratio μ W V hW*F-F)
    ((C-1) • ⟨fun x => |F x|, F.continuous.abs⟩) hW (fun x => by
      change |ratio μ W V hW x*F x-F x| ≤ (C-1)*|F x|
      rw [show ratio μ W V hW x*F x-F x = (ratio μ W V hW x-1)*F x by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_ratio_sub_one μ W V hW hV hC hR hS x) (abs_nonneg _))
  exact h.trans_eq (map_smul (expectationLinear μ W) (C-1) _)

lemma shifted_square (W F : C(X, ℝ)) (hW : ∀ x, 0<W x) (m : ℝ) :
    expectation μ W ((F-m • 1)^2) = covariance μ W F F+(expectation μ W F-m)^2 := by
  change (expectationLinear μ W) ((F-m • 1)^2) = _
  have he : (F-m • (1:C(X, ℝ)))^2 = F*F-(2*m) • F+(m^2) • 1 := by
    ext x;simp only [ContinuousMap.pow_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, ContinuousMap.add_apply]
    ring
  rw [he, map_add, map_sub, map_smul, map_smul]
  change expectation μ W (F*F)-(2*m)*expectation μ W F+m^2*expectation μ W 1 = _
  rw [expectation_one μ W hW]
  unfold covariance
  ring
/-- Variance is minimized at its own mean; no zero-mean hypothesis is needed. -/
lemma variance_le_of_ratio (W V F : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {C : ℝ} (hR : ∀ x, ratio μ W V hW x ≤ C) :
    covariance μ V F F ≤ C*covariance μ W F F := by
  have h:=expectation_le_of_ratio μ W V ((F-(expectation μ W F) • 1)^2) hW hV hR (fun x => sq_nonneg _)
  rw [shifted_square μ V F hV, shifted_square μ W F hW, sub_self, zero_pow (by decide), add_zero] at h
  linarith only [h, sq_nonneg (expectation μ V F-expectation μ W F)]

lemma abs_variance_sub (W V F : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {C : ℝ} (hC : 1 ≤ C) (hR : ∀ x, ratio μ W V hW x ≤ C)
    (hS : ∀ x, ratio μ V W hV x ≤ C) :
    |covariance μ V F F-covariance μ W F F| ≤ (C-1)*covariance μ W F F := by
  have hv:=covariance_self_nonneg μ W F hW
  have hu:=variance_le_of_ratio μ W V F hW hV hR
  have hl:=variance_le_of_ratio μ V W F hV hW hS
  apply abs_le.mpr
  constructor
  · by_cases h:covariance μ V F F ≤ covariance μ W F F
    · have hh:=mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hC)
      nlinarith only [hl, hh]
    · have hh:=mul_nonneg (sub_nonneg.mpr hC) hv
      linarith only [h, hh]
  · nlinarith only [hu]
/-- A bounded normalized ratio controls mean displacement by the original variance. -/
lemma expectation_difference_sq (W V F : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {C : ℝ} (hC : 1 ≤ C) (hR : ∀ x, ratio μ W V hW x ≤ C)
    (hS : ∀ x, ratio μ V W hV x ≤ C) :
    (expectation μ V F-expectation μ W F)^2 ≤ (C-1)^2*covariance μ W F F := by
  let r:=ratio μ W V hW
  have hm : expectation μ W r = 1 := by
    have h:=expectation_ratio μ W V 1 hW hV
    simpa only [mul_one, expectation_one μ V hV] using h
  have hc : covariance μ W r r ≤ (C-1)^2 := by
    rw [←covariance_centered μ W r r hW]
    apply covariance_self_le_sq μ W _ hW (sub_nonneg.mpr hC)
    intro x
    change |r x-expectation μ W r*1| ≤ C-1
    rw [hm, mul_one]
    exact abs_ratio_sub_one μ W V hW hV hC hR hS x
  have he : covariance μ W r F = expectation μ V F-expectation μ W F := by
    rw [covariance, hm, one_mul, expectation_ratio μ W V F hW hV]
  rw [←he]
  exact (covariance_sq_le μ W r F hW).trans
    (mul_le_mul_of_nonneg_right hc (covariance_self_nonneg μ W F hW))

end Mettapedia.QuantumTheory.YangMills.WilsonWeightComparison
