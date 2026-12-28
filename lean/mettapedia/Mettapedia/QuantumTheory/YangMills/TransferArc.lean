import Mettapedia.QuantumTheory.YangMills.TransferSeam

/-!
# Lengthening a transfer arc with both endpoints fixed

Use geometric means of two columns in the middle section. This estimates
the loss from a change of length in terms of diagonal entries on shorter
arcs, preserving the dependence on both endpoints.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Mettapedia.ProbabilityTheory.HellingerCycle

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem column_swap (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    (f g : C(X, ℝ)) :
    (∫ x, continuousOperator μ K f x * g x ∂μ) =
      ∫ x, f x * continuousOperator μ K g x ∂μ := by
  simp only [continuousOperator_apply,← integral_mul_const,← integral_const_mul]
  have hi : Integrable (fun p : X × X => K (p.1,p.2) * f p.2 * g p.1) (μ.prod μ) :=
    integrable_continuous_fun _ (by fun_prop)
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [hs y x]
  ring

omit [SecondCountableTopology X] in
private theorem affinity_sq (f g : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    (∫ x, Real.sqrt (f x * g x) ∂μ)^2 ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have hh := observe hf hg (integrable_continuous μ f) (integrable_continuous μ g)
  simp_rw [Real.sqrt_mul (hf _)]
  have he := pow_le_pow_left₀ (integral_nonneg (μ := μ) fun x =>
    mul_nonneg (Real.sqrt_nonneg (f x)) (Real.sqrt_nonneg (g x))) hh 2
  rwa [mul_pow,Real.sq_sqrt (integral_nonneg hf),Real.sq_sqrt (integral_nonneg hg)] at he

omit [SecondCountableTopology X] in
private theorem square_pair (f g : C(X, ℝ)) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have he : (∫ x, f x * g x ∂μ) =
      inner ℝ (ContinuousMap.toLp 2 μ ℝ g) (ContinuousMap.toLp 2 μ ℝ f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with x hx hy
    exact congrArg₂ (· * ·) hx.symm hy.symm
  rw [he,integral_square_toLp,integral_square_toLp,mul_comm,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

omit [SecondCountableTopology X] in
private theorem map_nonneg {A : C(X × X, ℝ)} (ha : ∀ z, 0 ≤ A z)
    {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ continuousOperator μ A f x := by
  rw [continuousOperator_apply]
  exact integral_nonneg fun _ => mul_nonneg (ha _) (hf _)

private theorem middle_bound {A : C(X × X, ℝ)} (hs : ∀ x y, A (x,y) = A (y,x))
    (ha : ∀ z, 0 ≤ A z) (u v : C(X, ℝ)) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    let T := continuousOperator μ A
    (∫ x, T u x * T v x ∂μ)^2 ≤
      (∫ x, T (T u) x * T (T v) x ∂μ) *
        (Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ)) := by
  intro T
  have hf := map_nonneg μ ha hu
  have hg := map_nonneg μ ha hv
  let G : C(X, ℝ) := ⟨fun x => Real.sqrt (T u x * T v x), by fun_prop⟩
  have hG (x) : 0 ≤ G x := Real.sqrt_nonneg _
  have hG2 (x) : G x ^ 2 = T u x * T v x := Real.sq_sqrt (mul_nonneg (hf x) (hg x))
  have h1 := affinity_sq μ (T u * G) (T v * G) (fun x => mul_nonneg (hf x) (hG x))
    (fun x => mul_nonneg (hg x) (hG x))
  have he (x) : Real.sqrt ((T u * G) x * (T v * G) x) = T u x * T v x := by
    rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,
      mul_mul_mul_comm,← sq (G x),hG2,← sq,Real.sqrt_sq (mul_nonneg (hf x) (hg x))]
  simp only [he] at h1
  simp only [ContinuousMap.mul_apply] at h1
  refine h1.trans ?_
  have h2 (x : X) : T G x ^ 2 ≤ T (T u) x * T (T v) x := by
    let row := A.curry x
    have hh := affinity_sq μ (row * T u) (row * T v)
      (fun z => mul_nonneg (ha _) (hf z)) (fun z => mul_nonneg (ha _) (hg z))
    have hr (z) : Real.sqrt ((row * T u) z * (row * T v) z) = A (x,z) * G z := by
      rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,mul_mul_mul_comm,← sq,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (show 0 ≤ row z from ha _)]
      rfl
    simp only [hr] at hh
    unfold T
    rw [continuousOperator_apply μ A G,continuousOperator_apply μ A (continuousOperator μ A u),
      continuousOperator_apply μ A (continuousOperator μ A v)]
    exact hh
  have h3 (w : C(X, ℝ)) :
      (∫ x, T w x * G x ∂μ) ≤ Real.sqrt (∫ x, w x ^ 2 ∂μ) * Real.sqrt (∫ x, T G x ^ 2 ∂μ) := by
    rw [column_swap μ A hs w G]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact square_pair μ w (T G)
  refine (mul_le_mul (h3 u) (h3 v) (integral_nonneg fun x => mul_nonneg (hg x) (hG x))
    (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (integral_mono (integrable_continuous_fun μ ((T G).continuous.pow 2))
      (integrable_continuous_fun μ ((T (T u)).continuous.mul (T (T v)).continuous)) h2) (by positivity)

private theorem advance_column (K : C(X × X, ℝ)) (m n : ℕ) (x : X) :
    continuousOperator μ (kernelPower μ K m) (column (kernelPower μ K n) x) =
      column (kernelPower μ K (m+1+n)) x := by
  ext y
  rw [← convolution_power,continuousOperator_apply]
  rfl

private theorem pair_columns {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (n : ℕ) (x y : X) :
    (∫ z, column (kernelPower μ K n) x z * column (kernelPower μ K n) y z ∂μ) =
      kernelPower μ K (n+1+n) (x,y) := by
  rw [← convolution_power]
  change _ = ∫ z, kernelPower μ K n (x,z) * kernelPower μ K n (z,y) ∂μ
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg (· * kernelPower μ K n (z,y)) (kernelPower_symmetric μ K hs n z x)

/-- A positive change of length at fixed endpoints. The three lengths
are s, s+d and s-d with both half differences integral and positive. -/
theorem arc_midpoint {K : C(X × X, ℝ)} (hs : ∀ x y, K (x,y) = K (y,x))
    (hp : ∀ z, 0 ≤ K z) {s d : ℕ} (he : Even s) (hd : Even d) (hdp : 0 < d)
    (hlt : d < s) (x y : X) :
    kernelPower μ K (s-1) (x,y) ^ 2 ≤ kernelPower μ K (s+d-1) (x,y) *
      (Real.sqrt (kernelPower μ K (s-d-1) (x,x)) *
        Real.sqrt (kernelPower μ K (s-d-1) (y,y))) := by
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := hd
  let m := j - 1
  let n := i - j - 1
  have hh := middle_bound μ (kernelPower_symmetric μ K hs m) (kernelPower_nonneg μ hp m)
    (column (kernelPower μ K n) x) (column (kernelPower μ K n) y)
    (fun z => kernelPower_nonneg μ hp _ (z,x)) (fun z => kernelPower_nonneg μ hp _ (z,y))
  simp only [advance_column, sq, pair_columns μ hs] at hh
  rw [sq,show s-1 = (m+1+n)+1+(m+1+n) by unfold m n; omega,
    show s+d-1 = (m+1+(m+1+n))+1+(m+1+(m+1+n)) by unfold m n; omega,
    show s-d-1 = n+1+n by unfold n; omega]
  exact hh

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
