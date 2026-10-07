import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Independence.Basic

/-!
# Fourth moments and covariances of Gaussian squares

The centered real fourth moment is derived from the Gaussian moment-generating
function. Polarization gives the mixed fourth moment of two continuous linear
tests. For independent copies, only equal-coordinate covariance terms remain.
No independence is assumed between the two tests of a single copy, and
zero-variance Gaussian laws are included.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProbabilityTheory.GaussianMoments

/-- The fourth moment, including the degenerate centered Gaussian. -/
theorem integral_fourth_gaussianReal (v : ℝ≥0) :
    (∫ x : ℝ, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  let M (k : ℕ) (t : ℝ) := ∫ x : ℝ, x^k * Real.exp (t*x) ∂gaussianReal 0 v
  have hm (k : ℕ) (t : ℝ) : HasDerivAt (M k) (M (k+1) t) t :=
    hasDerivAt_integral_pow_mul_exp_real (X := id) (μ := gaussianReal 0 v) (by simp) k
  have h0 : M 0 = fun t : ℝ => Real.exp ((v:ℝ)*t^2/2) := by
    funext t
    simpa only [M, pow_zero, one_mul, zero_mul, zero_add, mgf, id_eq] using
      congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
  have he (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp ((v:ℝ)*s^2/2))
      ((v:ℝ)*t*Real.exp ((v:ℝ)*t^2/2)) t := by
    convert ((((hasDerivAt_id t).pow 2).const_mul (v:ℝ)).div_const 2).exp using 1
    · rfl
    · simp only [id_eq, Pi.pow_apply]
      ring
  have h1 : M 1 = fun t : ℝ => (v:ℝ)*t*Real.exp ((v:ℝ)*t^2/2) := by
    funext t
    have h := hm 0 t
    rw [h0] at h
    exact h.unique (he t)
  have h2 : M 2 = fun t : ℝ => ((v:ℝ)+(v:ℝ)^2*t^2)*Real.exp ((v:ℝ)*t^2/2) := by
    funext t
    have h := hm 1 t
    rw [h1] at h
    have hd := ((hasDerivAt_id t).const_mul (v:ℝ)).mul (he t)
    have hh := h.unique hd
    convert hh using 1
    simp only [id_eq]
    ring
  have h3 : M 3 = fun t : ℝ => (3*(v:ℝ)^2*t+(v:ℝ)^3*t^3)*Real.exp ((v:ℝ)*t^2/2) := by
    funext t
    have h := hm 2 t
    rw [h2] at h
    have hd := ((hasDerivAt_const t (v:ℝ)).add
      (((hasDerivAt_id t).pow 2).const_mul ((v:ℝ)^2))).mul (he t)
    have hh := h.unique hd
    convert hh using 1
    simp only [id_eq, Pi.pow_apply, Pi.add_apply]
    ring
  have h := hm 3 0
  rw [h3] at h
  have hd := (((hasDerivAt_id (0:ℝ)).const_mul (3*(v:ℝ)^2)).add
    (((hasDerivAt_id (0:ℝ)).pow 3).const_mul ((v:ℝ)^3))).mul (he 0)
  have hh := h.unique hd
  simpa [M] using hh


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

theorem memLp_sq_dual (L : E →L[ℝ] ℝ) : MemLp (fun x => (L x)^2) 2 μ := by
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    change ((4:ℝ≥0):ℝ≥0∞)⁻¹ + ((4:ℝ≥0):ℝ≥0∞)⁻¹ = ((2:ℝ≥0):ℝ≥0∞)⁻¹
    norm_cast
    norm_num⟩
  have h := IsGaussian.memLp_dual μ L 4 (by norm_num)
  simpa only [pow_two] using (show MemLp (fun x => L x * L x) 2 μ from h.mul h)

theorem integrable_fourth_dual (L : E →L[ℝ] ℝ) : Integrable (fun x => (L x)^4) μ := by
  have h := (memLp_sq_dual (μ := μ) L).integrable_mul (memLp_sq_dual (μ := μ) L)
  convert h using 1
  funext x
  change (L x)^4 = (L x)^2*(L x)^2
  ring

theorem integral_sq_dual (L : E →L[ℝ] ℝ) (hL : ∫ x, L x ∂μ = 0) :
    (∫ x, (L x)^2 ∂μ) = variance L μ := by
  rw [variance_eq_sub (IsGaussian.memLp_dual μ L 2 (by norm_num)), hL]
  simp

theorem integral_fourth_dual (L : E →L[ℝ] ℝ) (hL : ∫ x, L x ∂μ = 0) :
    (∫ x, (L x)^4 ∂μ) = 3 * (variance L μ)^2 := by
  calc
    _ = ∫ y : ℝ, y^4 ∂μ.map L := (integral_map (by fun_prop) (by fun_prop)).symm
    _ = 3 * (variance L μ)^2 := by
      rw [IsGaussian.map_eq_gaussianReal L, hL, integral_fourth_gaussianReal,
        Real.toNNReal_of_nonneg (variance_nonneg _ _)]
      rfl

/-- The fourth-moment pairing identity for two jointly centered Gaussian tests. -/
theorem integral_sq_mul_sq_dual (L M : E →L[ℝ] ℝ)
    (hL : ∫ x, L x ∂μ = 0) (hM : ∫ x, M x ∂μ = 0) :
    (∫ x, (L x)^2*(M x)^2 ∂μ) = variance L μ * variance M μ + 2*(covariance L M μ)^2 := by
  have iL := IsGaussian.integrable_dual μ L
  have iM := IsGaussian.integrable_dual μ M
  have hplus : ∫ x, (L+M) x ∂μ = 0 := by
    simp only [add_apply, integral_add iL iM, hL, hM, add_zero]
  have hminus : ∫ x, (L-M) x ∂μ = 0 := by
    simp only [sub_apply, integral_sub iL iM, hL, hM, sub_self]
  have iLL := integrable_fourth_dual (μ := μ) L
  have iMM := integrable_fourth_dual (μ := μ) M
  have iPlus := integrable_fourth_dual (μ := μ) (L+M)
  have iMinus := integrable_fourth_dual (μ := μ) (L-M)
  have iLM : Integrable (fun x => (L x)^2*(M x)^2) μ :=
    (memLp_sq_dual (μ := μ) L).integrable_mul (memLp_sq_dual (μ := μ) M)
  have hp := integral_fourth_dual (μ := μ) (L+M) hplus
  have hm := integral_fourth_dual (μ := μ) (L-M) hminus
  have hvp : variance (L+M) μ = variance L μ + 2*covariance L M μ + variance M μ :=
    variance_fun_add (IsGaussian.memLp_dual μ L 2 (by norm_num))
      (IsGaussian.memLp_dual μ M 2 (by norm_num))
  have hvm : variance (L-M) μ = variance L μ - 2*covariance L M μ + variance M μ :=
    variance_fun_sub (IsGaussian.memLp_dual μ L 2 (by norm_num))
      (IsGaussian.memLp_dual μ M 2 (by norm_num))
  have hpoly : (∫ x, ((L+M) x)^4 ∂μ) + (∫ x, ((L-M) x)^4 ∂μ) =
      2*(∫ x, (L x)^4 ∂μ) + 2*(∫ x, (M x)^4 ∂μ) + 12*(∫ x, (L x)^2*(M x)^2 ∂μ) := by
    rw [← integral_add iPlus iMinus]
    calc
      _ = ∫ x, (2*(L x)^4 + 2*(M x)^4) + 12*((L x)^2*(M x)^2) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [add_apply, sub_apply]
        ring
      _ = _ := by
        rw [integral_add (f := fun x => 2*(L x)^4+2*(M x)^4)
            (g := fun x => 12*((L x)^2*(M x)^2))
            ((iLL.const_mul 2).add (iMM.const_mul 2)) (iLM.const_mul 12),
          integral_add (f := fun x => 2*(L x)^4) (g := fun x => 2*(M x)^4)
            (iLL.const_mul 2) (iMM.const_mul 2), integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hp, hm, integral_fourth_dual L hL, integral_fourth_dual M hM, hvp, hvm] at hpoly
  nlinarith [hpoly]

/-- Covariance of Gaussian squares, with no independence assumed between the tests. -/
theorem covariance_sq_dual (L M : E →L[ℝ] ℝ)
    (hL : ∫ x, L x ∂μ = 0) (hM : ∫ x, M x ∂μ = 0) :
    covariance (fun x => (L x)^2) (fun x => (M x)^2) μ = 2*(covariance L M μ)^2 := by
  rw [covariance_eq_sub (memLp_sq_dual L) (memLp_sq_dual M)]
  change (∫ x, (L x)^2*(M x)^2 ∂μ) - (∫ x, (L x)^2 ∂μ)*(∫ x, (M x)^2 ∂μ) = _
  rw [integral_sq_mul_sq_dual L M hL hM, integral_sq_dual L hL, integral_sq_dual M hM]
  ring


/-- Independent copies contribute only the diagonal color pairings. -/
theorem covariance_sum_sq_pi {ι : Type*} [Fintype ι] (L M : E →L[ℝ] ℝ)
    (hL : ∫ x, L x ∂μ = 0) (hM : ∫ x, M x ∂μ = 0) :
    covariance (fun x : ι → E => ∑ i, (L (x i))^2)
      (fun x : ι → E => ∑ i, (M (x i))^2) (Measure.pi fun _ : ι => μ) =
      2 * (Fintype.card ι : ℝ) * (covariance L M μ)^2 := by
  classical
  have hmem (T : E →L[ℝ] ℝ) (i : ι) :
      MemLp (fun x : ι → E => (T (x i))^2) 2 (Measure.pi fun _ : ι => μ) :=
    (memLp_sq_dual T).comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) i)
  rw [covariance_fun_sum_fun_sum (hmem L) (hmem M)]
  have hcov (i j : ι) : covariance (fun x : ι → E => (L (x i))^2)
      (fun x : ι → E => (M (x j))^2) (Measure.pi fun _ : ι => μ) =
      if i=j then 2*(covariance L M μ)^2 else 0 := by
    by_cases hij : i=j
    · subst j
      simp only [ite_true]
      rw [← covariance_map_fun (μ := Measure.pi fun _ : ι => μ) (Z := fun x : ι → E => x i)
        (X := fun y => (L y)^2) (Y := fun y => (M y)^2) (by fun_prop) (by fun_prop)
          (measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : ι => μ) i).map_eq, covariance_sq_dual L M hL hM]
    · rw [ite_eq_right (by exact hij)]
      have hi := iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ : ι => id)
        (fun _ => measurable_id.aemeasurable)
      exact ((hi.indepFun hij).comp (show Measurable (fun y => (L y)^2) by fun_prop)
        (show Measurable (fun y => (M y)^2) by fun_prop)).covariance_eq_zero (hmem L i) (hmem M j)
  simp_rw [hcov]
  simp
  ring

end ProbabilityTheory.GaussianMoments
