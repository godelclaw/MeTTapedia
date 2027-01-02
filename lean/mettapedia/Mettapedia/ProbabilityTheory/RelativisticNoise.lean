import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp

/-!
# An inverse Gaussian clock and normal variance mixtures

A common positive coordinate and independent standard Gaussians realize the
isotropic normal inverse Gaussian law in any finite dimension. The construction
includes elapsed time zero and the closed ball of finite exponential moments.
-/

open MeasureTheory ProbabilityTheory Set Real

noncomputable section

namespace Mettapedia.ProbabilityTheory.RelativisticNoise

private def bell (u x : ℝ) : ℝ := exp (-(1/2) * (x - u / x) ^ 2)

private theorem squeeze (u : ℝ) (hu : 0 < u) :
    (fun x ↦ x - u / x) '' Ioi (0 : ℝ) = univ := by
  apply eq_univ_of_forall
  intro y
  let z := Real.sqrt (y^2 + 4*u)
  have hz : z^2 = y^2 + 4*u := sq_sqrt (by positivity)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hx : 0 < (y + z) / 2 := by nlinarith
  refine ⟨(y + z) / 2, hx, ?_⟩
  dsimp only
  have : 0 < y + z := by linarith
  field_simp
  nlinarith

private theorem inv_swap (u : ℝ) (hu : 0 < u) :
    (∫ x in Ioi (0 : ℝ), bell u x) =
    ∫ x in Ioi (0 : ℝ), u / x^2 * bell u x := by
  have inv : ∀ x ∈ Ioi (0 : ℝ), u / (u/x) = x := by
    intro x hx
    have := mem_Ioi.mp hx
    field_simp
  have h : (fun x ↦ u/x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    refine Subset.antisymm (image_subset_iff.mpr fun x hx ↦ div_pos hu hx) ?_
    exact fun x hx ↦ ⟨u / x, div_pos hu hx, inv x hx⟩
  have inj : InjOn (fun x ↦ u/x) (Ioi (0 : ℝ)) := by
    intro x hx y hy he
    simpa only [inv x hx, inv y hy] using congrArg (fun z ↦ u/z) he
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun z ↦ u/z)
      (-(u / x^2)) (Ioi 0) x := by
    intro x hx
    simpa [neg_div] using! ((hasDerivAt_const x u).div (hasDerivAt_id' x)
      (mem_Ioi.mp hx).ne').hasDerivWithinAt
  have eq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd inj (bell u)
  rw [h] at eq
  refine eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro x hx
  have hq : 0 < u/x^2 := div_pos hu (pow_pos hx _)
  dsimp only
  rw [abs_neg, abs_of_pos hq, smul_eq_mul, bell, inv x hx, bell, sub_sq_comm]

private theorem bell_integral {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in Ioi (0 : ℝ), bell u x) = √(π / (1 / 2)) / 2 := by
  rcases hu.eq_or_lt with he | hp
  · subst u
    simpa [bell] using integral_gaussian_Ioi (1/2)
  have hi : StrictMonoOn (fun x ↦ x - u/x) (Ioi (0 : ℝ)) := by
    intro x hx y _ hxy
    have : u/y ≤ u/x := div_le_div_of_nonneg_left hu hx hxy.le
    dsimp only
    linarith
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun z ↦ z - u/z)
      (1 + u / x^2) (Ioi 0) x := by
    intro x hx
    simpa [neg_div] using! ((hasDerivAt_id' x).sub
      ((hasDerivAt_const x u).div (hasDerivAt_id' x) (mem_Ioi.mp hx).ne')).hasDerivWithinAt
  have eq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi.injOn
    (fun z ↦ exp (-(1/2) * z^2))
  rw [squeeze _ hp, setIntegral_univ, integral_gaussian] at eq
  have e : √(π / (1 / 2)) =
      ∫ x in Ioi (0 : ℝ), bell u x + u/x^2 * bell u x := by
    refine eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_)
    intro x _
    dsimp only [bell]
    rw [abs_of_pos (by positivity), smul_eq_mul, add_mul, one_mul]
  have hi' : IntegrableOn (fun x ↦ bell u x + u/x^2 * bell u x) (Ioi (0 : ℝ)) := by
    by_contra hn
    rw [integral_undef hn] at e
    exact (ne_of_gt (by positivity)) e
  have j : IntegrableOn (bell u) (Ioi (0 : ℝ)) := by
    refine hi'.mono' (by unfold bell; fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [bell]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_add_of_nonneg_right (by positivity)
  have k : IntegrableOn (fun x ↦ u/x^2 * bell u x) (Ioi (0 : ℝ)) := by
    simpa [Pi.sub_def] using hi'.sub j
  rw [integral_add j k, ← inv_swap u hp] at e
  linarith

/-- Coordinate law. Its pushforward under the clock is inverse Gaussian.
We use absolute time so the law is normalized for every real parameter. -/
def coordinate (u : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun x ↦ ENNReal.ofReal ((√(π / (1 / 2)) / 2)⁻¹ * bell |u| x))

private theorem integral_coordinate (u : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂coordinate u) =
    (√(π / (1 / 2)) / 2)⁻¹ * ∫ x in Ioi (0 : ℝ), bell |u| x * f x := by
  unfold coordinate
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold bell; fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [bell]
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]

instance (u : ℝ) : IsProbabilityMeasure (coordinate u) := by
  have h := integral_coordinate u (fun _ ↦ 1)
  simp only [integral_const, smul_eq_mul, mul_one, bell_integral (abs_nonneg u),
    inv_mul_cancel₀ (show (√(π / (1 / 2)) / 2) ≠ 0 by positivity)] at h
  exact isProbabilityMeasure_iff_real.mpr h

/-- Auxiliary variance at time u. It vanishes identically at time zero. -/
def clock (u x : ℝ) := (u/x)^2

theorem clock_mgf {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 1) :
    (∫ x, exp (clock u x * t / 2) ∂coordinate u) = exp (u * (1 - √(1 - t))) := by
  let v := u * √(1 - t)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv2 : v^2 = u^2 * (1 - t) := by unfold v; rw [mul_pow, sq_sqrt (sub_nonneg.mpr ht)]
  rw [integral_coordinate, abs_of_nonneg hu]
  have e : ∀ x ∈ Ioi (0 : ℝ), bell u x * exp (clock u x * t / 2) =
      bell v x * exp (u * (1 - √(1 - t))) := by
    intro x hx
    have := mem_Ioi.mp hx
    rw [bell, bell, clock, ← exp_add, ← exp_add]
    apply congrArg Real.exp
    field_simp
    unfold v at *
    nlinarith
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_mul_const, bell_integral hv,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

variable {ι : Type*} [Fintype ι]

/-- Joint probability law before rescaling by the common clock. -/
def driver (ι : Type*) [Fintype ι] (u : ℝ) : Measure (ℝ × (ι → ℝ)) :=
  (coordinate u).prod (Measure.pi fun _ ↦ gaussianReal 0 1)

instance (u : ℝ) : IsProbabilityMeasure (driver ι u) := by unfold driver; infer_instance

/-- All components at a given time share a single variance. -/
def noise (g u : ℝ) (p : ℝ × (ι → ℝ)) (i : ι) := g * (u / p.1) * p.2 i

omit [Fintype ι] in
@[simp] theorem noise_zero (g : ℝ) (p : ℝ × (ι → ℝ)) (i : ι) : noise g 0 p i = 0 := by
  simp [noise]

private theorem orthogonal_mgf (g u x : ℝ) (h : ι → ℝ) :
    (∫ y, exp (∑ i, h i * noise g u (x,y) i) ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) =
    exp (clock u x * (g^2 * ∑ i, (h i)^2) / 2) := by
  have e (i : ι) : (∫ y : ℝ, exp (h i * (g * (u/x) * y)) ∂gaussianReal 0 1) =
      exp (clock u x * (g^2 * (h i)^2) / 2) := by
    have q := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (h i * (g * (u/x)))
    simpa [mgf, clock, mul_assoc, mul_pow, mul_comm, mul_left_comm] using q
  simp only [noise, exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (y : ℝ) ↦ exp (h i * (g * (u/x) * y)))]
  simp_rw [e]
  rw [← exp_sum, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem integrable_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra hn
  rw [integral_undef hn] at h
  exact lt_irrefl _ h

/-- The joint Laplace transform, including the boundary of its ball. -/
theorem noise_mgf {u g : ℝ} (h : ι → ℝ) (hu : 0 ≤ u) (hh : g^2 * ∑ i, (h i)^2 ≤ 1) :
    (∫ p, exp (∑ i, h i * noise g u p i) ∂driver ι u) =
    exp (u * (1 - √(1 - g^2 * ∑ i, (h i)^2))) := by
  unfold driver
  rw [integral_prod]
  · simp_rw [orthogonal_mgf]
    exact clock_mgf hu hh
  refine (integrable_prod_iff (by unfold noise; fun_prop)).mpr ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x ↦ integrable_of_pos
      ((orthogonal_mgf g u x h).symm ▸ exp_pos _)
  · simp only [Real.norm_of_nonneg (Real.exp_pos _).le, orthogonal_mgf]
    apply integrable_of_pos
    rw [clock_mgf hu hh]
    exact exp_pos _

private theorem orthogonal_char (g u x : ℝ) (h : ι → ℝ) :
    (∫ y, Complex.exp (↑(∑ i, h i * noise g u (x,y) i) * Complex.I)
      ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) =
    ↑(exp (clock u x * (-(g^2 * ∑ i, (h i)^2)) / 2)) := by
  have e (i : ι) : (∫ y : ℝ, Complex.exp (↑(h i * (g * (u/x) * y)) * Complex.I)
      ∂gaussianReal 0 1) = ↑(exp (clock u x * (-(g^2 * (h i)^2)) / 2)) := by
    have q := charFun_gaussianReal (μ := 0) (v := 1) (h i * (g * (u/x)))
    rw [charFun_apply_real] at q
    simpa [clock, Complex.ofReal_exp, neg_div, mul_assoc, mul_pow, mul_comm, mul_left_comm] using q
  simp only [noise, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (fun i (y : ℝ) ↦ Complex.exp (↑(h i * (g * (u/x) * y)) * Complex.I))]
  simp_rw [e]
  rw [← Complex.ofReal_prod, ← exp_sum, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- At imaginary sources the same mixture gives decay at every frequency. -/
theorem noise_char {u : ℝ} (g : ℝ) (h : ι → ℝ) (hu : 0 ≤ u) :
    (∫ p, Complex.exp (↑(∑ i, h i * noise g u p i) * Complex.I) ∂driver ι u) =
    ↑(exp (u * (1 - √(1 + g^2 * ∑ i, (h i)^2)))) := by
  unfold driver
  rw [integral_prod]
  · simp_rw [orthogonal_char]
    rw [integral_complex_ofReal, clock_mgf hu (by
      have hh : 0 ≤ g^2 * ∑ i, (h i)^2 := by positivity
      linarith), sub_neg_eq_add]
  refine (integrable_const (1 : ℝ)).mono' (by unfold noise; fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)

end Mettapedia.ProbabilityTheory.RelativisticNoise
