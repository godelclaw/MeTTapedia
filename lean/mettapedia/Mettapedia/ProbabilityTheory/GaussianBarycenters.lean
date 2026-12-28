import Mettapedia.ProbabilityTheory.GaussianSections

/-!
# Barycentric differences of translated Gaussian integrals

For centered displacements of the mean, the error on a bounded test is
quadratic in the displacements in the precision metric. The estimate
includes indicators. It follows by keeping a common part of the shifted
densities before applying the test.
-/

open Matrix MeasureTheory
open scoped ENNReal
noncomputable section

namespace Mettapedia.ProbabilityTheory.GaussianSections

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
  {H : Matrix ι ι ℝ} (μ : Measure ℝ) [μ.IsAddHaarMeasure]

/-- Probability density for a mean and a positive definite precision. -/
def density (H : Matrix ι ι ℝ) (v x : ι → ℝ) : ℝ :=
  Real.exp (-kinetic H (x - v)) / mass μ H

@[fun_prop] theorem continuous_density (H : Matrix ι ι ℝ) (v : ι → ℝ) :
    Continuous (density μ H v) := by
  unfold density kinetic Matrix.mulVec dotProduct
  fun_prop

theorem density_pos (hH : H.PosDef) (v x : ι → ℝ) : 0 < density μ H v x :=
  div_pos (Real.exp_pos _) (mass_pos μ hH)

local notation "μ₀" => Measure.pi (fun _ : ι => μ)

theorem density_mass (hH : H.PosDef) (v : ι → ℝ) :
    ∫ x, density μ H v x ∂μ₀ = 1 := by
  unfold density
  rw [integral_div, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
    (fun x => (Real.exp_pos _).le)) (by unfold kinetic Matrix.mulVec dotProduct; fun_prop)]
  change (∫⁻ x, weight (kinetic H (x - v)) ∂μ₀).toReal / mass μ H = 1
  rw [lintegral_sub_right_eq_self (fun x => weight (kinetic H x)), centered μ hH,
    ENNReal.toReal_ofReal (mass_pos μ hH).le, div_self (mass_pos μ hH).ne']

theorem density_integrable (hH : H.PosDef) (v : ι → ℝ) : Integrable (density μ H v) μ₀ :=
  .of_integral_ne_zero (by rw [density_mass μ hH]; exact one_ne_zero)

omit [DecidableEq ι] in
theorem mean_energy {w : J → ℝ} (hw : ∑ i, w i = 1)
    {d : J → ι → ℝ} (hd : ∑ i, w i • d i = 0) (H : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, w i * kinetic H (x - d i) =
      kinetic H x + ∑ i, w i * kinetic H (d i) := by
  have hr := congrArg (fun z => x ⬝ᵥ (H *ᵥ z)) hd
  have hl := congrArg (fun z => z ⬝ᵥ (H *ᵥ x)) hd
  simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul,
    sum_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_zero, dotProduct_zero,
    zero_dotProduct] at hr hl
  simp only [kinetic, mulVec_sub, sub_dotProduct, dotProduct_sub, ← mul_div_assoc, mul_sub,
    ← Finset.sum_div, Finset.sum_sub_distrib, hr, hl, ← Finset.sum_mul, hw]
  ring

/-- A common lower bound for the mixture returning to its barycenter. -/
theorem density_barycenter (hH : H.PosDef)
    {w : J → ℝ} (hw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ w i)
    {d : J → ι → ℝ} (hd : ∑ i, w i • d i = 0) (v x : ι → ℝ) :
    (1 - ∑ i, w i * kinetic H (d i)) * density μ H v x ≤
      ∑ i, w i * density μ H (v + d i) x := by
  let a := kinetic H (x - v)
  let b (i : J) := kinetic H (x - v - d i)
  have he (i : J) : (1 + a - b i) * density μ H v x ≤ density μ H (v + d i) x := by
    unfold density
    rw [← mul_div_assoc, ← sub_sub]
    apply div_le_div_of_nonneg_right _ (mass_pos μ hH).le
    change (1 + a - b i) * Real.exp (-a) ≤ Real.exp (-(b i))
    calc
      _ ≤ Real.exp (a - b i) * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a - b i)])
          (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (he i) (hp i)))
  simp only [← mul_assoc, ← Finset.sum_mul]
  have hb : ∑ i, w i * b i = a + ∑ i, w i * kinetic H (d i) :=
    mean_energy hw hd H _
  simp only [mul_sub, Finset.sum_sub_distrib, hb, ← Finset.sum_mul, hw]
  exact le_of_eq (by ring)

/-- Gaussian smoothing of a real test, with translation in the mean. -/
def smooth (H : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) (v : ι → ℝ) :=
  ∫ x, density μ H v x * f x ∂μ₀


private theorem dominated_error {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {p q f : Ω → ℝ} (hi : Integrable p ν) (hj : Integrable q ν)
    (hu : ∫ x, p x ∂ν = 1) (hv : ∫ x, q x ∂ν = 1)
    (hp : ∀ x, 0 ≤ p x) {r : ℝ} (hr : 0 ≤ r) (hq : ∀ x, (1 - r) * p x ≤ q x)
    (hf : Measurable f) {K : ℝ} (hb : ∀ x, |f x| ≤ K) :
    |(∫ x, q x * f x ∂ν) - ∫ x, p x * f x ∂ν| ≤ 2 * r * K := by
  have bi := hi.mul_bdd hf.aestronglyMeasurable (c := K)
    (Filter.Eventually.of_forall (fun x => (Real.norm_eq_abs _).trans_le (hb x)))
  have bj := hj.mul_bdd hf.aestronglyMeasurable (c := K)
    (Filter.Eventually.of_forall (fun x => (Real.norm_eq_abs _).trans_le (hb x)))
  rw [← integral_sub bj bi, ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  have ht := ((hj.sub hi).add (hi.const_mul (2*r))).mul_const K
  refine le_trans (integral_mono (bj.sub bi).norm ht ?_) ?_
  · intro x
    change ‖q x * f x - p x * f x‖ ≤ (q x - p x + (2*r) * p x) * K
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hb x) (abs_nonneg _) ?_
    · exact abs_le.mpr ⟨by linarith [hq x], by linarith [mul_nonneg hr (hp x)]⟩
    · linarith [hq x, mul_nonneg hr (hp x)]
  · rw [integral_mul_const, integral_add' (hj.sub hi)
      (hi.const_mul (2*r)), integral_sub' hj hi, integral_const_mul, hu, hv]
    exact le_of_eq (by ring)

/-- Any finite centered mixture of shifts changes a test bounded by K
by at most K times the mean squared precision norm of the shifts. -/
theorem smooth_barycenter (hH : H.PosDef)
    {w : J → ℝ} (hw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ w i)
    {d : J → ι → ℝ} (hd : ∑ i, w i • d i = 0)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) {K : ℝ} (hb : ∀ x, |f x| ≤ K)
    (v : ι → ℝ) :
    |(∑ i, w i * smooth μ H f (v + d i)) - smooth μ H f v| ≤
      2 * (∑ i, w i * kinetic H (d i)) * K := by
  let q (x : ι → ℝ) := ∑ i, w i * density μ H (v + d i) x
  have hi (i : J) := density_integrable μ hH (v + d i)
  have hj : Integrable q μ₀ :=
    integrable_finsetSum _ (fun i _ => (hi i).const_mul (w i))
  have hv : ∫ x, q x ∂μ₀ = 1 := by
    unfold q
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
    simpa only [integral_const_mul, density_mass μ hH, mul_one] using hw
  have hr : 0 ≤ ∑ i, w i * kinetic H (d i) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hp i) ?_
    apply div_nonneg _ (by norm_num)
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg (d i)
  have eq : ∫ x, q x * f x ∂μ₀ = ∑ i, w i * smooth μ H f (v + d i) := by
    simp only [q, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [smooth, integral_const_mul]
    · exact fun i _ => ((hi i).mul_bdd hf.aestronglyMeasurable (c := K)
        (Filter.Eventually.of_forall (fun x => (Real.norm_eq_abs _).trans_le (hb x)))).const_mul _
  rw [← eq]
  exact dominated_error (density_integrable μ hH v) hj (density_mass μ hH v) hv
    (fun x => (density_pos μ hH v x).le) hr (density_barycenter μ hH hw hp hd v)
    hf hb


end Mettapedia.ProbabilityTheory.GaussianSections

namespace Mettapedia.ProbabilityTheory

open GaussianSections

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A second difference bound stated for arbitrary finite barycenters.
The size may for example be a weighted supremum of local norms. -/
def QuadraticDefect (p : E → ℝ) (C : ℝ) (f : E → ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] {w : J → ℝ}, ∑ i, w i = 1 → (∀ i, 0 ≤ w i) →
    ∀ {d : J → E}, ∑ i, w i • d i = 0 →
    ∀ x : E, |(∑ i, w i * f (x + d i)) - f x| ≤ C * ∑ i, w i * (p (d i)) ^ 2

namespace QuadraticDefect

variable {p : E → ℝ} {C : ℝ} {f : E → ℝ}

theorem sub_const (h : QuadraticDefect p C f) (c : ℝ) :
    QuadraticDefect p C (fun x => f x - c) := by
  intro J _ w hw hp d hd x
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, sub_sub_sub_cancel_right]
  exact h hw hp hd x

/-- An orbit of isometries with zero barycenter removes the linear term. -/
theorem orbit (h : QuadraticDefect p C f) {J : Type} [Fintype J] {w : J → ℝ}
    (hw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ w i)
    {d : J → E} (hd : ∑ i, w i • d i = 0)
    (x : E) (hf : ∀ i, f (d i) = f x) (hi : ∀ i, p (d i) = p x) :
    |f x - f 0| ≤ C * p x ^ 2 := by
  have he := h hw hp hd 0
  simpa only [zero_add, hf, hi, ← Finset.sum_mul, hw, one_mul] using he

/-- Smoothing a bounded test on free coordinates. Only the precision
cost on the image of the translating map is required. -/
theorem gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure ℝ)
    [μ.IsAddHaarMeasure] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (L : E →ₗ[ℝ] (ι → ℝ)) (hL : ∀ x, 2 * kinetic H (L x) ≤ C * (p x)^2)
    {φ : (ι → ℝ) → ℝ} (hm : Measurable φ) {K : ℝ} (hb : ∀ x, |φ x| ≤ K) :
    QuadraticDefect p (K * C) (fun x => smooth μ H φ (L x)) := by
  intro J _ w hw hp d hd x
  have hz : ∑ i, w i • L (d i) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg L hd
  simp only [map_add]
  refine (smooth_barycenter μ hH hw hp (d := fun i => L (d i)) hz hm hb (L x)).trans ?_
  rw [mul_comm _ K, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans (hb 0))
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hL _) (hp i)

/-- The square of the linear bound suffices at every subsequent step.
The additive noise may be singular, with no density or independence
condition on its coordinates. -/
theorem affine (h : QuadraticDefect p C f) (hc : 0 ≤ C)
    {q : F → ℝ} (L : F →ₗ[ℝ] E) {r : ℝ} (hl : ∀ z, p (L z)^2 ≤ r^2 * q z^2)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Y : Ω → E) (hi : ∀ x, Integrable (fun ω => f (L x + Y ω)) ν) :
    QuadraticDefect q (C * r^2) (fun x => ∫ ω, f (L x + Y ω) ∂ν) := by
  intro J _ w hw hp d hd x
  have hz : ∑ i, w i • L (d i) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg L hd
  have hs (i : J) (_ : i ∈ Finset.univ) := (hi (x + d i)).const_mul (w i)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hs, ← integral_sub (integrable_finsetSum _ hs) (hi x),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hh := ((integrable_finsetSum _ hs).sub (hi x)).norm
  refine (integral_mono hh (integrable_const
    (C * r ^ 2 * ∑ i, w i * q (d i) ^ 2)) ?_).trans (by simp)
  intro ω
  simp only [Pi.sub_apply]
  rw [Real.norm_eq_abs]
  simp only [map_add, add_right_comm (L x) _ (Y ω)]
  refine (h hw hp (d := fun i => L (d i)) hz (L x + Y ω)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl _) (hp i)

end QuadraticDefect
end Mettapedia.ProbabilityTheory
