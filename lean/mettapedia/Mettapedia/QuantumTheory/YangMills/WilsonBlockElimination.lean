import Mathlib.MeasureTheory.Measure.OpenPos
import Mettapedia.QuantumTheory.YangMills.CompactTransferGap
import Mettapedia.ProbabilityTheory.ConditionalMoments
import Mettapedia.GSLT.Core.Ultrainfinite
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Exact weighted block elimination

Integrating the interior of a block preserves its boundary expectations. For
two observables the exact transport law contains the averaged conditional
covariance. All weights and observables here are continuous on compact spaces;
the weight is strictly positive. In particular all displayed integrals are
integrable and every normalization denominator is positive.

The conditional covariance is kept as a continuous boundary observable, so its
contribution can be transported through further eliminations. Third and fourth
cumulants use common moment polynomials, retaining all five and fifteen terms
of their respective conditioning laws. Weighted expectation and interior
projection are linear maps on marks.

`KernelRoute.action` gives continuous-kernel integral semantics to the existing
GSLT route type. Concatenation composes the weighted operators. The concrete
Wilson consumer is a rectangle of two plaquettes sharing a seam link.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination

open CompactTransferGap

section LaplaceBound
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]

/-- A pointwise action witness yields an eventual upper bound for the exact
free energy. The threshold retains the measure of its open sublevel set. -/
theorem exists_threshold_neg_log_integral_exp_le (S : C(X,ℝ)) (x : X) {ε : ℝ} (hε : 0<ε) :
    ∃ B : ℝ, ∀ β : ℝ, B≤β → 0<β ∧
      -(Real.log (∫ y,Real.exp (-β*S y) ∂μ))/β ≤ S x+ε := by
  let δ := ε/2
  have hδ : 0<δ := half_pos hε
  let O := {y : X | S y<S x+δ}
  have hO : IsOpen O := isOpen_lt S.continuous continuous_const
  have hOx : x∈O := by change S x<S x+δ; linarith
  let c := μ.real O
  have hc : 0<c := ENNReal.toReal_pos (hO.measure_pos μ ⟨x,hOx⟩).ne' (measure_ne_top μ O)
  refine ⟨max 1 (|Real.log c|/δ),?_⟩
  intro β hβ
  have hb : 0<β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ((le_max_left _ _).trans hβ)
  have hcost : |Real.log c|≤β*δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hβ)
  have hi : Integrable (fun y => Real.exp (-β*S y)) μ :=
    IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have hlower : c*Real.exp (-β*(S x+δ)) ≤ ∫ y,Real.exp (-β*S y) ∂μ := by
    have h := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hO.measurableSet
      (fun y hy => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (show S y≤S x+δ from le_of_lt hy) (by linarith : -β≤0)))
    rw [setIntegral_const, smul_eq_mul] at h
    exact h.trans (setIntegral_le_integral hi (ae_of_all _ (fun y => (Real.exp_pos _).le)))
  have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hlower
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  refine ⟨hb,(div_le_iff₀ hb).mpr ?_⟩
  have hn := neg_le_abs (Real.log c)
  dsimp [δ] at hlog hcost
  nlinarith

theorem neg_log_ratio_le_neg_log {β A B : ℝ} (hβ : 0<β) (hA : 0<A) (hB : 0<B) (hB1 : B≤1) :
    -(Real.log (A/B))/β ≤ -(Real.log A)/β := by
  rw [Real.log_div hA.ne' hB.ne']
  apply div_le_div_of_nonneg_right _ hβ.le
  have hlog := Real.log_nonpos hB.le hB1
  linarith

end LaplaceBound

/-- The third connected-moment polynomial of a normalized moment map. The
definition also makes sense for linear projections with function-valued output. -/
def thirdMoment {A B : Type*} [CommRing A] [CommRing B] [Module ℝ B]
    (P : A → B) (F G H : A) : B :=
  P (F * G * H) - P (F * G) * P H - P (F * H) * P G - P (G * H) * P F +
    (2 : ℝ) • (P F * P G * P H)

/-- The algebraic law of total third cumulance. Linearity retains the
conditional third moment and all three conditional-covariance corrections. -/
theorem thirdMoment_comp {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    [Module ℝ A] [Module ℝ B] [Module ℝ D]
    (P : A →ₗ[ℝ] B) (Q : B →ₗ[ℝ] D) (F G H : A) :
    thirdMoment (Q.comp P) F G H =
      thirdMoment Q (P F) (P G) (P H) + Q (thirdMoment P F G H) +
      (Q (P F * (P (G * H) - P G * P H)) - Q (P F) * Q (P (G * H) - P G * P H)) +
      (Q (P G * (P (F * H) - P F * P H)) - Q (P G) * Q (P (F * H) - P F * P H)) +
      (Q (P H * (P (F * G) - P F * P G)) - Q (P H) * Q (P (F * G) - P F * P G)) := by
  simp only [thirdMoment, LinearMap.comp_apply, mul_sub, map_sub, map_add, two_smul ℝ]
  ring

def secondMoment {A B : Type*} [CommRing A] [CommRing B] (P : A → B) (F G : A) : B :=
  P (F * G) - P F * P G

/-- The fourth joint cumulant polynomial, with all fifteen set partitions. -/
def fourthMoment {A B : Type*} [CommRing A] [CommRing B] (P : A → B) (F G H K : A) : B :=
  P (F * G * H * K) -
    (P (F * G * H) * P K + P (F * G * K) * P H + P (F * H * K) * P G + P (G * H * K) * P F) -
    (P (F * G) * P (H * K) + P (F * H) * P (G * K) + P (F * K) * P (G * H)) +
    2 • (P (F * G) * P H * P K + P (F * H) * P G * P K + P (F * K) * P G * P H +
      P (G * H) * P F * P K + P (G * K) * P F * P H + P (H * K) * P F * P G) -
    6 • (P F * P G * P H * P K)

/-- Total fourth cumulance: four mean/third covariances, three pair/pair
covariances and six outer third-cumulant corrections accompany the two
fourth cumulants. This identity is algebraic in the actual linear maps. -/
theorem fourthMoment_comp {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    [Module ℝ A] [Module ℝ B] [Module ℝ D]
    (P : A →ₗ[ℝ] B) (Q : B →ₗ[ℝ] D) (F G H K : A) :
    fourthMoment (Q.comp P) F G H K =
      Q (fourthMoment P F G H K) + fourthMoment Q (P F) (P G) (P H) (P K) +
      secondMoment Q (P F) (thirdMoment P G H K) +
      secondMoment Q (P G) (thirdMoment P F H K) +
      secondMoment Q (P H) (thirdMoment P F G K) +
      secondMoment Q (P K) (thirdMoment P F G H) +
      secondMoment Q (secondMoment P F G) (secondMoment P H K) +
      secondMoment Q (secondMoment P F H) (secondMoment P G K) +
      secondMoment Q (secondMoment P F K) (secondMoment P G H) +
      thirdMoment Q (P F) (P G) (secondMoment P H K) +
      thirdMoment Q (P F) (P H) (secondMoment P G K) +
      thirdMoment Q (P F) (P K) (secondMoment P G H) +
      thirdMoment Q (P G) (P H) (secondMoment P F K) +
      thirdMoment Q (P G) (P K) (secondMoment P F H) +
      thirdMoment Q (P H) (P K) (secondMoment P F G) := by
  simp only [fourthMoment, thirdMoment, secondMoment, LinearMap.comp_apply,
    show (6 : ℕ) = 2 + 2 + 2 by norm_num, add_nsmul, two_nsmul, two_smul ℝ,
    mul_sub, mul_add, sub_mul, map_sub, map_add]
  ring

theorem fourthMoment_eq_singleton_cut {A : Type*} [CommRing A]
    (P : A → ℝ) (F G H K : A) :
    fourthMoment P F G H K = secondMoment P F (G * H * K) -
      P G * secondMoment P F (H * K) - P H * secondMoment P F (G * K) -
      P K * secondMoment P F (G * H) -
      P (G * H) * secondMoment P F K - P (G * K) * secondMoment P F H -
      P (H * K) * secondMoment P F G +
      2 * (P G * P H * secondMoment P F K + P G * P K * secondMoment P F H +
        P H * P K * secondMoment P F G) := by
  simp only [fourthMoment, secondMoment, nsmul_eq_mul, ← mul_assoc]
  ring

theorem fourthMoment_eq_centeredProducts {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : A →ₗ[ℝ] ℝ) (hP : P 1 = 1) (F G H K : A) :
    fourthMoment P F G H K =
      P ((F - (P F) • 1) * (G - (P G) • 1) * (H - (P H) • 1) * (K - (P K) • 1)) -
      secondMoment P F G * secondMoment P H K -
      secondMoment P F H * secondMoment P G K -
      secondMoment P F K * secondMoment P G H := by
  simp only [fourthMoment, secondMoment, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc, one_mul, mul_one, map_sub, map_smul,
    hP, smul_eq_mul, nsmul_eq_mul]
  ring

section Weighted

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- Normalized expectation under a continuous density. -/
def expectation (W F : C(X, ℝ)) : ℝ :=
  (∫ x, W x * F x ∂μ) / ∫ x, W x ∂μ

/-- Connected two-point function under the same density. -/
def covariance (W F G : C(X, ℝ)) : ℝ :=
  expectation μ W (F * G) - expectation μ W F * expectation μ W G

/-- Third connected correlation under the same normalized positive density. -/
def thirdCumulant (W F G H : C(X, ℝ)) : ℝ :=
  thirdMoment (expectation μ W) F G H

theorem thirdCumulant_swap (W F G H : C(X, ℝ)) :
    thirdCumulant μ W F G H = thirdCumulant μ W G F H := by
  simp only [thirdCumulant, thirdMoment, smul_eq_mul, mul_comm G F]
  ring

theorem thirdCumulant_rotate (W F G H : C(X, ℝ)) :
    thirdCumulant μ W F G H = thirdCumulant μ W G H F := by
  have hp : F * G * H = G * H * F := by ring
  simp only [thirdCumulant, thirdMoment, smul_eq_mul, hp, mul_comm H F, mul_comm G F]
  ring

/-- Isolating one mark reduces third cumulance to three covariances. This
form transfers two-set spatial mixing to a three-point tree estimate. -/
theorem thirdCumulant_eq_covariances (W F G H : C(X, ℝ)) :
    thirdCumulant μ W F G H = covariance μ W F (G * H) -
      expectation μ W G * covariance μ W F H -
      expectation μ W H * covariance μ W F G := by
  simp only [thirdCumulant, thirdMoment, covariance, smul_eq_mul,
    mul_assoc F G H, mul_comm G H, mul_comm H F, mul_comm G F]
  ring

def fourthCumulant (W F G H K : C(X, ℝ)) : ℝ :=
  fourthMoment (expectation μ W) F G H K

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem fourthCumulant_swap (W F G H K : C(X, ℝ)) :
    fourthCumulant μ W F G H K = fourthCumulant μ W G F H K := by
  have hFG : F * G = G * F := mul_comm _ _
  simp only [fourthCumulant, fourthMoment, nsmul_eq_mul, hFG]
  ring

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem fourthCumulant_rotate (W F G H K : C(X, ℝ)) :
    fourthCumulant μ W F G H K = fourthCumulant μ W G H K F := by
  have hFGH : F * G * H = G * H * F := by ring
  have hFGK : F * G * K = G * K * F := by ring
  have hFHK : F * H * K = H * K * F := by ring
  simp only [fourthCumulant, fourthMoment, nsmul_eq_mul, hFGH, hFGK, hFHK,
    mul_comm K F, mul_comm H F, mul_comm G F]
  ring

@[simp] theorem expectation_zero (W : C(X, ℝ)) : expectation μ W 0 = 0 := by
  simp [expectation]

theorem partition_pos (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    0 < ∫ x, W x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hW x).le)
    (IntegralKernel.integrable_continuous_fun μ W.continuous)]
  have hs : Function.support W = Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, (hW x).ne', not_false_eq_true, Set.mem_univ]
  simp [hs]

/-- A nonzero scalar vacuum factor cancels from normalized expectations. -/
theorem expectation_smul_density (W F : C(X, ℝ)) {c : ℝ} (hc : c ≠ 0) :
    expectation μ (c • W) F = expectation μ W F := by
  simp only [expectation, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]
  exact mul_div_mul_left _ _ hc

theorem covariance_smul_density (W F G : C(X, ℝ)) {c : ℝ} (hc : c ≠ 0) :
    covariance μ (c • W) F G = covariance μ W F G := by
  simp only [covariance, expectation_smul_density μ _ _ hc]


theorem expectation_sub (W F G : C(X, ℝ)) :
    expectation μ W (F - G) = expectation μ W F - expectation μ W G := by
  simp only [expectation, ContinuousMap.sub_apply, mul_sub]
  rw [integral_sub (IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (IntegralKernel.integrable_continuous_fun μ (by fun_prop)), sub_div]

theorem expectation_add (W F G : C(X, ℝ)) :
    expectation μ W (F + G) = expectation μ W F + expectation μ W G := by
  simp only [expectation, ContinuousMap.add_apply, mul_add]
  rw [integral_add (IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (IntegralKernel.integrable_continuous_fun μ (by fun_prop)), add_div]

theorem expectation_one (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    expectation μ W 1 = 1 := by
  simp only [expectation, ContinuousMap.one_apply, mul_one]
  exact div_self (partition_pos μ W hW).ne'

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem expectation_const_mul (W F : C(X, ℝ)) (c : ℝ) :
    expectation μ W (ContinuousMap.const X c * F) = c * expectation μ W F := by
  simp only [expectation, ContinuousMap.mul_apply, ContinuousMap.const_apply]
  simp_rw [mul_left_comm (W _) c]
  rw [integral_const_mul, mul_div_assoc]

/-- The weighted expectation as a linear map on continuous marks. -/
def expectationLinear (W : C(X, ℝ)) : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun := expectation μ W
  map_add' := expectation_add μ W
  map_smul' c F := expectation_const_mul μ W F c

/-- A uniform observable bound survives normalization by a positive weight. -/
theorem abs_expectation_le (W F : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {C : ℝ} (hF : ∀ x, |F x| ≤ C) : |expectation μ W F| ≤ C := by
  have hZ := partition_pos μ W hW
  rw [expectation, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc
    |∫ x, W x * F x ∂μ| ≤ ∫ x, |W x * F x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => W x * F x)
    _ = ∫ x, W x * |F x| ∂μ := by
      congr 1
      funext x
      rw [abs_mul, abs_of_pos (hW x)]
    _ ≤ ∫ x, W x * C ∂μ := integral_mono
      (IntegralKernel.integrable_continuous_fun μ (by fun_prop))
      (IntegralKernel.integrable_continuous_fun μ (by fun_prop))
      (fun x => mul_le_mul_of_nonneg_left (hF x) (hW x).le)
    _ = C * ∫ x, W x ∂μ := by rw [integral_mul_const, mul_comm]

theorem expectation_sum {ι : Type*} (W : C(X, ℝ)) (s : Finset ι) (F : ι → C(X, ℝ)) :
    expectation μ W (∑ i ∈ s, F i) = ∑ i ∈ s, expectation μ W (F i) :=
  map_sum (expectationLinear μ W) F s

theorem covariance_sum {ι κ : Type*} (W : C(X, ℝ)) (s : Finset ι) (t : Finset κ)
    (F : ι → C(X, ℝ)) (G : κ → C(X, ℝ)) :
    covariance μ W (∑ i ∈ s, F i) (∑ j ∈ t, G j) =
      ∑ i ∈ s, ∑ j ∈ t, covariance μ W (F i) (G j) := by
  simp only [covariance, Finset.sum_mul, Finset.mul_sum, expectation_sum, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_comm


/-- A contact-free bound requiring no spatial separation; useful at the
diagonal as well as at nearby coordinates. -/
theorem abs_covariance_le (W F G : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {CF CG : ℝ} (hCF : 0 ≤ CF) (hCG : 0 ≤ CG)
    (hF : ∀ x, |F x| ≤ CF) (hG : ∀ x, |G x| ≤ CG) :
    |covariance μ W F G| ≤ 2 * CF * CG := by
  have hFG : |expectation μ W (F * G)| ≤ CF * CG :=
    abs_expectation_le μ W (F * G) hW (fun x ↦ by
      rw [ContinuousMap.mul_apply, abs_mul]
      exact mul_le_mul (hF x) (hG x) (abs_nonneg _) hCF)
  have hp : |expectation μ W F * expectation μ W G| ≤ CF * CG := by
    rw [abs_mul, mul_comm |expectation μ W F|, mul_comm CF]
    exact mul_le_mul (abs_expectation_le μ W G hW hG)
      (abs_expectation_le μ W F hW hF) (abs_nonneg _) hCG
  exact (abs_sub _ _).trans (by nlinarith)

/-- Local approximations of transported marks have an explicit covariance
cost under the same generated measure. -/
theorem abs_covariance_sub_le (W F G f g : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {B C εF εG : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hεF : 0 ≤ εF) (hεG : 0 ≤ εG)
    (hf : ∀ x, |f x| ≤ B) (hG : ∀ x, |G x| ≤ C)
    (hFf : ∀ x, |F x - f x| ≤ εF) (hGg : ∀ x, |G x - g x| ≤ εG) :
    |covariance μ W F G - covariance μ W f g| ≤ 2 * εF * C + 2 * B * εG := by
  have he : covariance μ W F G - covariance μ W f g =
      covariance μ W (F-f) G + covariance μ W f (G-g) := by
    simp only [covariance, sub_mul, mul_sub, expectation_sub]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_covariance_le μ W (F-f) G hW hεF hC hFf hG)
    (abs_covariance_le μ W f (G-g) hW hB hεG hf hGg))


/-- Remove the mean under the explicitly supplied generated density. -/
def centered (W F : C(X, ℝ)) : C(X, ℝ) := F - (expectation μ W F) • 1

theorem abs_centered_le (W F : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {B : ℝ} (hF : ∀ x, |F x| ≤ B) (x : X) : |centered μ W F x| ≤ 2 * B := by
  change |F x - expectation μ W F * 1| ≤ _
  rw [mul_one]
  exact (abs_sub _ _).trans (by linarith [hF x, abs_expectation_le μ W F hW hF])

theorem expectation_centered (W F : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    expectation μ W (centered μ W F) = 0 := by
  change (expectationLinear μ W) (F - (expectation μ W F) • 1) = 0
  rw [map_sub, map_smul]
  change expectation μ W F - expectation μ W F * expectation μ W 1 = 0
  rw [expectation_one μ W hW]
  ring

theorem covariance_centered (W F G : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    covariance μ W (centered μ W F) (centered μ W G) = covariance μ W F G := by
  let P := expectationLinear μ W
  have hP : P 1 = 1 := expectation_one μ W hW
  change P ((F - (P F) • 1) * (G - (P G) • 1)) - P (F - (P F) • 1) *
    P (G - (P G) • 1) = P (F * G) - P F * P G
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    one_mul, mul_one, map_sub, map_smul, hP, smul_eq_mul]
  ring

/-- Positivity is retained by normalization with the actual density. -/
theorem expectation_nonneg (W F : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    (hF : ∀ x, 0 ≤ F x) : 0 ≤ expectation μ W F := by
  apply div_nonneg
  · exact integral_nonneg (fun x => mul_nonneg (hW x).le (hF x))
  · exact (partition_pos μ W hW).le

theorem expectation_mono (W F G : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    (hFG : ∀ x, F x ≤ G x) : expectation μ W F ≤ expectation μ W G := by
  have h := expectation_nonneg μ W (G-F) hW (fun x => sub_nonneg.mpr (hFG x))
  rw [expectation_sub] at h
  linarith

/-- A local exponential moment bounds every positive integer moment. -/
theorem expectation_pow_le_of_exp (W H : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    (hH : ∀ x, 0 ≤ H x) {t M : ℝ} (ht : 0 < t)
    (hsource : expectation μ W ⟨fun x => Real.exp (t*H x), by fun_prop⟩ ≤ M) (k : ℕ) :
    expectation μ W (H^k) ≤ (k.factorial : ℝ)*M/t^k := by
  have hk : (0:ℝ) < k.factorial := by positivity
  have hp (x : X) : H x^k ≤ ((k.factorial : ℝ)/t^k)*Real.exp (t*H x) := by
    have h := Real.pow_div_factorial_le_exp (t*H x) (mul_nonneg ht.le (hH x)) k
    rw [div_le_iff₀ hk,mul_pow] at h
    calc
      _ ≤ (Real.exp (t*H x)*(k.factorial:ℝ))/t^k := by
        apply (le_div_iff₀ (pow_pos ht k)).mpr
        simpa only [mul_comm] using h
      _ = _ := by ring
  have h := expectation_mono μ W (H^k)
    (((k.factorial : ℝ)/t^k) • ⟨fun x => Real.exp (t*H x), by fun_prop⟩) hW hp
  have he : expectation μ W
      (((k.factorial : ℝ)/t^k) • ⟨fun x => Real.exp (t*H x), by fun_prop⟩) =
      ((k.factorial : ℝ)/t^k)*expectation μ W ⟨fun x => Real.exp (t*H x), by fun_prop⟩ :=
    map_smul (expectationLinear μ W) _ _
  rw [he] at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hsource (show 0 ≤ (k.factorial : ℝ)/t^k by positivity),
    show ((k.factorial : ℝ)/t^k)*M = (k.factorial : ℝ)*M/t^k by ring])

theorem abs_expectation_le_of_pointwise (W F H : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    (hFH : ∀ x, |F x| ≤ H x) : |expectation μ W F| ≤ expectation μ W H := by
  have hp := expectation_mono μ W F H hW (fun x => (le_abs_self _).trans (hFH x))
  have hn := expectation_mono μ W (-F) H hW (fun x => (neg_le_abs _).trans (hFH x))
  have he : expectation μ W (-F) = -expectation μ W F := map_neg (expectationLinear μ W) F
  rw [he] at hn
  exact abs_le.mpr ⟨by linarith, hp⟩

/-- A covariance costs the mean error envelope, rather than its supremum. -/
theorem abs_covariance_le_mean_envelope (W F G H : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {C : ℝ} (hF : ∀ x, |F x| ≤ H x) (hG : ∀ x, |G x| ≤ C) :
    |covariance μ W F G| ≤ 2*C*expectation μ W H := by
  have hH : ∀ x, 0 ≤ H x := fun x => (abs_nonneg _).trans (hF x)
  have hmean := expectation_nonneg μ W H hW hH
  have hFG : |expectation μ W (F*G)| ≤ C*expectation μ W H := by
    have h := abs_expectation_le_of_pointwise μ W (F*G) (ContinuousMap.const X C * H) hW
      (fun x => by
        simp only [ContinuousMap.mul_apply,ContinuousMap.const_apply,abs_mul]
        simpa only [mul_comm] using mul_le_mul (hF x) (hG x) (abs_nonneg _) (hH x))
    rwa [expectation_const_mul] at h
  have hp : |expectation μ W F * expectation μ W G| ≤ expectation μ W H*C := by
    rw [abs_mul]
    exact mul_le_mul (abs_expectation_le_of_pointwise μ W F H hW hF)
      (abs_expectation_le μ W G hW hG) (abs_nonneg _) hmean
  unfold covariance
  exact (abs_sub _ _).trans (by nlinarith)

/-- Same-measure covariance comparison with integrated local error budgets. -/
theorem abs_covariance_sub_le_mean_envelopes (W F G f g H J : C(X, ℝ))
    (hW : ∀ x, 0 < W x) {B C : ℝ}
    (hf : ∀ x, |f x| ≤ B) (hG : ∀ x, |G x| ≤ C)
    (hFf : ∀ x, |F x-f x| ≤ H x) (hGg : ∀ x, |G x-g x| ≤ J x) :
    |covariance μ W F G-covariance μ W f g| ≤
      2*C*expectation μ W H+2*B*expectation μ W J := by
  have he : covariance μ W F G - covariance μ W f g =
      covariance μ W (F-f) G + covariance μ W (G-g) f := by
    simp only [covariance,sub_mul,mul_sub,expectation_sub,mul_comm G f,mul_comm g f]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_covariance_le_mean_envelope μ W (F-f) G H hW hFf hG)
    (abs_covariance_le_mean_envelope μ W (G-g) f J hW hGg hf))

theorem covariance_self_nonneg (W F : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    0 ≤ covariance μ W F F := by
  rw [← covariance_centered μ W F F hW, covariance, expectation_centered μ W F hW]
  simp only [zero_mul, sub_zero]
  exact expectation_nonneg μ W _ hW (fun x => mul_self_nonneg _)

theorem covariance_add_self (W F G : C(X, ℝ)) :
    covariance μ W (F+G) (F+G) = covariance μ W F F + 2*covariance μ W F G + covariance μ W G G := by
  simp only [covariance, add_mul, mul_add, expectation_add, mul_comm G F]
  ring

theorem covariance_sub_self (W F G : C(X, ℝ)) :
    covariance μ W (F-G) (F-G) = covariance μ W F F - 2*covariance μ W F G + covariance μ W G G := by
  simp only [covariance, sub_mul, mul_sub, expectation_sub, mul_comm G F]
  ring

/-- The arithmetic-mean variance bound is convenient for telescoping exact
covariance ledgers. It needs no coupling or spatial hypothesis. -/
theorem abs_covariance_le_variances (W F G : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    |covariance μ W F G| ≤ (covariance μ W F F + covariance μ W G G)/2 := by
  have hp := covariance_self_nonneg μ W (F+G) hW
  have hn := covariance_self_nonneg μ W (F-G) hW
  rw [covariance_add_self] at hp
  rw [covariance_sub_self] at hn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem covariance_smul (W F G : C(X, ℝ)) (a b : ℝ) :
    covariance μ W (a • F) (b • G) = a*b*covariance μ W F G := by
  have hm : (a • F) * (b • G) = (a*b) • (F*G) := by ext x; simp; ring
  let P := expectationLinear μ W
  change P ((a • F) * (b • G)) - P (a • F)*P (b • G) = a*b*(P (F*G)-P F*P G)
  rw [hm, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Cauchy--Schwarz for the exact normalized covariance. -/
theorem covariance_sq_le (W F G : C(X,ℝ)) (hW : ∀ x, 0 < W x) :
    covariance μ W F G ^ 2 ≤ covariance μ W F F * covariance μ W G G := by
  have hp (t:ℝ) : 0 ≤ covariance μ W F F*(t*t)+(2*covariance μ W F G)*t+covariance μ W G G := by
    have h := covariance_self_nonneg μ W (t • F + G) hW
    rw [covariance_add_self,covariance_smul] at h
    have he : covariance μ W (t • F) G = t*covariance μ W F G := by
      simpa using covariance_smul μ W F G t 1
    rw [he] at h
    nlinarith
  have h := discrim_le_zero hp
  dsimp [discrim] at h
  nlinarith

/-- Integrated second moments, rather than suprema, control covariance. -/
theorem abs_covariance_le_second_moments (W F G : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : expectation μ W (F*F) ≤ A^2) (hG : expectation μ W (G*G) ≤ B^2) :
    |covariance μ W F G| ≤ A*B := by
  have hff : covariance μ W F F ≤ A^2 := by
    unfold covariance
    nlinarith [sq_nonneg (expectation μ W F)]
  have hgg : covariance μ W G G ≤ B^2 := by
    unfold covariance
    nlinarith [sq_nonneg (expectation μ W G)]
  have h := (covariance_sq_le μ W F G hW).trans
    (mul_le_mul hff hgg (covariance_self_nonneg μ W G hW) (sq_nonneg A))
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hA hB)).mp (by simpa only [sq_abs,mul_pow] using h)

/-- Two L2 remainders give a covariance comparison under the same exact weight. -/
theorem abs_covariance_sub_le_second_moments (W F G f g : C(X,ℝ))
    (hW : ∀ x,0<W x) {A B C D : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D)
    (hF : expectation μ W ((F-f)*(F-f))≤A^2)
    (hG : expectation μ W ((G-g)*(G-g))≤B^2)
    (hf : expectation μ W (f*f)≤C^2) (hG' : expectation μ W (G*G)≤D^2) :
    |covariance μ W F G-covariance μ W f g|≤A*D+B*C := by
  have he : covariance μ W F G-covariance μ W f g =
      covariance μ W (F-f) G+covariance μ W (G-g) f := by
    simp only [covariance,sub_mul,mul_sub,expectation_sub,mul_comm G f,mul_comm g f]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_covariance_le_second_moments μ W (F-f) G hW hA hD hF hG')
    (abs_covariance_le_second_moments μ W (G-g) f hW hB hC hG hf))

theorem covariance_self_le_sq (W F : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ x, |F x| ≤ B) : covariance μ W F F ≤ B^2 := by
  have h := abs_expectation_le μ W (F*F) hW (C := B^2) (fun x => by
    simp only [ContinuousMap.mul_apply, abs_mul, pow_two]
    exact mul_le_mul (hF x) (hF x) (abs_nonneg _) hB)
  unfold covariance
  have he := le_abs_self (expectation μ W (F*F))
  nlinarith [sq_nonneg (expectation μ W F)]

theorem fourthCumulant_eq_centeredProducts (W F G H K : C(X, ℝ))
    (hW : ∀ x, 0 < W x) :
    fourthCumulant μ W F G H K =
      expectation μ W (centered μ W F * centered μ W G * centered μ W H * centered μ W K) -
      covariance μ W F G * covariance μ W H K -
      covariance μ W F H * covariance μ W G K -
      covariance μ W F K * covariance μ W G H :=
  fourthMoment_eq_centeredProducts (expectationLinear μ W) (expectation_one μ W hW) F G H K

theorem fourthCumulant_eq_pair_cut (W F G H K : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    fourthCumulant μ W F G H K =
      covariance μ W (centered μ W F * centered μ W G) (centered μ W H * centered μ W K) -
      covariance μ W F H * covariance μ W G K -
      covariance μ W F K * covariance μ W G H := by
  rw [fourthCumulant_eq_centeredProducts μ W F G H K hW]
  have hm (A B : C(X, ℝ)) : expectation μ W (centered μ W A * centered μ W B) = covariance μ W A B := by
    have h := covariance_centered μ W A B hW
    simpa only [covariance, expectation_centered μ W _ hW, zero_mul, sub_zero] using h
  simp only [covariance, hm]
  simp only [mul_assoc]

theorem fourthCumulant_eq_singleton_cut (W F G H K : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    fourthCumulant μ W F G H K =
      covariance μ W (centered μ W F) (centered μ W G * centered μ W H * centered μ W K) -
      covariance μ W F G * covariance μ W H K -
      covariance μ W F H * covariance μ W G K -
      covariance μ W F K * covariance μ W G H := by
  rw [fourthCumulant_eq_centeredProducts μ W F G H K hW]
  simp only [covariance, expectation_centered μ W F hW, zero_mul, sub_zero, mul_assoc]

theorem abs_fourthCumulant_le (W F G H K : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ x, |F x| ≤ B) (hG : ∀ x, |G x| ≤ B)
    (hH : ∀ x, |H x| ≤ B) (hK : ∀ x, |K x| ≤ B) :
    |fourthCumulant μ W F G H K| ≤ 28 * B^4 := by
  have hprod : |expectation μ W (centered μ W F * centered μ W G * centered μ W H * centered μ W K)| ≤ 16 * B^4 := by
    apply abs_expectation_le μ W _ hW
    intro x
    simp only [ContinuousMap.mul_apply, abs_mul]
    calc
      _ ≤ (2*B)*(2*B)*(2*B)*(2*B) := by
        gcongr
        · exact abs_centered_le μ W F hW hF x
        · exact abs_centered_le μ W G hW hG x
        · exact abs_centered_le μ W H hW hH x
        · exact abs_centered_le μ W K hW hK x
      _ = _ := by ring
  have hb (A D : C(X, ℝ)) (hA : ∀ x, |A x| ≤ B) (hD : ∀ x, |D x| ≤ B) :
      |covariance μ W A D| ≤ 2*B^2 := by
    simpa only [pow_two, mul_assoc] using abs_covariance_le μ W A D hW hB hB hA hD
  have hpair (A D V Z : C(X, ℝ))
      (hA : ∀ x, |A x| ≤ B) (hD : ∀ x, |D x| ≤ B)
      (hV : ∀ x, |V x| ≤ B) (hZ : ∀ x, |Z x| ≤ B) :
      |covariance μ W A D * covariance μ W V Z| ≤ 4*B^4 := by
    rw [abs_mul]
    calc
      _ ≤ (2*B^2)*(2*B^2) := mul_le_mul (hb A D hA hD) (hb V Z hV hZ) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [fourthCumulant_eq_centeredProducts μ W F G H K hW]
  have ht (a b c d : ℝ) : |a-b-c-d| ≤ |a|+|b|+|c|+|d| := by
    linarith [abs_sub (a-b-c) d, abs_sub (a-b) c, abs_sub a b]
  apply (ht _ _ _ _).trans
  linarith [hpair F G H K hF hG hH hK, hpair F H G K hF hH hG hK,
    hpair F K G H hF hK hG hH]

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem fourthCumulant_swap_middle (W F G H K : C(X, ℝ)) :
    fourthCumulant μ W F G H K = fourthCumulant μ W F H G K := by
  simp only [fourthCumulant, fourthMoment, nsmul_eq_mul]
  ring

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem fourthCumulant_swap_last (W F G H K : C(X, ℝ)) :
    fourthCumulant μ W F G H K = fourthCumulant μ W F G K H := by
  simp only [fourthCumulant, fourthMoment, nsmul_eq_mul]
  ring

/-- A singleton cut or a pair cut controls the fourth connected response.
Only covariances crossing the cut require a spatial estimate. -/
theorem abs_fourthCumulant_le_singleton_cut (W F G H K : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (_hF : ∀ x, |F x| ≤ B) (hG : ∀ x, |G x| ≤ B)
    (hH : ∀ x, |H x| ≤ B) (hK : ∀ x, |K x| ≤ B)
    (hFGHK : |covariance μ W (centered μ W F)
      (centered μ W G * centered μ W H * centered μ W K)| ≤ 16 * B^4 * C)
    (hFG : |covariance μ W F G| ≤ B^2*C)
    (hFH : |covariance μ W F H| ≤ B^2*C)
    (hFK : |covariance μ W F K| ≤ B^2*C) :
    |fourthCumulant μ W F G H K| ≤ 22 * B^4 * C := by
  have hb (A D : C(X, ℝ)) (hA : ∀ x, |A x| ≤ B) (hD : ∀ x, |D x| ≤ B) :
      |covariance μ W A D| ≤ 2*B^2 := by
    simpa only [pow_two, mul_assoc] using abs_covariance_le μ W A D hW hB hB hA hD
  have hpair (a b : ℝ) (ha : |a| ≤ B^2*C) (hb : |b| ≤ 2*B^2) : |a*b| ≤ 2*B^4*C := by
    rw [abs_mul]
    calc
      _ ≤ (B^2*C)*(2*B^2) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [fourthCumulant_eq_singleton_cut μ W F G H K hW]
  have ht (a b c d : ℝ) : |a-b-c-d| ≤ |a|+|b|+|c|+|d| := by
    linarith [abs_sub (a-b-c) d, abs_sub (a-b) c, abs_sub a b]
  apply (ht _ _ _ _).trans
  linarith [hpair _ _ hFG (hb H K hH hK), hpair _ _ hFH (hb G K hG hK),
    hpair _ _ hFK (hb G H hG hH)]

theorem abs_fourthCumulant_le_pair_cut (W F G H K : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (_hF : ∀ x, |F x| ≤ B) (hG : ∀ x, |G x| ≤ B)
    (hH : ∀ x, |H x| ≤ B) (hK : ∀ x, |K x| ≤ B)
    (hFGHK : |covariance μ W (centered μ W F * centered μ W G)
      (centered μ W H * centered μ W K)| ≤ 16 * B^4 * C)
    (hFH : |covariance μ W F H| ≤ B^2*C)
    (hFK : |covariance μ W F K| ≤ B^2*C) :
    |fourthCumulant μ W F G H K| ≤ 22 * B^4 * C := by
  have hb (A D : C(X, ℝ)) (hA : ∀ x, |A x| ≤ B) (hD : ∀ x, |D x| ≤ B) :
      |covariance μ W A D| ≤ 2*B^2 := by
    simpa only [pow_two, mul_assoc] using abs_covariance_le μ W A D hW hB hB hA hD
  have hpair (a b : ℝ) (ha : |a| ≤ B^2*C) (hb : |b| ≤ 2*B^2) : |a*b| ≤ 2*B^4*C := by
    rw [abs_mul]
    calc
      _ ≤ (B^2*C)*(2*B^2) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [fourthCumulant_eq_pair_cut μ W F G H K hW]
  have ht (a b c : ℝ) : |a-b-c| ≤ |a|+|b|+|c| := by
    linarith [abs_sub (a-b) c, abs_sub a b]
  apply (ht _ _ _).trans
  nlinarith [hpair _ _ hFH (hb G K hG hK), hpair _ _ hFK (hb G H hG hH),
    mul_nonneg (pow_nonneg hB 4) hC]

/-- The probability law represented by the existing normalized weighted expectation. -/
def normalizedLaw (W : C(X, ℝ)) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (W x / ∫ y, W y ∂μ))

theorem isProbabilityMeasure_normalizedLaw (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) :
    IsProbabilityMeasure (normalizedLaw μ W) := by
  constructor
  rw [normalizedLaw, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((IntegralKernel.integrable_continuous_fun μ W.continuous).div_const _)
      (Filter.Eventually.of_forall fun x => div_nonneg (hW x).le (partition_pos μ W hW).le),
    integral_div, div_self (partition_pos μ W hW).ne', ENNReal.ofReal_one]

open Mettapedia.ProbabilityTheory.ConditionalMoments

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
lemma normalizedLaw_eq_tilted_log (W : C(X,ℝ)) (hW : ∀x,0<W x) :
    normalizedLaw μ W=μ.tilted (fun x => Real.log (W x)) := by
  simp only [normalizedLaw,Measure.tilted,Real.exp_log (hW _)]

/-- Conditioning a positive compact weight amounts exactly to conditioning
its reference measure. The interaction and its new normalizer are retained. -/
theorem cond_normalizedLaw (W : C(X,ℝ)) (hW : ∀x,0<W x)
    {s : Set X} (hs : MeasurableSet s) :
    ProbabilityTheory.cond (normalizedLaw μ W) s=
      normalizedLaw (ProbabilityTheory.cond μ s) W := by
  by_cases hne : μ s=0
  · have hw : normalizedLaw μ W s=0 := withDensity_absolutelyContinuous μ _ hne
    rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hw,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hne]
    simp [normalizedLaw]
  · have hμs : 0<μ.real s := ENNReal.toReal_pos hne (measure_ne_top μ s)
    have := ProbabilityTheory.cond_isProbabilityMeasure hne
    rw [normalizedLaw_eq_tilted_log μ W hW,normalizedLaw_eq_tilted_log (ProbabilityTheory.cond μ s) W hW]
    apply cond_tilted_eq (W.continuous.measurable.log) hs hμs
    · simpa only [Real.exp_log (hW _)] using partition_pos μ W hW
    · have h := mul_pos hμs (partition_pos (ProbabilityTheory.cond μ s) W hW)
      rw [integral_cond_mul hs] at h
      simpa only [Real.exp_log (hW _)] using h

theorem integral_normalizedLaw (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) (F : C(X, ℝ)) :
    (∫ x, F x ∂normalizedLaw μ W) = expectation μ W F := by
  rw [normalizedLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (hW _).le (partition_pos μ W hW).le), smul_eq_mul]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
  rfl

theorem covariance_normalizedLaw (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) (F G : C(X, ℝ)) :
    ProbabilityTheory.covariance F G (normalizedLaw μ W) = covariance μ W F G := by
  unfold ProbabilityTheory.covariance
  rw [integral_normalizedLaw μ W hW F, integral_normalizedLaw μ W hW G]
  have he : (fun x => (F x - expectation μ W F) * (G x - expectation μ W G)) =
      fun x => (centered μ W F * centered μ W G) x := by
    funext x
    simp [centered]
  rw [he, integral_normalizedLaw μ W hW]
  have h := covariance_centered μ W F G hW
  simpa only [covariance, expectation_centered μ W _ hW, zero_mul, sub_zero] using h


/-- Nonnegative relative entropy pays for the true normalization denominator.
The equality for log W keeps the action and coupling explicit. -/
theorem boltzmann_mean_action_le_log_partition (W S : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    (β : ℝ) (hlog : ∀ x, Real.log (W x) = -β*S x) :
    β * expectation μ W S ≤ -Real.log (∫ x, W x ∂μ) := by
  let Z := ∫ x, W x ∂μ
  have hZ : 0 < Z := partition_pos μ W hW
  let ρ : X → ℝ := fun x => W x / Z
  have hρ (x : X) : 0 < ρ x := div_pos (hW x) hZ
  have hcρ : Continuous ρ := W.continuous.div_const Z
  have hclog : Continuous (fun x => Real.log (ρ x)) := hcρ.log (fun x => (hρ x).ne')
  have hi := integral_mono (IntegralKernel.integrable_continuous_fun μ (hcρ.sub continuous_const))
    (IntegralKernel.integrable_continuous_fun μ (hcρ.mul hclog))
    (fun x => Real.self_sub_one_le_mul_log (hρ x).le)
  have hmean : (∫ x, ρ x ∂μ) = 1 := by
    dsimp [ρ]
    rw [integral_div]
    exact div_self hZ.ne'
  simp only [Pi.sub_apply, Pi.mul_apply] at hi
  rw [integral_sub (IntegralKernel.integrable_continuous_fun μ hcρ) (integrable_const 1),
    hmean] at hi
  have he (x : X) : ρ x * Real.log (ρ x) =
      (-β)*(W x*S x)/Z - Real.log Z * ρ x := by
    dsimp only [ρ]
    rw [Real.log_div (hW x).ne' hZ.ne', hlog]
    ring
  simp_rw [he] at hi
  have hi1 : Integrable (fun x => (-β)*(W x*S x)/Z) μ :=
    IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  have hi2 : Integrable (fun x => Real.log Z * ρ x) μ :=
    IntegralKernel.integrable_continuous_fun μ (by fun_prop)
  rw [integral_sub hi1 hi2,
    integral_div, integral_const_mul, integral_const_mul, hmean] at hi
  simp only [integral_const] at hi
  simp at hi
  change β*((∫ x, W x*S x ∂μ)/Z) ≤ -Real.log Z
  rw [neg_div, mul_div_assoc] at hi
  linarith

/-- Comparing two actual Boltzmann laws cancels their common normalization
scale. Both partition functions remain explicit. -/
theorem boltzmann_mean_action_le_log_partition_ratio
    (W V S : C(X, ℝ)) (hW : ∀ x, 0 < W x) (hV : ∀ x, 0 < V x)
    (β γ : ℝ) (hw : ∀ x, Real.log (W x) = -β*S x)
    (hv : ∀ x, Real.log (V x) = -γ*S x) :
    (β-γ)*expectation μ W S ≤
      Real.log (∫ x, V x ∂μ) - Real.log (∫ x, W x ∂μ) := by
  let R : C(X, ℝ) := ⟨fun x => W x / V x, W.continuous.div V.continuous (fun x => (hV x).ne')⟩
  have hR : ∀ x, 0 < R x := fun x => div_pos (hW x) (hV x)
  let := isProbabilityMeasure_normalizedLaw μ V hV
  have hlog (x : X) : Real.log (R x) = -(β-γ)*S x := by
    rw [show R x = W x/V x from rfl, Real.log_div (hW x).ne' (hV x).ne',hw,hv]
    ring
  have h := boltzmann_mean_action_le_log_partition (normalizedLaw μ V) R S hR (β-γ) hlog
  have hVR : V*R=W := by
    ext x
    change V x*(W x/V x)=W x
    exact mul_div_cancel₀ _ (hV x).ne'
  have hVRS : V*(R*S)=W*S := by rw [← mul_assoc,hVR]
  have hZw := partition_pos μ W hW
  have hZv := partition_pos μ V hV
  have hZR : (∫ x, R x ∂normalizedLaw μ V) = (∫ x, W x ∂μ)/(∫ x, V x ∂μ) := by
    rw [integral_normalizedLaw μ V hV R]
    change (∫ x, (V*R) x ∂μ)/(∫ x, V x ∂μ)=_
    rw [hVR]
  have hER : expectation (normalizedLaw μ V) R S = expectation μ W S := by
    unfold expectation
    change (∫ x, (R*S) x ∂normalizedLaw μ V)/(∫ x, R x ∂normalizedLaw μ V) = _
    rw [integral_normalizedLaw μ V hV (R*S),hZR]
    change ((∫ x, (V*(R*S)) x ∂μ)/(∫ x, V x ∂μ))/_=_
    rw [hVRS]
    change ((∫ x, W x*S x ∂μ)/(∫ x, V x ∂μ))/_=_
    field_simp
  rw [hER,hZR,Real.log_div hZw.ne' hZv.ne'] at h
  linarith

/-- A lower partition bound on any measurable small-action event. The event
may depend on volume; its logarithmic cost must be tracked explicitly. -/
theorem boltzmann_partition_lower (W S : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {β a : ℝ} (hβ : 0 ≤ β) (hlog : ∀ x, Real.log (W x) = -β*S x)
    (A : Set X) (hA : MeasurableSet A) (hS : ∀ x ∈ A, S x ≤ a) :
    μ.real A * Real.exp (-β*a) ≤ ∫ x, W x ∂μ := by
  calc
    _ = ∫ _x in A, Real.exp (-β*a) ∂μ := (setIntegral_const _).symm
    _ ≤ ∫ x in A, W x ∂μ := by
      apply setIntegral_mono_on (integrableOn_const (measure_ne_top μ A))
        (IntegralKernel.integrable_continuous_fun μ W.continuous).integrableOn hA
      intro x hx
      rw [← Real.exp_log (hW x), hlog]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hS x hx) (neg_nonpos.mpr hβ))
    _ ≤ ∫ x, W x ∂μ := setIntegral_le_integral
      (IntegralKernel.integrable_continuous_fun μ W.continuous)
      (Filter.Eventually.of_forall fun x => (hW x).le)

/-- The extensive entropy cost becomes explicit rather than being hidden in
a small-field hypothesis. -/
theorem boltzmann_mean_action_le (W S : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {β a : ℝ} (hβ : 0 < β) (hlog : ∀ x, Real.log (W x) = -β*S x)
    (A : Set X) (hA : MeasurableSet A) (hApos : 0 < μ.real A)
    (hS : ∀ x ∈ A, S x ≤ a) :
    expectation μ W S ≤ a - Real.log (μ.real A)/β := by
  have hbound := boltzmann_partition_lower μ W S hW hβ.le hlog A hA hS
  have hlogbound := Real.log_le_log (mul_pos hApos (Real.exp_pos _)) hbound
  rw [Real.log_mul hApos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlogbound
  have hmean := boltzmann_mean_action_le_log_partition μ W S hW β hlog
  apply (mul_le_mul_iff_right₀ hβ).mp
  have he : β*(a - Real.log (μ.real A)/β) = a*β - Real.log (μ.real A) := by field_simp
  rw [he]
  nlinarith



end Weighted

section NormalizerRatios
open CompactTransferGap
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma integral_normalizedLaw_prod (W : C(X,ℝ)) (V : C(Y,ℝ))
    (hW : ∀x,0<W x) (hV : ∀y,0<V y) (F : X × Y → ℝ) :
    (∫p,F p ∂(normalizedLaw μ W).prod (normalizedLaw ν V))=
      (∫p,W p.1*V p.2*F p ∂μ.prod ν)/((∫x,W x ∂μ)*(∫y,V y ∂ν)) := by
  have hZ := partition_pos μ W hW
  have hZ' := partition_pos ν V hV
  unfold normalizedLaw
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun p => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (hW _).le hZ.le),
    ENNReal.toReal_ofReal (div_nonneg (hV _).le hZ'.le),smul_eq_mul]
  have he (p : X × Y) : (W p.1/(∫x,W x ∂μ))*(V p.2/(∫y,V y ∂ν))*F p=
      (W p.1*V p.2*F p)/((∫x,W x ∂μ)*(∫y,V y ∂ν)) := by ring
  simp_rw [he]
  exact integral_div _ _

/-- Exact ratio of four normalizers, expressed under the two actual one-side
marginal laws. The reference values and both normalization denominators remain. -/
theorem normalizer_crossRatio_eq_integral (Q : C(X × Y,ℝ)) (hQ : ∀p,0<Q p)
    (x₀ : X) (y₀ : Y) :
    let A : C(X,ℝ) := ⟨fun x => Q (x,y₀),Q.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let B : C(Y,ℝ) := ⟨fun y => Q (x₀,y),Q.continuous.comp (continuous_const.prodMk continuous_id)⟩
    ((∫p,Q p ∂μ.prod ν)*Q (x₀,y₀))/((∫x,A x ∂μ)*(∫y,B y ∂ν))=
      ∫p,(Q p*Q (x₀,y₀))/(A p.1*B p.2) ∂(normalizedLaw μ A).prod (normalizedLaw ν B) := by
  dsimp only
  rw [integral_normalizedLaw_prod μ ν _ _ (fun x => hQ (x,y₀)) (fun y => hQ (x₀,y))]
  congr 1
  simp only [ContinuousMap.coe_mk]
  have he (p : X × Y) : Q (p.1,y₀)*Q (x₀,p.2)*((Q p*Q (x₀,y₀))/(Q (p.1,y₀)*Q (x₀,p.2)))=
      Q p*Q (x₀,y₀) := by
    exact mul_div_cancel₀ _ (mul_ne_zero (hQ _).ne' (hQ _).ne')
  simp_rw [he]
  exact (integral_mul_const _ _).symm

/-- A four-corner logarithmic bound is preserved by the two actual generated
side integrations. Positivity and all normalization factors are explicit. -/
theorem abs_log_normalizer_crossRatio_le [SecondCountableTopology Y] (Q : C(X × Y,ℝ)) (hQ : ∀p,0<Q p)
    (x₀ : X) (y₀ : Y) {C : ℝ}
    (hbound : ∀p,|Real.log (Q p*Q (x₀,y₀)/(Q (p.1,y₀)*Q (x₀,p.2)))|≤C) :
    |Real.log (((∫p,Q p ∂μ.prod ν)*Q (x₀,y₀))/
      ((∫x,Q (x,y₀) ∂μ)*(∫y,Q (x₀,y) ∂ν)))|≤C := by
  let A : C(X,ℝ) := ⟨fun x => Q (x,y₀),Q.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let B : C(Y,ℝ) := ⟨fun y => Q (x₀,y),Q.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hA : ∀x,0<A x := fun x => hQ (x,y₀)
  have hB : ∀y,0<B y := fun y => hQ (x₀,y)
  have := isProbabilityMeasure_normalizedLaw μ A hA
  have := isProbabilityMeasure_normalizedLaw ν B hB
  have he := normalizer_crossRatio_eq_integral μ ν Q hQ x₀ y₀
  dsimp only [ContinuousMap.coe_mk] at he
  rw [he]
  let P := (normalizedLaw μ A).prod (normalizedLaw ν B)
  have hc : Continuous (fun p : X × Y => Q p*Q (x₀,y₀)/(A p.1*B p.2)) := by
    exact (Q.continuous.mul continuous_const).div
      ((A.continuous.comp continuous_fst).mul (B.continuous.comp continuous_snd))
      (fun p => (mul_pos (hA p.1) (hB p.2)).ne')
  exact Mettapedia.ProbabilityTheory.ConditionalMoments.abs_log_integral_le P (IntegralKernel.integrable_continuous_fun P hc)
    (ae_of_all _ (fun p => div_pos (mul_pos (hQ p) (hQ (x₀,y₀))) (mul_pos (hA p.1) (hB p.2))))
    (ae_of_all _ hbound)

end NormalizerRatios

section Elimination

variable {B I : Type*} [TopologicalSpace B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  [TopologicalSpace I] [CompactSpace I] [MeasurableSpace I]
  [BorelSpace I] [SecondCountableTopology I]
  (μ : Measure B) (ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Exact boundary weight after integrating all interior variables. -/
def marginal (W : C(B × I, ℝ)) : C(B, ℝ) := ProductMeasure.partialIntegral ν W

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology I] in
theorem marginal_pos (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p) (b : B) :
    0 < marginal ν W b :=
  partition_pos ν (W.curry b) (fun i => hW (b, i))

/-- Conditional expectation of an observable at fixed boundary data. -/
def project (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p) (F : C(B × I, ℝ)) : C(B, ℝ) :=
  ⟨fun b => marginal ν (W * F) b / marginal ν W b,
    (marginal ν (W * F)).continuous.div (marginal ν W).continuous
      (fun b => (marginal_pos ν W hW b).ne')⟩

/-- Actual normalized interior integration, linear in the transported mark. -/
def projectLinear (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p) :
    C(B × I, ℝ) →ₗ[ℝ] C(B, ℝ) where
  toFun := project ν W hW
  map_add' F G := by
    ext b
    exact expectation_add ν (W.curry b) (F.curry b) (G.curry b)
  map_smul' c F := by
    ext b
    exact expectation_const_mul ν (W.curry b) (F.curry b) c

/-- View a boundary observable as an observable of the full block. -/
def lift (F : C(B, ℝ)) : C(B × I, ℝ) := ⟨fun p => F p.1, by fun_prop⟩

/-- The connected correlation left inside the eliminated fiber. -/
def fiberCovariance (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (F G : C(B × I, ℝ)) : C(B, ℝ) :=
  project ν W hW (F * G) - project ν W hW F * project ν W hW G

/-- The conditional third cumulant remains a continuous boundary mark. -/
def fiberThirdCumulant (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (F G H : C(B × I, ℝ)) : C(B, ℝ) :=
  thirdMoment (project ν W hW) F G H

/-- The exact conditional fourth cumulant, under the generated fiber law. -/
def fiberFourthCumulant (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (F G H K : C(B × I, ℝ)) : C(B, ℝ) :=
  fourthMoment (project ν W hW) F G H K

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology I] in
/-- A projected observable is the normalized expectation in its actual fiber. -/
theorem project_apply (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (F : C(B × I, ℝ)) (b : B) :
    project ν W hW F b = expectation ν (W.curry b) (F.curry b) := rfl

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology I] in
theorem abs_project_le (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (F : C(B × I, ℝ)) {C : ℝ} (hF : ∀ p, |F p| ≤ C) (b : B) :
    |project ν W hW F b| ≤ C := by
  rw [project_apply]
  exact abs_expectation_le ν (W.curry b) (F.curry b)
    (fun i => hW (b, i)) (fun i => hF (b, i))

theorem integral_marginal (W : C(B × I, ℝ)) :
    (∫ b, marginal ν W b ∂μ) = ∫ p, W p ∂μ.prod ν :=
  (integral_prod _ (IntegralKernel.integrable_continuous_fun (μ.prod ν) W.continuous)).symm

/-- Every actual normalized integration fixes constant marks. -/
@[simp] theorem project_one (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p) :
    project ν W hW (1 : C(B × I, ℝ)) = 1 := by
  ext b
  exact expectation_one ν (W.curry b) (fun i ↦ hW (b, i))

/-- The uniform norm contraction factor of raw mark transport cannot be
strictly smaller than one: the constant observable already saturates it.
An RG contraction therefore needs a suitable centered or extracted sector. -/
theorem one_le_project_uniform_bound (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (b : B) {q : ℝ}
    (hq : ∀ F : C(B × I, ℝ), (∀ p, |F p| ≤ 1) → |project ν W hW F b| ≤ q) :
    1 ≤ q := by
  have h := hq 1 (fun _ ↦ by simp)
  simpa only [project_one, ContinuousMap.one_apply, abs_one] using h

/-- Exact one-observable transport. -/
theorem expectation_project (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (F : C(B × I, ℝ)) :
    expectation μ (marginal ν W) (project ν W hW F) = expectation (μ.prod ν) W F := by
  unfold expectation
  rw [integral_marginal]
  have hn : (∫ b, marginal ν W b * project ν W hW F b ∂μ) =
      ∫ b, marginal ν (W * F) b ∂μ := by
    apply integral_congr_ae
    exact ae_of_all μ (fun b => by
      change marginal ν W b * (marginal ν (W * F) b / marginal ν W b) = _
      field_simp [(marginal_pos ν W hW b).ne'])
  rw [hn, integral_marginal]
  rfl

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology I] in
lemma project_sq_le (W : C(B × I,ℝ)) (hW : ∀p,0<W p) (F : C(B × I,ℝ)) (b : B) :
    (project ν W hW F b)^2≤project ν W hW (F^2) b := by
  have h := covariance_self_nonneg ν (W.curry b) (F.curry b) (fun i => hW (b,i))
  change 0≤project ν W hW (F*F) b-project ν W hW F b*project ν W hW F b at h
  simpa only [pow_two] using sub_nonneg.mp h
/-- Jensen's inequality under the actual generated boundary weight. -/
lemma expectation_project_sq_le (W : C(B × I,ℝ)) (hW : ∀p,0<W p) (F : C(B × I,ℝ)) :
    expectation μ (marginal ν W) ((project ν W hW F)^2)≤expectation (μ.prod ν) W (F^2) := by
  rw [←expectation_project μ ν W hW (F^2)]
  exact expectation_mono μ _ _ _ (marginal_pos ν W hW) (project_sq_le ν W hW F)

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology I] in
theorem project_lift (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p) (F : C(B, ℝ)) :
    project ν W hW (lift F) = F := by
  ext b
  change (∫ i, W (b, i) * F b ∂ν) / (∫ i, W (b, i) ∂ν) = F b
  rw [integral_mul_const]
  exact mul_div_cancel_left₀ _ (marginal_pos ν W hW b).ne'

/-- The boundary marginal reproduces every continuous boundary expectation. -/
theorem expectation_boundary (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p) (F : C(B, ℝ)) :
    expectation (μ.prod ν) W (lift F) = expectation μ (marginal ν W) F := by
  rw [← expectation_project μ ν W hW, project_lift]

/-- Exact two-observable transport: the conditional covariance cannot be dropped. -/
theorem covariance_decomposition (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (F G : C(B × I, ℝ)) :
    covariance (μ.prod ν) W F G =
      covariance μ (marginal ν W) (project ν W hW F) (project ν W hW G) +
        expectation μ (marginal ν W) (fiberCovariance ν W hW F G) := by
  rw [fiberCovariance, expectation_sub]
  simp only [covariance, expectation_project]
  ring

/-- A bound on the actual fiber covariance controls the correlation-transport error. -/
theorem covariance_transport_error_le (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (F G : C(B × I, ℝ)) {ε : ℝ}
    (hε : ∀ b, |fiberCovariance ν W hW F G b| ≤ ε) :
    |covariance (μ.prod ν) W F G -
      covariance μ (marginal ν W) (project ν W hW F) (project ν W hW G)| ≤ ε := by
  rw [covariance_decomposition μ ν W hW, add_sub_cancel_left]
  exact abs_expectation_le μ _ _ (marginal_pos ν W hW) hε

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology I] in
/-- A surrounding boundary weight passes through exact interior integration. -/
theorem marginal_mul_lift (W : C(B × I, ℝ)) (H : C(B, ℝ)) :
    marginal ν (W * lift H) = marginal ν W * H := by
  ext b
  exact integral_mul_const (H b) (fun i => W (b, i))

/-- The replacement by the boundary weight is valid in every positive exterior
context, with the normalization belonging to that same context. -/
theorem expectation_boundary_context (W : C(B × I, ℝ)) (hW : ∀ p, 0 < W p)
    (H F : C(B, ℝ)) (hH : ∀ b, 0 < H b) :
    expectation (μ.prod ν) (W * lift H) (lift F) =
      expectation μ (marginal ν W * H) F := by
  rw [expectation_boundary μ ν _ (fun p => mul_pos (hW p) (hH p.1)), marginal_mul_lift]

end Elimination

section Composition

variable {B I J : Type*}
  [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B]
  [TopologicalSpace I] [CompactSpace I] [MeasurableSpace I] [BorelSpace I]
  [SecondCountableTopology I]
  [TopologicalSpace J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
  [SecondCountableTopology J]
  (μ : Measure B) (ν : Measure I) (ρ : Measure J)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- Both inner variables are eliminated together, with the same configuration
as in staged elimination. -/
def reassociate (F : C((B × I) × J, ℝ)) : C(B × (I × J), ℝ) :=
  ⟨fun p => F ((p.1, p.2.1), p.2.2), by fun_prop⟩

omit [MeasurableSpace B] [BorelSpace B] in
/-- Weighted gluing is associative: no intermediate boundary variable is reset. -/
theorem marginal_staged (W : C((B × I) × J, ℝ)) :
    marginal ν (marginal ρ W) = marginal (ν.prod ρ) (reassociate W) := by
  ext b
  exact (integral_prod _ (IntegralKernel.integrable_continuous_fun (ν.prod ρ)
    (show Continuous (fun p : I × J => W ((b, p.1), p.2)) by fun_prop))).symm

/-- The first conditional-covariance remainder is itself transported through
the next block elimination. The second remainder is added, not substituted. -/
theorem covariance_two_stage (W : C((B × I) × J, ℝ)) (hW : ∀ p, 0 < W p)
    (F G : C((B × I) × J, ℝ)) :
    covariance ((μ.prod ν).prod ρ) W F G =
      covariance μ (marginal ν (marginal ρ W))
        (project ν (marginal ρ W) (marginal_pos ρ W hW) (project ρ W hW F))
        (project ν (marginal ρ W) (marginal_pos ρ W hW) (project ρ W hW G)) +
      expectation μ (marginal ν (marginal ρ W))
        (fiberCovariance ν (marginal ρ W) (marginal_pos ρ W hW)
            (project ρ W hW F) (project ρ W hW G) +
          project ν (marginal ρ W) (marginal_pos ρ W hW) (fiberCovariance ρ W hW F G)) := by
  rw [expectation_add, expectation_project,
    covariance_decomposition (μ.prod ν) ρ W hW,
    covariance_decomposition μ ν (marginal ρ W) (marginal_pos ρ W hW)]
  ring

/-- Two stages consume the sum of their actual conditional-covariance bounds. -/
theorem covariance_two_stage_error_le (W : C((B × I) × J, ℝ)) (hW : ∀ p, 0 < W p)
    (F G : C((B × I) × J, ℝ)) {ε₁ ε₂ : ℝ}
    (h₁ : ∀ bi, |fiberCovariance ρ W hW F G bi| ≤ ε₁)
    (h₂ : ∀ b, |fiberCovariance ν (marginal ρ W) (marginal_pos ρ W hW)
      (project ρ W hW F) (project ρ W hW G) b| ≤ ε₂) :
    |covariance ((μ.prod ν).prod ρ) W F G -
      covariance μ (marginal ν (marginal ρ W))
        (project ν (marginal ρ W) (marginal_pos ρ W hW) (project ρ W hW F))
        (project ν (marginal ρ W) (marginal_pos ρ W hW) (project ρ W hW G))| ≤ ε₁ + ε₂ := by
  rw [covariance_two_stage μ ν ρ W hW, add_sub_cancel_left]
  apply abs_expectation_le μ _ _ (marginal_pos ν _ (marginal_pos ρ W hW))
  intro b
  exact (abs_add_le _ _).trans (by
    have hp := abs_project_le ν (marginal ρ W) (marginal_pos ρ W hW)
      (fiberCovariance ρ W hW F G) h₁ b
    have hq := h₂ b
    change |fiberCovariance ν (marginal ρ W) (marginal_pos ρ W hW)
      (project ρ W hW F) (project ρ W hW G) b| +
      |project ν (marginal ρ W) (marginal_pos ρ W hW) (fiberCovariance ρ W hW F G) b| ≤ _
    linarith)

end Composition

namespace KernelRoute

open Mettapedia.GSLT.Ultrainfinite

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- A weighted step carries the complete continuous kernel at its two ends. -/
abbrev Step (_ _ : Unit) := C(X × X, ℝ)

/-- Numerical semantics for the existing GSLT route type. Each intermediate
state is integrated with its weight; mere existence of a state does not suffice. -/
def action {a b : Unit} : Route (Step (X := X)) a b → C(X, ℝ) → C(X, ℝ)
  | .refl _, F => F
  | .cons K rest, F => IntegralKernel.continuousOperator μ K (action rest F)

/-- GSLT route concatenation is interpreted by composition of weighted integral
operators, including every intermediate integration. -/
theorem action_append {a b c : Unit} (r : Route (Step (X := X)) a b)
    (s : Route (Step (X := X)) b c) (F : C(X, ℝ)) :
    action μ (r.append s) F = action μ r (action μ s F) := by
  induction r with
  | refl => rfl
  | cons K rest ih =>
    change IntegralKernel.continuousOperator μ K (action μ (rest.append s) F) = _
    rw [ih]
    rfl

theorem action_singleton (K : C(X × X, ℝ)) (F : C(X, ℝ)) (x : X) :
    action μ (a := ()) (.cons K (.refl ())) F x = ∫ y, K (x, y) * F y ∂μ :=
  IntegralKernel.continuousOperator_apply μ K F x

end KernelRoute

namespace Rectangle

open StrongCouplingTwist (holonomy)

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Six outer links of a two-plaquette rectangle. The remaining link is the
vertical seam: it appears positively in the left plaquette and negatively in
the right plaquette. With horizontal links oriented right and vertical links
oriented up, the lower outer links are `0, 3`, the upper outer links `1, 5`,
and the left and right vertical outer links are `2, 4`. -/
abbrev Boundary (E : Type*) := Fin 6 → E

def leftPlaquette (p : Boundary E × E) : Fin 4 → E := ![p.1 0, p.2, p.1 1, p.1 2]

def rightPlaquette (p : Boundary E × E) : Fin 4 → E := ![p.1 3, p.1 4, p.1 5, p.2]

/-- The genuine Wilson density of the two oriented plaquettes. -/
def density (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ) : C(Boundary E × E, ℝ) :=
  ⟨fun p => Real.exp (-β * ψ (holonomy (leftPlaquette p))) *
      Real.exp (-β * ψ (holonomy (rightPlaquette p))), by
    change Continuous (fun p : Boundary E × E =>
      Real.exp (-β * ψ (p.1 0 * p.2 * (p.1 1)⁻¹ * (p.1 2)⁻¹)) *
      Real.exp (-β * ψ (p.1 3 * p.1 4 * (p.1 5)⁻¹ * p.2⁻¹)))
    fun_prop⟩

omit [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
theorem density_pos (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ) (p : Boundary E × E) :
    0 < density ψ hψ β p := mul_pos (Real.exp_pos _) (Real.exp_pos _)

variable (ν₀ : Measure E) [IsProbabilityMeasure ν₀]

/-- Boundary expectation preservation for the two-plaquette Wilson complex,
with arbitrary continuous exterior boundary weight. -/
theorem boundary_expectation (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (H F : C(Boundary E, ℝ)) (hH : ∀ b, 0 < H b) :
    expectation ((Measure.pi fun _ : Fin 6 => ν₀).prod ν₀)
      (density ψ hψ β * lift H) (lift F) =
      expectation (Measure.pi fun _ : Fin 6 => ν₀) (marginal ν₀ (density ψ hψ β) * H) F :=
  expectation_boundary_context _ _ _ (density_pos ψ hψ β) H F hH

/-- Correlation transport on the same Wilson complex and the same product law. -/
theorem correlation (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (F G : C(Boundary E × E, ℝ)) :
    covariance ((Measure.pi fun _ : Fin 6 => ν₀).prod ν₀) (density ψ hψ β) F G =
      covariance (Measure.pi fun _ : Fin 6 => ν₀) (marginal ν₀ (density ψ hψ β))
        (project ν₀ _ (density_pos ψ hψ β) F) (project ν₀ _ (density_pos ψ hψ β) G) +
      expectation (Measure.pi fun _ : Fin 6 => ν₀) (marginal ν₀ (density ψ hψ β))
        (fiberCovariance ν₀ _ (density_pos ψ hψ β) F G) :=
  covariance_decomposition _ _ _ (density_pos ψ hψ β) F G

end Rectangle

/-! ## Exact Haar coordinates for ordered link pairs -/

namespace PairedLinks

variable {X I J E : Type*} [MeasurableSpace E]

/-- Reindex two link families and the unused edges without changing their order. -/
def reassembly (e : ((I ⊕ I) ⊕ J) ≃ X) :
    (((I → E) × (I → E)) × (J → E)) ≃ᵐ (X → E) :=
  (((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I ↦ E)).symm.prodCongr
    (MeasurableEquiv.refl (J → E))).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : (I ⊕ I) ⊕ J ↦ E)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : X ↦ E) e)

@[simp] theorem reassembly_first (e : ((I ⊕ I) ⊕ J) ≃ X)
    (p : ((I → E) × (I → E)) × (J → E)) (i : I) :
    reassembly e p (e (.inl (.inl i))) = p.1.1 i := by
  simp only [reassembly, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[simp] theorem reassembly_second (e : ((I ⊕ I) ⊕ J) ≃ X)
    (p : ((I → E) × (I → E)) × (J → E)) (i : I) :
    reassembly e p (e (.inl (.inr i))) = p.1.2 i := by
  simp only [reassembly, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[simp] theorem reassembly_unused (e : ((I ⊕ I) ⊕ J) ≃ X)
    (p : ((I → E) × (I → E)) × (J → E)) (j : J) :
    reassembly e p (e (.inr j)) = p.2 j := by
  simp only [reassembly, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

section Group
variable [Group E] [MeasurableMul₂ E] [MeasurableInv E]

/-- Reconstruct fine links from the coarse product, the first link of each
pair, and all unused edges. The second link is exactly `a⁻¹ * c`. -/
def chart (e : ((I ⊕ I) ⊕ J) ≃ X) :
    ((I → E) × ((I → E) × (J → E))) ≃ᵐ (X → E) :=
  ((MeasurableEquiv.prodAssoc : ((I → E) × (I → E)) × (J → E) ≃ᵐ _).symm.trans
    (((MeasurableEquiv.prodComm : (I → E) × (I → E) ≃ᵐ _).trans
      (MeasurableEquiv.shearMulRight (I → E)).symm).prodCongr
      (MeasurableEquiv.refl (J → E)))).trans (reassembly e)

@[simp] theorem chart_first (e : ((I ⊕ I) ⊕ J) ≃ X)
    (p : (I → E) × ((I → E) × (J → E))) (i : I) :
    chart e p (e (.inl (.inl i))) = p.2.1 i := by
  simp only [chart, MeasurableEquiv.trans_apply, reassembly_first]
  rfl

@[simp] theorem chart_second (e : ((I ⊕ I) ⊕ J) ≃ X)
    (p : (I → E) × ((I → E) × (J → E))) (i : I) :
    chart e p (e (.inl (.inr i))) = (p.2.1 i)⁻¹ * p.1 i := by
  simp only [chart, MeasurableEquiv.trans_apply, reassembly_second]
  rfl

@[simp] theorem chart_unused (e : ((I ⊕ I) ⊕ J) ≃ X)
    (p : (I → E) × ((I → E) × (J → E))) (j : J) :
    chart e p (e (.inr j)) = p.2.2 j := by
  simp only [chart, MeasurableEquiv.trans_apply, reassembly_unused]
  rfl

/-- Ordered multiplication recovers the requested coarse field exactly. -/
def block (e : ((I ⊕ I) ⊕ J) ≃ X) (U : X → E) : I → E :=
  fun i ↦ U (e (.inl (.inl i))) * U (e (.inl (.inr i)))

@[simp] theorem block_chart (e : ((I ⊕ I) ⊕ J) ≃ X)
    (p : (I → E) × ((I → E) × (J → E))) : block e (chart e p) = p.1 := by
  funext i
  simp [block]

variable [Fintype X] [Fintype I] [Fintype J]

omit [Group E] [MeasurableMul₂ E] [MeasurableInv E] in
/-- Reindexing preserves the independent reference laws. -/
theorem measurePreserving_reassembly (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) :
    MeasurePreserving (reassembly (E := E) e)
      (((Measure.pi fun _ : I ↦ ν).prod (Measure.pi fun _ : I ↦ ν)).prod
        (Measure.pi fun _ : J ↦ ν)) (Measure.pi fun _ : X ↦ ν) := by
  exact (measurePreserving_piCongrLeft (fun _ : X ↦ ν) e).comp
    ((measurePreserving_sumPiEquivProdPi_symm (fun _ : (I ⊕ I) ⊕ J ↦ ν)).comp
      ((measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ I ↦ ν)).prod
        (MeasurePreserving.id (Measure.pi fun _ : J ↦ ν))))

/-- The coarse product and all fluctuation coordinates are independent Haar
variables before inserting the full interaction density. -/
theorem measurePreserving_chart (ν : Measure E) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (e : ((I ⊕ I) ⊕ J) ≃ X) :
    MeasurePreserving (chart (E := E) e)
      ((Measure.pi fun _ : I ↦ ν).prod ((Measure.pi fun _ : I ↦ ν).prod
        (Measure.pi fun _ : J ↦ ν))) (Measure.pi fun _ : X ↦ ν) := by
  exact (measurePreserving_reassembly ν e).comp
    (((measurePreserving_prod_inv_mul_swap (Measure.pi fun _ : I ↦ ν)
      (Measure.pi fun _ : I ↦ ν)).prod
      (MeasurePreserving.id (Measure.pi fun _ : J ↦ ν))).comp
      (measurePreserving_prodAssoc (Measure.pi fun _ : I ↦ ν)
        (Measure.pi fun _ : I ↦ ν) (Measure.pi fun _ : J ↦ ν)).symm)

/-- Multiplication of independent pairs pushes product Haar to product Haar. -/
theorem measurePreserving_block (ν : Measure E) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (e : ((I ⊕ I) ⊕ J) ≃ X) :
    MeasurePreserving (block (E := E) e) (Measure.pi fun _ : X ↦ ν)
      (Measure.pi fun _ : I ↦ ν) := by
  have hb : block (E := E) e = fun U ↦ ((chart (E := E) e).symm U).1 := by
    funext U
    rw [← block_chart e ((chart e).symm U), (chart e).apply_symm_apply]
  rw [hb]
  exact measurePreserving_fst.comp (measurePreserving_chart ν e).symm

section Continuous
variable [TopologicalSpace E] [IsTopologicalGroup E]

omit [Fintype X] [Fintype I] [Fintype J] in
@[fun_prop] theorem continuous_chart (e : ((I ⊕ I) ⊕ J) ≃ X) :
    Continuous (chart (E := E) e) := by
  apply continuous_pi
  intro x
  obtain ⟨s, rfl⟩ := e.surjective x
  rcases s with (i | i) | j
  · simp only [chart_first]
    fun_prop
  · simp only [chart_second]
    fun_prop
  · simp only [chart_unused]
    fun_prop

omit [MeasurableSpace E] [MeasurableMul₂ E] [MeasurableInv E]
    [Fintype X] [Fintype I] [Fintype J] in
@[fun_prop] theorem continuous_block (e : ((I ⊕ I) ⊕ J) ≃ X) :
    Continuous (block (E := E) e) := by
  apply continuous_pi
  intro i
  exact (continuous_apply _).mul (continuous_apply _)

def chartMap (e : ((I ⊕ I) ⊕ J) ≃ X) :
    C((I → E) × ((I → E) × (J → E)), X → E) := ⟨chart e, continuous_chart e⟩

def blockMap (e : ((I ⊕ I) ⊕ J) ≃ X) : C(X → E, I → E) :=
  ⟨block e, continuous_block e⟩

variable [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Exact generated coarse density; every unused and fluctuation link is
integrated, and every original interaction is retained in the integrand. -/
def blockedDensity (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) : C(I → E, ℝ) :=
  marginal ((Measure.pi fun _ : I ↦ ν).prod (Measure.pi fun _ : J ↦ ν))
    (W.comp (chartMap e))

theorem blockedDensity_pos (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U) :
    ∀ c, 0 < blockedDensity ν e W c :=
  marginal_pos _ _ (fun _ ↦ hW _)

/-- The corresponding exact conditional transport of a fine observable. -/
def blockedProject (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(X → E, ℝ)) : C(I → E, ℝ) :=
  project ((Measure.pi fun _ : I ↦ ν).prod (Measure.pi fun _ : J ↦ ν))
    (W.comp (chartMap e)) (fun _ ↦ hW _) (F.comp (chartMap e))

/-- Exact block integration is linear in the observable. -/
def blockedProjectLinear (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U) :
    C(X → E, ℝ) →ₗ[ℝ] C(I → E, ℝ) where
  toFun := blockedProject ν e W hW
  map_add' F G := by
    ext c
    exact expectation_add _ ((W.comp (chartMap e)).curry c)
      ((F.comp (chartMap e)).curry c) ((G.comp (chartMap e)).curry c)
  map_smul' a F := by
    ext c
    exact expectation_const_mul _ ((W.comp (chartMap e)).curry c)
      ((F.comp (chartMap e)).curry c) a

theorem abs_blockedProject_le (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(X → E, ℝ)) {B : ℝ} (hF : ∀ U, |F U| ≤ B) :
    ∀ c, |blockedProject ν e W hW F c| ≤ B :=
  abs_project_le _ _ _ _ (fun _ ↦ hF _)

omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [BorelSpace E] [SecondCountableTopology E] in
theorem integral_chart (ν : Measure E) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (e : ((I ⊕ I) ⊕ J) ≃ X) (F : (X → E) → ℝ) :
    (∫ p, F (chart e p) ∂(Measure.pi fun _ : I ↦ ν).prod
      ((Measure.pi fun _ : I ↦ ν).prod (Measure.pi fun _ : J ↦ ν))) =
      ∫ U, F U ∂Measure.pi (fun _ : X ↦ ν) :=
  (measurePreserving_chart ν e).integral_comp' F

/-- Partition normalization is unchanged by genuine link blocking. -/
theorem integral_blockedDensity (ν : Measure E) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) :
    (∫ c, blockedDensity ν e W c ∂Measure.pi (fun _ : I ↦ ν)) =
      ∫ U, W U ∂Measure.pi (fun _ : X ↦ ν) :=
  (integral_marginal _ _ (W.comp (chartMap e))).trans (integral_chart ν e W)

/-- Fine expectations agree with those under the complete generated coarse
law. Positivity and compactness justify all normalized integrals. -/
theorem expectation_blockedProject (ν : Measure E) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (e : ((I ⊕ I) ⊕ J) ≃ X)
    (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U) (F : C(X → E, ℝ)) :
    expectation (Measure.pi fun _ : I ↦ ν) (blockedDensity ν e W)
      (blockedProject ν e W hW F) = expectation (Measure.pi fun _ : X ↦ ν) W F := by
  rw [blockedDensity, blockedProject, expectation_project]
  unfold expectation
  change (∫ p, (W * F) (chart e p) ∂(Measure.pi fun _ : I ↦ ν).prod
    ((Measure.pi fun _ : I ↦ ν).prod (Measure.pi fun _ : J ↦ ν))) /
      (∫ p, W (chart e p) ∂(Measure.pi fun _ : I ↦ ν).prod
        ((Measure.pi fun _ : I ↦ ν).prod (Measure.pi fun _ : J ↦ ν))) = _
  rw [integral_chart, integral_chart]
  rfl

/-- An observable already expressed in the coarse products is preserved
pointwise, without a projection error or an interaction truncation. -/
theorem blockedProject_lift (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(I → E, ℝ)) :
    blockedProject ν e W hW (F.comp (blockMap e)) = F := by
  have hF : (F.comp (blockMap e)).comp (chartMap e) = lift F := by
    ext p
    exact congrArg F (block_chart e p)
  rw [blockedProject, hF, project_lift]

end Continuous

end Group
end PairedLinks

/-! ## Independent fluctuation coordinates of a paired-link chart -/

namespace PairedLinks
open Finset
open scoped Classical
variable {X I J E : Type*}

def fluctuationIndex (e : ((I ⊕ I) ⊕ J) ≃ X) (x : X) : I ⊕ J :=
  match e.symm x with
  | .inl (.inl i) => .inl i
  | .inl (.inr i) => .inl i
  | .inr j => .inr j

@[simp] theorem fluctuationIndex_first (e : ((I ⊕ I) ⊕ J) ≃ X) (i : I) :
    fluctuationIndex e (e (.inl (.inl i))) = .inl i := by simp [fluctuationIndex]
@[simp] theorem fluctuationIndex_second (e : ((I ⊕ I) ⊕ J) ≃ X) (i : I) :
    fluctuationIndex e (e (.inl (.inr i))) = .inl i := by simp [fluctuationIndex]
@[simp] theorem fluctuationIndex_unused (e : ((I ⊕ I) ⊕ J) ≃ X) (j : J) :
    fluctuationIndex e (e (.inr j)) = .inr j := by simp [fluctuationIndex]

def fluctuationRepresentative (e : ((I ⊕ I) ⊕ J) ≃ X) : I ⊕ J → X
  | .inl i => e (.inl (.inl i))
  | .inr j => e (.inr j)

@[simp] theorem fluctuationIndex_representative (e : ((I ⊕ I) ⊕ J) ≃ X) (y : I ⊕ J) :
    fluctuationIndex e (fluctuationRepresentative e y) = y := by cases y <;> simp [fluctuationRepresentative]

theorem fluctuationRepresentative_injective (e : ((I ⊕ I) ⊕ J) ≃ X) :
    Function.Injective (fluctuationRepresentative e) :=
  Function.LeftInverse.injective (fluctuationIndex_representative e)

def fluctuationSupport (e : ((I ⊕ I) ⊕ J) ≃ X) (S : Finset X) : Finset (I ⊕ J) :=
  S.image (fluctuationIndex e)

theorem card_fluctuationSupport_le (e : ((I ⊕ I) ⊕ J) ≃ X) (S : Finset X) :
    (fluctuationSupport e S).card ≤ S.card := card_image_le

theorem fluctuationSupport_nonempty (e : ((I ⊕ I) ⊕ J) ≃ X) {S : Finset X}
    (hS : S.Nonempty) : (fluctuationSupport e S).Nonempty := hS.image _

@[simp] theorem mem_fluctuationSupport_inl (e : ((I ⊕ I) ⊕ J) ≃ X) (S : Finset X) (i : I) :
    .inl i ∈ fluctuationSupport e S ↔ e (.inl (.inl i)) ∈ S ∨ e (.inl (.inr i)) ∈ S := by
  constructor
  · intro h
    obtain ⟨x, hx, hi⟩ := mem_image.mp h
    obtain ⟨s, rfl⟩ := e.surjective x
    rcases s with (j | j) | k
    · simp only [fluctuationIndex_first, Sum.inl.injEq] at hi
      subst j
      exact Or.inl hx
    · simp only [fluctuationIndex_second, Sum.inl.injEq] at hi
      subst j
      exact Or.inr hx
    · simp only [fluctuationIndex_unused, Sum.inr_ne_inl] at hi
  · intro h
    rcases h with h | h
    · exact mem_image.mpr ⟨_, h, fluctuationIndex_first e i⟩
    · exact mem_image.mpr ⟨_, h, fluctuationIndex_second e i⟩

@[simp] theorem mem_fluctuationSupport_inr (e : ((I ⊕ I) ⊕ J) ≃ X) (S : Finset X) (j : J) :
    .inr j ∈ fluctuationSupport e S ↔ e (.inr j) ∈ S := by
  constructor
  · intro h
    obtain ⟨x, hx, hj⟩ := mem_image.mp h
    obtain ⟨s, rfl⟩ := e.surjective x
    rcases s with (i | i) | k
    · simp only [fluctuationIndex_first, Sum.inl_ne_inr] at hj
    · simp only [fluctuationIndex_second, Sum.inl_ne_inr] at hj
    · simp only [fluctuationIndex_unused, Sum.inr.injEq] at hj
      subst k
      exact hx
  · intro h
    exact mem_image.mpr ⟨_, h, fluctuationIndex_unused e j⟩

section Incidence
variable {Pl : Type*} [Fintype Pl] [DecidableEq X] [DecidableEq I] [DecidableEq J]

theorem card_incident_fluctuationSupport_le (e : ((I ⊕ I) ⊕ J) ≃ X)
    (supp : Pl → Finset X) {D : ℕ}
    (hD : ∀ x, ((univ : Finset Pl).filter (fun p ↦ x ∈ supp p)).card ≤ D)
    (y : I ⊕ J) :
    ((univ : Finset Pl).filter (fun p ↦ y ∈ fluctuationSupport e (supp p))).card ≤ 2*D := by
  rcases y with i | j
  · have he : (univ.filter (fun p : Pl ↦ Sum.inl i ∈ fluctuationSupport e (supp p))) =
        (univ.filter (fun p : Pl ↦ e (.inl (.inl i)) ∈ supp p)) ∪
        (univ.filter (fun p : Pl ↦ e (.inl (.inr i)) ∈ supp p)) := by
      ext p
      simp
    rw [he]
    have h := card_union_le
      (univ.filter (fun p : Pl ↦ e (.inl (.inl i)) ∈ supp p))
      (univ.filter (fun p : Pl ↦ e (.inl (.inr i)) ∈ supp p))
    have h0 := hD (e (.inl (.inl i)))
    have h1 := hD (e (.inl (.inr i)))
    omega
  · simp only [mem_fluctuationSupport_inr]
    exact (hD (e (.inr j))).trans (by omega)

/-- A fluctuation coordinate touches at most the two fine halves, so its
weighted incidence budget is at most twice the fine-site budget. -/
theorem sum_incident_fluctuationSupport_le (e : ((I ⊕ I) ⊕ J) ≃ X)
    (supp : Pl → Finset X) {f : Pl → ℝ} (hf : ∀ p, 0 ≤ f p)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ∑ p ∈ univ.filter (fun p ↦ x ∈ supp p), f p ≤ B) (y : I ⊕ J) :
    ∑ p ∈ univ.filter (fun p ↦ y ∈ fluctuationSupport e (supp p)), f p ≤ 2*B := by
  cases y with
  | inl i =>
    have h0 := h (e (.inl (.inl i)))
    have h1 := h (e (.inl (.inr i)))
    simp only [sum_filter] at h0 h1
    simp only [sum_filter, mem_fluctuationSupport_inl]
    calc
      _ ≤ ∑ p : Pl, ((if e (.inl (.inl i)) ∈ supp p then f p else 0) +
          (if e (.inl (.inr i)) ∈ supp p then f p else 0)) := by
        apply sum_le_sum
        intro p hp
        by_cases h0 : e (.inl (.inl i)) ∈ supp p <;>
          by_cases h1 : e (.inl (.inr i)) ∈ supp p <;> simp [h0, h1, hf p]
      _ ≤ _ := by rw [sum_add_distrib]; linarith
  | inr j =>
    simp only [mem_fluctuationSupport_inr]
    exact (h (e (.inr j))).trans (by linarith)


end Incidence

variable [Group E] [MeasurableSpace E] [MeasurableMul₂ E] [MeasurableInv E]

def fluctuationChart (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E) (f : I ⊕ J → E) : X → E :=
  chart e (c, (fun i ↦ f (.inl i), fun j ↦ f (.inr j)))

@[simp] theorem fluctuationChart_first (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E)
    (f : I ⊕ J → E) (i : I) : fluctuationChart e c f (e (.inl (.inl i))) = f (.inl i) :=
  chart_first e _ i
@[simp] theorem fluctuationChart_second (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E)
    (f : I ⊕ J → E) (i : I) : fluctuationChart e c f (e (.inl (.inr i))) = (f (.inl i))⁻¹ * c i :=
  chart_second e _ i
@[simp] theorem fluctuationChart_unused (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E)
    (f : I ⊕ J → E) (j : J) : fluctuationChart e c f (e (.inr j)) = f (.inr j) :=
  chart_unused e _ j

theorem fluctuationChart_agree (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E)
    {S : Finset X} {f g : I ⊕ J → E} (h : ∀ y ∈ fluctuationSupport e S, f y = g y) :
    ∀ x ∈ S, fluctuationChart e c f x = fluctuationChart e c g x := by
  intro x hx
  obtain ⟨s, rfl⟩ := e.surjective x
  rcases s with (i | i) | j
  · simp only [fluctuationChart_first]
    exact h _ ((mem_fluctuationSupport_inl e S i).mpr (Or.inl hx))
  · simp only [fluctuationChart_second]
    rw [h _ ((mem_fluctuationSupport_inl e S i).mpr (Or.inr hx))]
  · simp only [fluctuationChart_unused]
    exact h _ ((mem_fluctuationSupport_inr e S j).mpr hx)

end PairedLinks

namespace PairedLinks
open Finset
open scoped Classical
open Mettapedia.Combinatorics.PolymerGas
variable {X I J E : Type*}

theorem diam_fluctuationSupport_le [PseudoMetricSpace X]
    (e : ((I ⊕ I) ⊕ J) ≃ X) {r : ℝ} (hr : 0 ≤ r)
    (hshift : ∀ x, dist x (fluctuationRepresentative e (fluctuationIndex e x)) ≤ r)
    (S : Finset X) :
    letI : PseudoMetricSpace (I ⊕ J) := PseudoMetricSpace.induced (fluctuationRepresentative e) inferInstance
    polymerDiam (fluctuationSupport e S) ≤ polymerDiam S + 2*r := by
  letI : PseudoMetricSpace (I ⊕ J) := PseudoMetricSpace.induced (fluctuationRepresentative e) inferInstance
  apply Metric.diam_le_of_forall_dist_le (by unfold polymerDiam; positivity)
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  change dist (fluctuationRepresentative e (fluctuationIndex e u))
    (fluctuationRepresentative e (fluctuationIndex e v)) ≤ _
  have h := dist_triangle4 (fluctuationRepresentative e (fluctuationIndex e u)) u v
    (fluctuationRepresentative e (fluctuationIndex e v))
  rw [dist_comm (fluctuationRepresentative e (fluctuationIndex e u)) u] at h
  linarith [hshift u, hshift v, dist_le_polymerDiam hu hv]

/-- Identifying the two halves of a link loses at most twice the displacement
of their chosen representatives in the separation of two nonempty supports. -/
theorem dist_fluctuationSupport_ge [PseudoMetricSpace X]
    (e : ((I ⊕ I) ⊕ J) ≃ X) {r : ℝ}
    (hshift : ∀ x, dist x (fluctuationRepresentative e (fluctuationIndex e x)) ≤ r)
    (S T : Finset X) (hS : S.Nonempty) (hT : T.Nonempty) :
    letI : PseudoMetricSpace (I ⊕ J) := PseudoMetricSpace.induced (fluctuationRepresentative e) inferInstance
    polymerDist S T - 2*r ≤ polymerDist (fluctuationSupport e S) (fluctuationSupport e T) := by
  letI : PseudoMetricSpace (I ⊕ J) := PseudoMetricSpace.induced (fluctuationRepresentative e) inferInstance
  have hSn := fluctuationSupport_nonempty e hS
  have hTn := fluctuationSupport_nonempty e hT
  conv_rhs => rw [polymerDist, dif_pos hTn]
  apply Finset.le_inf'
  intro y hy
  rw [Metric.le_infDist (show ((fluctuationSupport e S : Finset (I ⊕ J)) : Set (I ⊕ J)).Nonempty from hSn)]
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  change polymerDist S T - 2*r ≤
    dist (fluctuationRepresentative e (fluctuationIndex e v))
      (fluctuationRepresentative e (fluctuationIndex e u))
  have hd : polymerDist S T ≤ dist v u :=
    (polymerDist_le_infDist hv).trans (Metric.infDist_le_dist_of_mem hu)
  have ht := dist_triangle4 v (fluctuationRepresentative e (fluctuationIndex e v))
    (fluctuationRepresentative e (fluctuationIndex e u)) u
  rw [dist_comm (fluctuationRepresentative e (fluctuationIndex e u)) u] at ht
  linarith [hshift u, hshift v]

variable [Group E] [MeasurableSpace E] [MeasurableMul₂ E] [MeasurableInv E]
  [TopologicalSpace E] [IsTopologicalGroup E]

@[fun_prop] theorem continuous_fluctuationChart (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E) :
    Continuous (fluctuationChart e c) := by
  apply (continuous_chart e).comp
  fun_prop

variable [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Fintype X] [Fintype I] [Fintype J]

theorem integral_fluctuationChart (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E) (F : C(X → E, ℝ)) :
    (∫ f : I ⊕ J → E, F (fluctuationChart e c f) ∂Measure.pi (fun _ ↦ ν)) =
      blockedDensity ν e F c := by
  let H : C((I → E) × (J → E), ℝ) :=
    ⟨fun f ↦ F (chart e (c,f)), F.continuous.comp
      ((continuous_chart e).comp (continuous_const.prodMk continuous_id))⟩
  have hm := measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J ↦ ν)
  have hi := integral_map_of_stronglyMeasurable (μ := Measure.pi (fun _ : I ⊕ J ↦ ν))
    hm.measurable H.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

/-- A fine observable evaluated in the independent fluctuation coordinates
at fixed retained products. -/
def fluctuationMark (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E)
    (F : C(X → E, ℝ)) : C(I ⊕ J → E, ℝ) :=
  F.comp ⟨fluctuationChart e c, continuous_fluctuationChart e c⟩

theorem fluctuationMark_local (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E)
    (S : Finset X) (F : C(X → E, ℝ))
    (hF : ∀ U V, (∀ x ∈ S, U x = V x) → F U = F V) :
    ∀ f g, (∀ y ∈ fluctuationSupport e S, f y = g y) → fluctuationMark e c F f = fluctuationMark e c F g := by
  intro f g h
  exact hF _ _ (fluctuationChart_agree e c h)

theorem norm_fluctuationMark_le (e : ((I ⊕ I) ⊕ J) ≃ X) (c : I → E)
    (F : C(X → E, ℝ)) : ‖fluctuationMark e c F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg F)).mpr
  intro f
  exact F.norm_coe_le_norm _

/-- The conditional law is the complete fine density composed with the chart,
normalized against product Haar measure on the independent fluctuations. -/
theorem expectation_fluctuationMark (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(X → E, ℝ)) (c : I → E) :
    expectation (Measure.pi fun _ : I ⊕ J => ν) (fluctuationMark e c W) (fluctuationMark e c F) =
      blockedProject ν e W hW F c := by
  unfold expectation
  change (∫ f, (W*F) (fluctuationChart e c f) ∂Measure.pi (fun _ : I ⊕ J => ν)) /
    (∫ f, W (fluctuationChart e c f) ∂Measure.pi (fun _ : I ⊕ J => ν)) = _
  rw [integral_fluctuationChart, integral_fluctuationChart]
  rfl

theorem covariance_fluctuationMark (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F G : C(X → E, ℝ)) (c : I → E) :
    covariance (Measure.pi fun _ : I ⊕ J => ν) (fluctuationMark e c W)
      (fluctuationMark e c F) (fluctuationMark e c G) =
      blockedProject ν e W hW (F*G) c - blockedProject ν e W hW F c * blockedProject ν e W hW G c := by
  have hmul : fluctuationMark e c F * fluctuationMark e c G = fluctuationMark e c (F*G) := rfl
  rw [covariance, hmul, expectation_fluctuationMark, expectation_fluctuationMark,
    expectation_fluctuationMark]

/-- Conditional Cauchy--Schwarz in arithmetic-mean form, with the absolute
value inside the retained-law average. The density is the complete generated
weight, without a supremum over retained fields. -/
theorem averaged_abs_fluctuationCovariance_le_variances (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F G : C(X → E, ℝ)) :
    let P := blockedProject ν e W hW
    let V := blockedDensity ν e W
    expectation (Measure.pi fun _ : I => ν) V |P (F*G) - P F * P G| ≤
      (expectation (Measure.pi fun _ : I => ν) V (P (F*F) - P F * P F) +
        expectation (Measure.pi fun _ : I => ν) V (P (G*G) - P G * P G))/2 := by
  let P := blockedProject ν e W hW
  let V := blockedDensity ν e W
  let H : C(I → E, ℝ) := (1/2 : ℝ) • ((P (F*F) - P F * P F) + (P (G*G) - P G * P G))
  have hp (c : I → E) : |(P (F*G) - P F * P G) c| ≤ H c := by
    have h := abs_covariance_le_variances (Measure.pi fun _ : I ⊕ J => ν)
      (fluctuationMark e c W) (fluctuationMark e c F) (fluctuationMark e c G) (fun f => hW _)
    rw [covariance_fluctuationMark ν e W hW, covariance_fluctuationMark ν e W hW,
      covariance_fluctuationMark ν e W hW] at h
    dsimp only [H, P, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      ContinuousMap.sub_apply, ContinuousMap.mul_apply, smul_eq_mul]
    convert h using 1; ring
  have h := expectation_mono (Measure.pi fun _ : I => ν) V
    |P (F*G) - P F * P G| H (blockedDensity_pos ν e W hW) hp
  change expectation _ V _ ≤ (expectationLinear _ V) ((1/2 : ℝ) • (_+_)) at h
  rw [map_smul, map_add] at h
  change expectation _ V _ ≤ (1/2 : ℝ) * (expectation _ V _ + expectation _ V _) at h
  convert h using 1; dsimp only [P, V]; ring

/-- Pointwise variance under the normalized conditional fluctuation law. -/
theorem fluctuationVariance_nonneg (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(X → E, ℝ)) (c : I → E) :
    0 ≤ (blockedProject ν e W hW (F*F) -
      blockedProject ν e W hW F * blockedProject ν e W hW F) c := by
  rw [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ← covariance_fluctuationMark]
  exact covariance_self_nonneg _ _ _ (fun _ => hW _)


omit [Fintype X] in
/-- Conditional integration is a module map over retained observables. -/
theorem blockedProject_mul_lift (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(X → E, ℝ)) (G : C(I → E, ℝ)) :
    blockedProject ν e W hW (F * G.comp (blockMap e)) = blockedProject ν e W hW F * G := by
  ext c
  have he : ((F * G.comp (blockMap e)).comp (chartMap e)).curry c =
      G c • (F.comp (chartMap e)).curry c := by
    ext f
    change F (chart e (c,f)) * G (block e (chart e (c,f))) = G c * F (chart e (c,f))
    rw [block_chart]
    ring
  change expectation ((Measure.pi fun _ : I => ν).prod (Measure.pi fun _ : J => ν))
    ((W.comp (chartMap e)).curry c) (((F * G.comp (blockMap e)).comp (chartMap e)).curry c) =
      expectation ((Measure.pi fun _ : I => ν).prod (Measure.pi fun _ : J => ν))
        ((W.comp (chartMap e)).curry c) ((F.comp (chartMap e)).curry c) * G c
  rw [he]
  change (expectationLinear _ _) (G c • _) = (expectationLinear _ _) _ * G c
  rw [map_smul]
  exact mul_comm _ _

/-- The discarded part of a mark, centered at its actual retained products. -/
def centeredFluctuation (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(X → E, ℝ)) : C(X → E, ℝ) :=
  F - (blockedProject ν e W hW F).comp (blockMap e)

/-- The discarded increment has zero conditional mean at every retained field. -/
theorem blockedProject_centeredFluctuation (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(X → E, ℝ)) : blockedProject ν e W hW (centeredFluctuation ν e W hW F) = 0 := by
  change blockedProjectLinear ν e W hW (_ - _) = 0
  rw [map_sub]
  change blockedProject ν e W hW F - blockedProject ν e W hW
    ((blockedProject ν e W hW F).comp (blockMap e)) = 0
  rw [blockedProject_lift, sub_self]

/-- The conditional covariance is the conditional product of the centered increments. -/
theorem blockedProject_centeredFluctuation_mul (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F G : C(X → E, ℝ)) :
    blockedProject ν e W hW (centeredFluctuation ν e W hW F * centeredFluctuation ν e W hW G) =
      blockedProject ν e W hW (F*G) - blockedProject ν e W hW F * blockedProject ν e W hW G := by
  let P := blockedProjectLinear ν e W hW
  have hh : (blockedProject ν e W hW F).comp (blockMap e) *
      (blockedProject ν e W hW G).comp (blockMap e) =
      (blockedProject ν e W hW F * blockedProject ν e W hW G).comp (blockMap e) := rfl
  unfold centeredFluctuation
  rw [sub_mul, mul_sub, mul_sub]
  change P ((F*G - F*_) - (_*G - _*_)) = _
  rw [map_sub, map_sub, map_sub]
  change blockedProject ν e W hW (F*G) - blockedProject ν e W hW (F*_) -
    (blockedProject ν e W hW (_*G) - blockedProject ν e W hW (_*_)) = _
  rw [hh, blockedProject_lift, blockedProject_mul_lift,
    mul_comm ((blockedProject ν e W hW F).comp (blockMap e)) G, blockedProject_mul_lift]
  ring

/-- Centered discarded marks are orthogonal to all retained marks under the original law. -/
theorem centeredFluctuation_retained_orthogonal (ν : Measure E) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(X → E, ℝ)) (G : C(I → E, ℝ)) :
    expectation (Measure.pi fun _ : X => ν) W
      (centeredFluctuation ν e W hW F * G.comp (blockMap e)) = 0 := by
  rw [← expectation_blockedProject ν e W hW, blockedProject_mul_lift,
    blockedProject_centeredFluctuation, zero_mul]
  exact map_zero (expectationLinear _ _)


/-- Each averaged discarded covariance is bounded by the variances discarded
at that same step, under that step's generated density. -/
theorem averaged_fluctuationCovariance_le_variances (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F G : C(X → E, ℝ)) :
    let P := blockedProject ν e W hW
    let V := blockedDensity ν e W
    |expectation (Measure.pi fun _ : I => ν) V (P (F*G) - P F * P G)| ≤
      (expectation (Measure.pi fun _ : I => ν) V (P (F*F) - P F * P F) +
        expectation (Measure.pi fun _ : I => ν) V (P (G*G) - P G * P G))/2 := by
  let P := blockedProject ν e W hW
  let V := blockedDensity ν e W
  have h := abs_expectation_le_of_pointwise (Measure.pi fun _ : I => ν) V
    (P (F*G) - P F * P G) |P (F*G) - P F * P G|
    (blockedDensity_pos ν e W hW) (fun _ => le_rfl)
  exact h.trans (averaged_abs_fluctuationCovariance_le_variances ν e W hW F G)

end PairedLinks

namespace PairedLinks
variable {X I J E : Type*} [Fintype X] [Fintype I] [Fintype J]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem blockedDensity_mul_project (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (W : C(X → E, ℝ)) (hW : ∀ U, 0 < W U)
    (F : C(X → E, ℝ)) :
    blockedDensity ν e (W * F) = blockedDensity ν e W * blockedProject ν e W hW F := by
  ext c
  let N := blockedDensity ν e (W * F) c
  let Z := blockedDensity ν e W c
  have hZ : Z ≠ 0 := (blockedDensity_pos ν e W hW c).ne'
  change N = Z * (N / Z)
  exact ((div_mul_cancel₀ N hZ).symm).trans (mul_comm _ _)

end PairedLinks

/-! ## Two successive paired-link fibers

The second fiber is taken under the complete first marginal.  Describing both
sets of independent coordinates together keeps the original marks local; no
locality of their normalized projections is assumed.
-/

namespace PairedLinks
open Finset
open scoped Classical
open Mettapedia.Combinatorics.PolymerGas
variable {X I J K L E : Type*} [Fintype I]

/-- Only the closing half of a pair depends on its retained product. -/
def coarseDependencySupport (e : ((I ⊕ I) ⊕ J) ≃ X) (S : Finset X) : Finset I :=
  univ.filter (fun i => e (.inl (.inr i)) ∈ S)

@[simp] theorem mem_coarseDependencySupport (e : ((I ⊕ I) ⊕ J) ≃ X)
    (S : Finset X) (i : I) : i ∈ coarseDependencySupport e S ↔ e (.inl (.inr i)) ∈ S := by
  simp [coarseDependencySupport]

theorem card_coarseDependencySupport_le (e : ((I ⊕ I) ⊕ J) ≃ X) (S : Finset X) :
    (coarseDependencySupport e S).card ≤ S.card := by
  apply card_le_card_of_injOn (fun i => e (.inl (.inr i)))
  · intro i hi
    exact (mem_coarseDependencySupport e S i).mp hi
  · intro i hi k hk he
    exact Sum.inr.inj (Sum.inl.inj (e.injective he))

def twoFluctuationSupport (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I)
    (S : Finset X) : Finset ((I ⊕ J) ⊕ (K ⊕ L)) :=
  (fluctuationSupport e S).disjSum (fluctuationSupport e' (coarseDependencySupport e S))

@[simp] theorem mem_twoFluctuationSupport_inl (e : ((I ⊕ I) ⊕ J) ≃ X)
    (e' : ((K ⊕ K) ⊕ L) ≃ I) (S : Finset X) (y : I ⊕ J) :
    Sum.inl y ∈ twoFluctuationSupport e e' S ↔ y ∈ fluctuationSupport e S := by
  simp [twoFluctuationSupport]

@[simp] theorem mem_twoFluctuationSupport_inr (e : ((I ⊕ I) ⊕ J) ≃ X)
    (e' : ((K ⊕ K) ⊕ L) ≃ I) (S : Finset X) (y : K ⊕ L) :
    Sum.inr y ∈ twoFluctuationSupport e e' S ↔
      y ∈ fluctuationSupport e' (coarseDependencySupport e S) := by
  simp [twoFluctuationSupport]

theorem twoFluctuationSupport_nonempty (e : ((I ⊕ I) ⊕ J) ≃ X)
    (e' : ((K ⊕ K) ⊕ L) ≃ I) {S : Finset X} (hS : S.Nonempty) :
    (twoFluctuationSupport e e' S).Nonempty := by
  obtain ⟨y, hy⟩ := fluctuationSupport_nonempty e hS
  exact ⟨.inl y, (mem_twoFluctuationSupport_inl e e' S y).mpr hy⟩

theorem card_twoFluctuationSupport_le (e : ((I ⊕ I) ⊕ J) ≃ X)
    (e' : ((K ⊕ K) ⊕ L) ≃ I) (S : Finset X) :
    (twoFluctuationSupport e e' S).card ≤ 2*S.card := by
  rw [twoFluctuationSupport, card_disjSum]
  have h₁ := card_fluctuationSupport_le e S
  have h₂ := card_fluctuationSupport_le e' (coarseDependencySupport e S)
  have h₃ := card_coarseDependencySupport_le e S
  omega

theorem card_incident_twoFluctuationSupport_le {Pl : Type*} [Fintype Pl]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I)
    (supp : Pl → Finset X) {D : ℕ}
    (hD : ∀ x, (univ.filter (fun p => x ∈ supp p)).card ≤ D)
    (y : (I ⊕ J) ⊕ (K ⊕ L)) :
    (univ.filter (fun p => y ∈ twoFluctuationSupport e e' (supp p))).card ≤ 2*D := by
  cases y with
  | inl y =>
    simp only [mem_twoFluctuationSupport_inl]
    exact card_incident_fluctuationSupport_le e supp hD y
  | inr y =>
    simp only [mem_twoFluctuationSupport_inr]
    apply card_incident_fluctuationSupport_le e' (fun p => coarseDependencySupport e (supp p))
    intro i
    simpa only [mem_coarseDependencySupport] using hD (e (.inl (.inr i)))

def twoFluctuationRepresentative (e : ((I ⊕ I) ⊕ J) ≃ X)
    (e' : ((K ⊕ K) ⊕ L) ≃ I) : (I ⊕ J) ⊕ (K ⊕ L) → X
  | .inl y => fluctuationRepresentative e y
  | .inr y => e (.inl (.inl (fluctuationRepresentative e' y)))

theorem twoFluctuationSupport_near [PseudoMetricSpace X]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I) {r : ℝ}
    (h₁ : ∀ x, dist x (fluctuationRepresentative e (fluctuationIndex e x)) ≤ r)
    (h₂ : ∀ i, dist (e (.inl (.inr i)))
      (e (.inl (.inl (fluctuationRepresentative e' (fluctuationIndex e' i))))) ≤ r)
    (S : Finset X) {y : (I ⊕ J) ⊕ (K ⊕ L)} (hy : y ∈ twoFluctuationSupport e e' S) :
    ∃ x ∈ S, dist x (twoFluctuationRepresentative e e' y) ≤ r := by
  cases y with
  | inl y =>
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ((mem_twoFluctuationSupport_inl e e' S y).mp hy)
    exact ⟨x, hx, h₁ x⟩
  | inr y =>
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ((mem_twoFluctuationSupport_inr e e' S y).mp hy)
    exact ⟨e (.inl (.inr i)), (mem_coarseDependencySupport e S i).mp hi, h₂ i⟩

theorem diam_twoFluctuationSupport_le [PseudoMetricSpace X]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I) {r : ℝ} (hr : 0 ≤ r)
    (h₁ : ∀ x, dist x (fluctuationRepresentative e (fluctuationIndex e x)) ≤ r)
    (h₂ : ∀ i, dist (e (.inl (.inr i)))
      (e (.inl (.inl (fluctuationRepresentative e' (fluctuationIndex e' i))))) ≤ r)
    (S : Finset X) :
    letI := PseudoMetricSpace.induced (twoFluctuationRepresentative e e') inferInstance
    polymerDiam (twoFluctuationSupport e e' S) ≤ polymerDiam S + 2*r := by
  letI := PseudoMetricSpace.induced (twoFluctuationRepresentative e e') inferInstance
  apply Metric.diam_le_of_forall_dist_le (by unfold polymerDiam; positivity)
  intro y hy z hz
  obtain ⟨u, hu, huy⟩ := twoFluctuationSupport_near e e' h₁ h₂ S hy
  obtain ⟨v, hv, hvz⟩ := twoFluctuationSupport_near e e' h₁ h₂ S hz
  change dist (twoFluctuationRepresentative e e' y) (twoFluctuationRepresentative e e' z) ≤ _
  have ht := dist_triangle4 (twoFluctuationRepresentative e e' y) u v (twoFluctuationRepresentative e e' z)
  rw [dist_comm (twoFluctuationRepresentative e e' y) u] at ht
  linarith [dist_le_polymerDiam hu hv]

theorem dist_twoFluctuationSupport_ge [PseudoMetricSpace X]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I) {r : ℝ}
    (h₁ : ∀ x, dist x (fluctuationRepresentative e (fluctuationIndex e x)) ≤ r)
    (h₂ : ∀ i, dist (e (.inl (.inr i)))
      (e (.inl (.inl (fluctuationRepresentative e' (fluctuationIndex e' i))))) ≤ r)
    (S T : Finset X) (hS : S.Nonempty) (hT : T.Nonempty) :
    letI := PseudoMetricSpace.induced (twoFluctuationRepresentative e e') inferInstance
    polymerDist S T - 2*r ≤ polymerDist (twoFluctuationSupport e e' S) (twoFluctuationSupport e e' T) := by
  letI := PseudoMetricSpace.induced (twoFluctuationRepresentative e e') inferInstance
  have hSn := twoFluctuationSupport_nonempty e e' hS
  have hTn := twoFluctuationSupport_nonempty e e' hT
  conv_rhs => rw [polymerDist, dif_pos hTn]
  apply Finset.le_inf'
  intro z hz
  rw [Metric.le_infDist (show ((twoFluctuationSupport e e' S : Finset ((I ⊕ J) ⊕ (K ⊕ L))) :
    Set ((I ⊕ J) ⊕ (K ⊕ L))).Nonempty from hSn)]
  intro y hy
  obtain ⟨u, hu, huy⟩ := twoFluctuationSupport_near e e' h₁ h₂ S hy
  obtain ⟨v, hv, hvz⟩ := twoFluctuationSupport_near e e' h₁ h₂ T hz
  change polymerDist S T - 2*r ≤ dist (twoFluctuationRepresentative e e' z) (twoFluctuationRepresentative e e' y)
  have hd : polymerDist S T ≤ dist v u :=
    (polymerDist_le_infDist hv).trans (Metric.infDist_le_dist_of_mem hu)
  have ht := dist_triangle4 v (twoFluctuationRepresentative e e' z) (twoFluctuationRepresentative e e' y) u
  rw [dist_comm (twoFluctuationRepresentative e e' y) u] at ht
  linarith

variable [Group E] [MeasurableSpace E] [MeasurableMul₂ E] [MeasurableInv E]

def twoFluctuationChart (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I)
    (c : K → E) (f : (I ⊕ J) ⊕ (K ⊕ L) → E) : X → E :=
  fluctuationChart e (fluctuationChart e' c (fun y => f (.inr y))) (fun y => f (.inl y))

theorem twoFluctuationChart_agree (e : ((I ⊕ I) ⊕ J) ≃ X)
    (e' : ((K ⊕ K) ⊕ L) ≃ I) (c : K → E) {S : Finset X}
    {f g : (I ⊕ J) ⊕ (K ⊕ L) → E}
    (h : ∀ y ∈ twoFluctuationSupport e e' S, f y = g y) :
    ∀ x ∈ S, twoFluctuationChart e e' c f x = twoFluctuationChart e e' c g x := by
  have hin : ∀ y ∈ fluctuationSupport e S, f (.inl y) = g (.inl y) := fun y hy => h _ (by simpa using hy)
  have hout : ∀ i ∈ coarseDependencySupport e S,
      fluctuationChart e' c (fun y => f (.inr y)) i = fluctuationChart e' c (fun y => g (.inr y)) i :=
    fluctuationChart_agree e' c (fun y hy => h _ (by simpa using hy))
  intro x hx
  obtain ⟨s, rfl⟩ := e.surjective x
  rcases s with (i | i) | j
  · simpa only [twoFluctuationChart, fluctuationChart_first] using
      hin (.inl i) ((mem_fluctuationSupport_inl e S i).mpr (.inl hx))
  · simp only [twoFluctuationChart, fluctuationChart_second]
    rw [hin (.inl i) ((mem_fluctuationSupport_inl e S i).mpr (.inr hx)),
      hout i ((mem_coarseDependencySupport e S i).mpr hx)]
  · simpa only [twoFluctuationChart, fluctuationChart_unused] using
      hin (.inr j) ((mem_fluctuationSupport_inr e S j).mpr hx)

variable [TopologicalSpace E] [IsTopologicalGroup E]

@[fun_prop] theorem continuous_twoFluctuationChart (e : ((I ⊕ I) ⊕ J) ≃ X)
    (e' : ((K ⊕ K) ⊕ L) ≃ I) (c : K → E) : Continuous (twoFluctuationChart e e' c) := by
  unfold twoFluctuationChart fluctuationChart
  apply (continuous_chart e).comp
  fun_prop

variable [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Fintype X] [Fintype J] [Fintype K] [Fintype L]

def twoFluctuationMark (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I)
    (c : K → E) (F : C(X → E, ℝ)) : C((I ⊕ J) ⊕ (K ⊕ L) → E, ℝ) :=
  F.comp ⟨twoFluctuationChart e e' c, continuous_twoFluctuationChart e e' c⟩

theorem twoFluctuationMark_local (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I)
    (c : K → E) (S : Finset X) (F : C(X → E, ℝ))
    (hF : ∀ U V, (∀ x ∈ S, U x = V x) → F U = F V) :
    ∀ f g, (∀ y ∈ twoFluctuationSupport e e' S, f y = g y) →
      twoFluctuationMark e e' c F f = twoFluctuationMark e e' c F g := by
  intro f g h
  exact hF _ _ (twoFluctuationChart_agree e e' c h)

theorem norm_twoFluctuationMark_le (e : ((I ⊕ I) ⊕ J) ≃ X)
    (e' : ((K ⊕ K) ⊕ L) ≃ I) (c : K → E) (F : C(X → E, ℝ)) :
    ‖twoFluctuationMark e e' c F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg F)).mpr
  intro f
  exact F.norm_coe_le_norm _

theorem integral_twoFluctuationChart (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I) (c : K → E) (F : C(X → E, ℝ)) :
    (∫ f, F (twoFluctuationChart e e' c f) ∂Measure.pi (fun _ => ν)) =
      blockedDensity ν e' (blockedDensity ν e F) c := by
  let H : C(((I ⊕ J) → E) × ((K ⊕ L) → E), ℝ) :=
    ⟨fun f => F (fluctuationChart e (fluctuationChart e' c f.2) f.1), by
      unfold fluctuationChart
      fun_prop⟩
  have hm := measurePreserving_sumPiEquivProdPi (fun _ : (I ⊕ J) ⊕ (K ⊕ L) => ν)
  have hi := integral_map_of_stronglyMeasurable (μ := Measure.pi (fun _ : (I ⊕ J) ⊕ (K ⊕ L) => ν))
    hm.measurable H.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫ p, H p ∂(Measure.pi (fun _ : I ⊕ J => ν)).prod (Measure.pi (fun _ : K ⊕ L => ν))) =
    (∫ f, F (twoFluctuationChart e e' c f) ∂Measure.pi (fun _ => ν)) at hi
  rw [← hi, integral_prod_symm _ (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ H.continuous)]
  change (∫ g, ∫ f, F (fluctuationChart e (fluctuationChart e' c g) f)
    ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν)) = _
  simp_rw [integral_fluctuationChart]

theorem expectation_twoFluctuationMark (ν : Measure E) [IsProbabilityMeasure ν]
    (e : ((I ⊕ I) ⊕ J) ≃ X) (e' : ((K ⊕ K) ⊕ L) ≃ I)
    (c : K → E) (W F : C(X → E, ℝ)) :
    expectation (Measure.pi fun _ => ν) (twoFluctuationMark e e' c W) (twoFluctuationMark e e' c F) =
      blockedDensity ν e' (blockedDensity ν e (W*F)) c / blockedDensity ν e' (blockedDensity ν e W) c := by
  unfold expectation
  change (∫ f, (W*F) (twoFluctuationChart e e' c f) ∂Measure.pi (fun _ => ν)) /
    (∫ f, W (twoFluctuationChart e e' c f) ∂Measure.pi (fun _ => ν)) = _
  rw [integral_twoFluctuationChart, integral_twoFluctuationChart]

end PairedLinks

#print axioms expectation_project
#print axioms expectation_boundary_context
#print axioms marginal_staged
#print axioms covariance_decomposition
#print axioms covariance_transport_error_le
#print axioms covariance_two_stage
#print axioms covariance_two_stage_error_le
#print axioms KernelRoute.action_append
#print axioms Rectangle.boundary_expectation
#print axioms Rectangle.correlation



section FourLawIntegration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open CompactTransferGap Mettapedia.ProbabilityTheory.ConditionalMoments
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- Four arbitrary coordinate integration choices preserve a uniform positive
kernel cross-product inequality. Dirac and Haar choices are both included. -/
theorem integrated_kernel_cross_product_le
    (μ₀ μ₁ : Measure X) (ν₀ ν₁ : Measure Y)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (Q : C(X × Y,ℝ)) {C : ℝ}
    (hbound : ∀x x' y y',Q (x,y)*Q (x',y')≤C*Q (x,y')*Q (x',y)) :
    (∫p,Q p ∂μ₀.prod ν₀)*(∫p,Q p ∂μ₁.prod ν₁)≤
      C*(∫p,Q p ∂μ₀.prod ν₁)*(∫p,Q p ∂μ₁.prod ν₀) := by
  let Q' : C(Y × X,ℝ) := ⟨fun p => Q (p.2,p.1),Q.continuous.comp continuous_swap⟩
  let f := marginal μ₀ Q'
  let g := marginal μ₁ Q'
  have hfg (y y' : Y) : f y*g y'≤C*g y*f y' := by
    have h := integral_cross_product_le μ₀ μ₁
      (IntegralKernel.integrable_continuous_fun μ₀ (Q.continuous.comp (continuous_id.prodMk continuous_const)))
      (IntegralKernel.integrable_continuous_fun μ₀ (Q.continuous.comp (continuous_id.prodMk continuous_const)))
      (IntegralKernel.integrable_continuous_fun μ₁ (Q.continuous.comp (continuous_id.prodMk continuous_const)))
      (IntegralKernel.integrable_continuous_fun μ₁ (Q.continuous.comp (continuous_id.prodMk continuous_const)))
      (fun x x' => hbound x x' y y')
    change (∫x,Q (x,y) ∂μ₀)*(∫x',Q (x',y') ∂μ₁)≤C*(∫x',Q (x',y) ∂μ₁)*(∫x,Q (x,y') ∂μ₀)
    dsimp only [Function.comp_def,id_eq] at h
    exact h.trans_eq (by ring)
  have h := integral_cross_product_le ν₀ ν₁
    (IntegralKernel.integrable_continuous_fun ν₀ f.continuous)
    (IntegralKernel.integrable_continuous_fun ν₀ g.continuous)
    (IntegralKernel.integrable_continuous_fun ν₁ g.continuous)
    (IntegralKernel.integrable_continuous_fun ν₁ f.continuous) hfg
  have he (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
      (∫y,marginal μ Q' y ∂ν)=∫p,Q p ∂μ.prod ν := by
    have hi := IntegralKernel.integrable_continuous_fun (μ.prod ν) Q.continuous
    exact (integral_prod_symm _ hi).symm
  dsimp only [f,g] at h
  rw [he μ₀ ν₀,he μ₁ ν₁,he μ₁ ν₀,he μ₀ ν₁] at h
  exact h.trans_eq (by ring)

/-- Exact integration preserves every uniform four-corner logarithmic bound.
The four probability laws may independently fix or integrate either coordinate. -/
theorem integrated_kernel_log_crossRatio_le
    (μ₀ μ₁ : Measure X) (ν₀ ν₁ : Measure Y)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (Q : C(X × Y,ℝ)) (hQ : ∀p,0<Q p) {C : ℝ}
    (hbound : ∀x x' y y',|Real.log (Q (x,y)*Q (x',y')/(Q (x,y')*Q (x',y)))|≤C) :
    |Real.log (((∫p,Q p ∂μ₀.prod ν₀)*(∫p,Q p ∂μ₁.prod ν₁))/
      ((∫p,Q p ∂μ₀.prod ν₁)*(∫p,Q p ∂μ₁.prod ν₀)))|≤C := by
  have hb (x x' : X) (y y' : Y) :
      Q (x,y)*Q (x',y')≤Real.exp C*Q (x,y')*Q (x',y) := by
    have hp := div_pos (mul_pos (hQ (x,y)) (hQ (x',y'))) (mul_pos (hQ (x,y')) (hQ (x',y)))
    have h := Real.exp_le_exp.mpr (abs_le.mp (hbound x x' y y')).2
    rw [Real.exp_log hp] at h
    have h' := (div_le_iff₀ (mul_pos (hQ (x,y')) (hQ (x',y)))).mp h
    exact h'.trans_eq (by ring)
  have hu := integrated_kernel_cross_product_le μ₀ μ₁ ν₀ ν₁ Q hb
  have hl := integrated_kernel_cross_product_le μ₀ μ₁ ν₁ ν₀ Q hb
  let N := (∫p,Q p ∂μ₀.prod ν₀)*(∫p,Q p ∂μ₁.prod ν₁)
  let D := (∫p,Q p ∂μ₀.prod ν₁)*(∫p,Q p ∂μ₁.prod ν₀)
  have hN : 0<N := mul_pos (partition_pos (μ₀.prod ν₀) Q hQ) (partition_pos (μ₁.prod ν₁) Q hQ)
  have hD : 0<D := mul_pos (partition_pos (μ₀.prod ν₁) Q hQ) (partition_pos (μ₁.prod ν₀) Q hQ)
  have hu' : N≤Real.exp C*D := by dsimp only [N,D];nlinarith only [hu]
  have hl' : D≤Real.exp C*N := by dsimp only [N,D];nlinarith only [hl]
  have hlogu := Real.log_le_log hN hu'
  have hlogl := Real.log_le_log hD hl'
  rw [Real.log_mul (Real.exp_pos C).ne' hD.ne',Real.log_exp] at hlogu
  rw [Real.log_mul (Real.exp_pos C).ne' hN.ne',Real.log_exp] at hlogl
  change |Real.log (N/D)|≤C
  rw [Real.log_div hN.ne' hD.ne']
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end FourLawIntegration

end Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination
