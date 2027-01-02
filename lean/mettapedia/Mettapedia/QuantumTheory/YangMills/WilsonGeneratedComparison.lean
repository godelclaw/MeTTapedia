import Mettapedia.QuantumTheory.YangMills.WilsonWeightComparison
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedCurvature
import Mettapedia.QuantumTheory.YangMills.WilsonCoherentConcentration

/-!
# Response comparison for the actual generated Wilson law

If incoming positive weights satisfy `V ≤ A W` and `W ≤ A V`, the change of the
output negative-log directional curvature has mean at most
`2 * s * (A^2 - 1) * ∑ i, c i^2` under the original output law. Its proof keeps
the contact-minus-posterior-variance identity and the exact kernel normalizers.
The corresponding squared score change costs `s * (A^2 - 1)^2 * ∑ i, c i^2`.

For `V = W * exp R`, `|R| ≤ ε` gives `A^2 = exp (2 * ε)`. The actual averaged
SU(2) block and Wilson chain are instantiated below. Constants do not depend on
volume or preceding depth. A further retained kernel is allowed, with its
input-score variance displayed explicitly in the bound.

These are averaged comparisons for bounded incoming perturbations independent
of the output field. They do not bound an extensive remainder by a local norm,
prove spatial decay, or imply a pointwise positive generated curvature reserve.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory
open scoped Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedComparison

open WilsonBlockElimination WilsonGeneratedFisher WilsonGeneratedCurvature WilsonConditionalFisher
open WilsonKernelOutputResponse WilsonWeightComparison SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open Finset
open scoped Quaternion
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- Directional negative-log curvature, represented by contact minus variance. -/
def curvature (s : ℝ) (Q : C(X, ι → ℍ)) (W : C(X, ℝ)) (hW : ∀ x, 0<W x)
    (a : ι → Frame) (c : ι → ℝ) : C(ι → SU2, ℝ) :=
  project μ (jointDensity s Q W) (jointDensity_pos s Q W hW) (completeContact s Q c)-
    posteriorVariance μ s Q W hW a c

lemma curvature_eq (s : ℝ) (Q : C(X, ι → ℍ)) (W : C(X, ℝ)) (hW : ∀ x, 0<W x)
    (a : ι → Frame) (c : ι → ℝ) (v : ι → SU2) :
    curvature μ s Q W hW a c v =
      deriv (deriv (fun t => -Real.log (generatedWeight μ s Q W (rotation a c t v)))) 0 :=
  (generated_curvature_identity μ s Q W hW a c v).symm

/-- Absolute change in the generated directional curvature. -/
def curvatureError (s : ℝ) (Q : C(X, ι → ℍ)) (W V : C(X, ℝ))
    (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x) (a : ι → Frame) (c : ι → ℝ) : C(ι → SU2, ℝ) :=
  ⟨fun v => |curvature μ s Q V hV a c v-curvature μ s Q W hW a c v|,
    ((curvature μ s Q V hV a c).continuous.sub (curvature μ s Q W hW a c).continuous).abs⟩

omit [DecidableEq ι] in

lemma productContact_abs_le {s : ℝ} (hs : 0 ≤ s) (q : ι → ℍ) (hq : ∀ i, ‖q i‖ ≤ 1)
    (c : ι → ℝ) (v : ι → SU2) : |productContact s q c v| ≤ s*∑ i, c i^2 := by
  unfold productContact
  rw [abs_mul, abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) ((abs_pairing_le _ _).trans (hq i))

omit [Nonempty X] [SecondCountableTopology X] in

lemma posterior_ratio_le (s : ℝ) (Q : C(X, ι → ℍ)) (W V : C(X, ℝ))
    (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x) {A : ℝ} (hA : 0 ≤ A)
    (hVW : ∀ x, V x ≤ A*W x) (hWV : ∀ x, W x ≤ A*V x) (v : ι → SU2) (x : X) :
    ratio μ ((jointDensity s Q W).curry v) ((jointDensity s Q V).curry v)
      (fun y => jointDensity_pos s Q W hW (v, y)) x ≤ A^2 := by
  apply ratio_le_of_weights μ _ _ _ (fun y => jointDensity_pos s Q V hV (v, y)) hA
  · intro y
    change V y*productDensity s (Q y) v ≤ A*(W y*productDensity s (Q y) v)
    nlinarith only [mul_le_mul_of_nonneg_right (hVW y) (productDensity_pos s (Q y) v).le]
  · intro y
    change W y*productDensity s (Q y) v ≤ A*(V y*productDensity s (Q y) v)
    nlinarith only [mul_le_mul_of_nonneg_right (hWV y) (productDensity_pos s (Q y) v).le]

omit [Nonempty X] [SecondCountableTopology X] in

lemma curvatureError_le {s : ℝ} (hs : 0 ≤ s) (Q : C(X, ι → ℍ))
    (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {A : ℝ} (hA : 1 ≤ A) (hVW : ∀ x, V x ≤ A*W x) (hWV : ∀ x, W x ≤ A*V x)
    (a : ι → Frame) (c : ι → ℝ) (v : ι → SU2) :
    curvatureError μ s Q W V hW hV a c v ≤
      (A^2-1)*(s*(∑ i, c i^2)+posteriorVariance μ s Q W hW a c v) := by
  have hC : 1 ≤ A^2:= by nlinarith only [hA, sq_nonneg (A-1)]
  have hr:=posterior_ratio_le μ s Q W V hW hV (by linarith) hVW hWV v
  have ht:=posterior_ratio_le μ s Q V W hV hW (by linarith) hWV hVW v
  let D:=(jointDensity s Q W).curry v
  let E:=(jointDensity s Q V).curry v
  have hD : ∀ x, 0<D x:=fun x => jointDensity_pos s Q W hW (v, x)
  have hE : ∀ x, 0<E x:=fun x => jointDensity_pos s Q V hV (v, x)
  have hcontact:=abs_expectation_sub μ D E ((completeContact s Q c).curry v) hD hE hC hr ht
  have hvar:=abs_variance_sub μ D E ((completeScore s Q a c).curry v) hD hE hC hr ht
  have hbound : expectation μ D ⟨fun x => |(completeContact s Q c).curry v x|,
      ((completeContact s Q c).curry v).continuous.abs⟩ ≤ s*∑ i, c i^2 := by
    apply (abs_le.mp (abs_expectation_le μ D _ hD (fun x => by
      simpa only [ContinuousMap.coe_mk, ContinuousMap.curry_apply, completeContact, abs_abs] using productContact_abs_le hs (Q x) (hQ x) c v))).2.trans_eq
    rfl
  have hb:=mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hC)
  change |(expectation μ E ((completeContact s Q c).curry v)-covariance μ E ((completeScore s Q a c).curry v) ((completeScore s Q a c).curry v))-
    (expectation μ D ((completeContact s Q c).curry v)-covariance μ D ((completeScore s Q a c).curry v) ((completeScore s Q a c).curry v))| ≤ _
  have he : (expectation μ E ((completeContact s Q c).curry v)-covariance μ E ((completeScore s Q a c).curry v) ((completeScore s Q a c).curry v))-
    (expectation μ D ((completeContact s Q c).curry v)-covariance μ D ((completeScore s Q a c).curry v) ((completeScore s Q a c).curry v)) =
    (expectation μ E ((completeContact s Q c).curry v)-expectation μ D ((completeContact s Q c).curry v))-
      (covariance μ E ((completeScore s Q a c).curry v) ((completeScore s Q a c).curry v)-covariance μ D ((completeScore s Q a c).curry v) ((completeScore s Q a c).curry v)) := by ring
  rw [he]
  apply (abs_sub _ _).trans
  change _ ≤ (A^2-1)*(s*(∑ i, c i^2)+covariance μ D ((completeScore s Q a c).curry v) ((completeScore s Q a c).curry v))
  nlinarith only [hcontact, hvar, hb]

omit [Nonempty X] [SecondCountableTopology X] in

lemma curvatureError_context_bound {s : ℝ} (hs : 0 ≤ s) (Q : C(X, ι → ℍ))
    (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {A : ℝ} (hA : 1 ≤ A) (hVW : ∀ x, V x ≤ A*W x) (hWV : ∀ x, W x ≤ A*V x)
    (a : ι → Frame) (c : ι → ℝ) (w : C(ι → SU2, ℝ)) (hw : ∀ v, 0<w v) :
    expectation volume (generatedWeight μ s Q W*w) (curvatureError μ s Q W V hW hV a c) ≤
      (A^2-1)*(s*(∑ i, c i^2)+
        expectation volume (generatedWeight μ s Q W*w) (posteriorVariance μ s Q W hW a c)) := by
  have hd : ∀ v, 0<(generatedWeight μ s Q W*w) v:=fun v =>
    mul_pos (marginal_pos μ _ (jointDensity_pos s Q W hW) v) (hw v)
  let F : C(ι → SU2, ℝ):=(s*(∑ i, c i^2)) • 1+posteriorVariance μ s Q W hW a c
  have h:=expectation_mono volume (generatedWeight μ s Q W*w) (curvatureError μ s Q W V hW hV a c)
    ((A^2-1) • F) hd (fun v => by
      simpa only [F, ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one] using curvatureError_le μ hs Q hQ W V hW hV hA hVW hWV a c v)
  have he : expectation volume (generatedWeight μ s Q W*w) ((A^2-1) • F) =
      (A^2-1)*(s*(∑ i, c i^2)+expectation volume (generatedWeight μ s Q W*w) (posteriorVariance μ s Q W hW a c)) := by
    change (expectationLinear volume (generatedWeight μ s Q W*w)) ((A^2-1) • F) = _
    rw [map_smul]
    dsimp only [F]
    rw [map_add, map_smul]
    change (A^2-1)*(s*(∑ i, c i^2)*expectation volume (generatedWeight μ s Q W*w) 1+_) = _
    rw [expectation_one volume _ hd, mul_one]
    rfl
  exact h.trans_eq he

/-- Full output-Haar average; the reference law is the unperturbed generated law. -/
theorem curvatureError_mean_le {s : ℝ} (hs : 0 ≤ s) (Q : C(X, ι → ℍ))
    (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {A : ℝ} (hA : 1 ≤ A) (hVW : ∀ x, V x ≤ A*W x) (hWV : ∀ x, W x ≤ A*V x)
    (a : ι → Frame) (c : ι → ℝ) :
    expectation volume (generatedWeight μ s Q W) (curvatureError μ s Q W V hW hV a c) ≤
      2*s*(A^2-1)*∑ i, c i^2 := by
  have h:=curvatureError_context_bound μ hs Q hQ W V hW hV hA hVW hWV a c 1 (fun _ => by simp)
  simp only [mul_one] at h
  have hc : 0 ≤ A^2-1:= by nlinarith only [hA, sq_nonneg (A-1)]
  have hb:=mul_le_mul_of_nonneg_left (posterior_variance_le μ hs Q hQ W hW a c) hc
  nlinarith only [h, hb]

omit [Nonempty X] in
/-- A positive output context contributes its own logarithmic-score variance. -/
theorem curvatureError_weighted_mean_le {s : ℝ} (hs : 0 ≤ s) (Q : C(X, ι → ℍ))
    (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {A : ℝ} (hA : 1 ≤ A) (hVW : ∀ x, V x ≤ A*W x) (hWV : ∀ x, W x ≤ A*V x)
    (a : ι → Frame) (c : ι → ℝ) (w b : C(ι → SU2, ℝ))
    (hw : ∀ v, 0<w v) (hb : LogDerivative a c w b) :
    expectation volume (generatedWeight μ s Q W*w) (curvatureError μ s Q W V hW hV a c) ≤
      (A^2-1)*(3*s*(∑ i, c i^2)+covariance volume (generatedWeight μ s Q W*w) b b) := by
  have h:=curvatureError_context_bound μ hs Q hQ W V hW hV hA hVW hWV a c w hw
  have hf:=weighted_complete_variance_le μ hs Q hQ W hW a c w b hw hb
  rw [weighted_variance_deficit μ s Q W hW a c w hw] at hf
  have hg:=covariance_self_nonneg volume (generatedWeight μ s Q W*w) (generatedScore μ s Q W hW a c)
    (fun v => mul_pos (marginal_pos μ _ (jointDensity_pos s Q W hW) v) (hw v))
  have hc : 0 ≤ A^2-1:= by nlinarith only [hA, sq_nonneg (A-1)]
  have hl : expectation volume (generatedWeight μ s Q W*w) (posteriorVariance μ s Q W hW a c) ≤
      2*s*(∑ i, c i^2)+covariance volume (generatedWeight μ s Q W*w) b b := by linarith only [hf, hg]
  have hh:=mul_le_mul_of_nonneg_left hl hc
  nlinarith only [h, hh]
open WilsonCoherentConcentration

/-- Squared first-response change under the original generated law. -/
theorem generatedScore_difference_sq {s : ℝ} (hs : 0 ≤ s) (Q : C(X, ι → ℍ))
    (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {A : ℝ} (hA : 1 ≤ A) (hVW : ∀ x, V x ≤ A*W x) (hWV : ∀ x, W x ≤ A*V x)
    (a : ι → Frame) (c : ι → ℝ) :
    expectation volume (generatedWeight μ s Q W)
      ((generatedScore μ s Q V hV a c-generatedScore μ s Q W hW a c)^2) ≤
      s*(A^2-1)^2*∑ i, c i^2 := by
  have hC : 1 ≤ A^2:= by nlinarith only [hA, sq_nonneg (A-1)]
  have hb (v : ι → SU2) : (generatedScore μ s Q V hV a c v-generatedScore μ s Q W hW a c v)^2 ≤
      (A^2-1)^2*posteriorVariance μ s Q W hW a c v := by
    have h := expectation_difference_sq μ ((jointDensity s Q W).curry v)
      ((jointDensity s Q V).curry v) ((completeScore s Q a c).curry v)
      (fun x => jointDensity_pos s Q W hW (v, x)) (fun x => jointDensity_pos s Q V hV (v, x)) hC
      (posterior_ratio_le μ s Q W V hW hV (by linarith) hVW hWV v)
      (posterior_ratio_le μ s Q V W hV hW (by linarith) hWV hVW v)
    exact h
  have h:=expectation_mono volume (generatedWeight μ s Q W)
    ((generatedScore μ s Q V hV a c-generatedScore μ s Q W hW a c)^2)
    ((A^2-1)^2 • posteriorVariance μ s Q W hW a c)
    (marginal_pos μ _ (jointDensity_pos s Q W hW)) hb
  have he : expectation volume (generatedWeight μ s Q W) ((A^2-1)^2 • posteriorVariance μ s Q W hW a c) =
      (A^2-1)^2*expectation volume (generatedWeight μ s Q W) (posteriorVariance μ s Q W hW a c) :=
    map_smul (expectationLinear volume (generatedWeight μ s Q W)) ((A^2-1)^2) (posteriorVariance μ s Q W hW a c)
  rw [he] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (posterior_variance_le μ hs Q hQ W hW a c)
    (sq_nonneg _)).trans_eq (by ring))

omit [Nonempty X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in

lemma tiltWeight_bounds (W R : C(X, ℝ)) (hW : ∀ x, 0<W x) {ε : ℝ} (hR : ∀ x, |R x| ≤ ε) (x : X) :
    tiltWeight W R 1 x ≤ Real.exp ε*W x ∧ W x ≤ Real.exp ε*tiltWeight W R 1 x := by
  change W x*Real.exp (1*R x) ≤ Real.exp ε*W x ∧ W x ≤ Real.exp ε*(W x*Real.exp (1*R x))
  rw [one_mul]
  constructor
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((abs_le.mp (hR x)).2)) (hW x).le
  · have h:1 ≤ Real.exp (ε+R x):=Real.one_le_exp_iff.mpr (by linarith [(abs_le.mp (hR x)).1])
    rw [Real.exp_add] at h
    nlinarith only [mul_le_mul_of_nonneg_left h (hW x).le]


lemma exp_sq (ε : ℝ) : (Real.exp ε)^2 = Real.exp (2*ε) := by
  rw [show 2*ε = ε+ε by ring, Real.exp_add, pow_two]


theorem integral_abs_generated_curvature_sub {s : ℝ} (hs : 0 ≤ s) (Q : C(X, ι → ℍ))
    (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W V : C(X, ℝ)) (hW : ∀ x, 0<W x) (hV : ∀ x, 0<V x)
    {A : ℝ} (hA : 1 ≤ A) (hVW : ∀ x, V x ≤ A*W x) (hWV : ∀ x, W x ≤ A*V x)
    (a : ι → Frame) (c : ι → ℝ) :
    (∫ v, |deriv (deriv (fun t => -Real.log (generatedWeight μ s Q V (rotation a c t v)))) 0-
      deriv (deriv (fun t => -Real.log (generatedWeight μ s Q W (rotation a c t v)))) 0|
      ∂normalizedLaw volume (generatedWeight μ s Q W)) ≤ 2*s*(A^2-1)*∑ i, c i^2 := by
  simp_rw [←curvature_eq μ s Q V hV, ←curvature_eq μ s Q W hW]
  change (∫ v, curvatureError μ s Q W V hW hV a c v ∂normalizedLaw volume (generatedWeight μ s Q W)) ≤ _
  rw [integral_normalizedLaw volume (generatedWeight μ s Q W) (fun v => marginal_pos μ _ (jointDensity_pos s Q W hW) v) (curvatureError μ s Q W V hW hV a c)]
  exact curvatureError_mean_le μ hs Q hQ W V hW hV hA hVW hWV a c


theorem tilted_curvature_comparison {s : ℝ} (hs : 0 ≤ s) (Q : C(X, ι → ℍ))
    (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W R : C(X, ℝ)) (hW : ∀ x, 0<W x)
    {ε : ℝ} (hε : 0 ≤ ε) (hR : ∀ x, |R x| ≤ ε) (a : ι → Frame) (c : ι → ℝ) :
    (∫ v, |deriv (deriv (fun t => -Real.log (generatedWeight μ s Q (tiltWeight W R 1) (rotation a c t v)))) 0-
      deriv (deriv (fun t => -Real.log (generatedWeight μ s Q W (rotation a c t v)))) 0|
      ∂normalizedLaw volume (generatedWeight μ s Q W)) ≤ 2*s*(Real.exp (2*ε)-1)*∑ i, c i^2 := by
  have h:=integral_abs_generated_curvature_sub μ hs Q hQ W (tiltWeight W R 1) hW (tiltWeight_pos W R hW 1)
    (Real.one_le_exp_iff.mpr hε) (fun x => (tiltWeight_bounds W R hW hR x).1)
    (fun x => (tiltWeight_bounds W R hW hR x).2) a c
  simpa only [exp_sq] using h

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedPaths


theorem actual_tilted_curvature_comparison {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (n : ℕ)
    (W R : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0<W U) (hR : ∀ U, |R U| ≤ ε)
    (a : Link 4 n → Frame) (c : Link 4 n → ℝ) :
    (∫ V, |deriv (deriv (fun t => -Real.log (coarseDensity n s (tiltWeight W R 1) (rotation a c t V)))) 0-
      deriv (deriv (fun t => -Real.log (coarseDensity n s W (rotation a c t V)))) 0|
      ∂coarseLaw n s W) ≤ 2*s*(Real.exp (2*ε)-1)*∑ l, c l^2 :=
  tilted_curvature_comparison volume hs (actualCenters n) (fun U l => norm_mean_le U l) W R hW hε hR a c

/-- The incoming weight can itself be an exact finite-chain generated density. -/
theorem generated_prior_comparison {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (n j : ℕ)
    (W : C(Field (scaleIndex (doubleIndex n) j), ℝ)) (hW : ∀ U, 0<W U)
    (R : C(Field (doubleIndex n), ℝ)) (hR : ∀ U, |R U| ≤ ε)
    (a : Link 4 n → Frame) (c : Link 4 n → ℝ) :
    let P:=SU2WilsonAveragedChain.density (doubleIndex n) s j W
    (∫ V, |deriv (deriv (fun t => -Real.log (coarseDensity n s (tiltWeight P R 1) (rotation a c t V)))) 0-
      deriv (deriv (fun t => -Real.log (coarseDensity n s P (rotation a c t V)))) 0|
      ∂coarseLaw n s P) ≤ 2*s*(Real.exp (2*ε)-1)*∑ l, c l^2 :=
  actual_tilted_curvature_comparison hs hε n _ R
    (SU2WilsonAveragedChain.density_pos _ _ _ W hW) hR a c

/-- The fixed kernel calibration `s = 4 * β₀` is compared to a current `β ≥ β₀ / 2`. -/
theorem wilson_current_comparison {β₀ β ε : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : β₀/2 ≤ β)
    (hε : 0 ≤ ε) (n j : ℕ) (R : C(Field (doubleIndex n), ℝ)) (hR : ∀ U, |R U| ≤ ε)
    (a : Link 4 n → Frame) (c : Link 4 n → ℝ) :
    let P:=SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) (j+1)
      (wilsonDensity (scaleIndex (doubleIndex n) j) β₀)
    (∫ V, |deriv (deriv (fun t => -Real.log (coarseDensity n (4*β₀) (tiltWeight P R 1) (rotation a c t V)))) 0-
      deriv (deriv (fun t => -Real.log (coarseDensity n (4*β₀) P (rotation a c t V)))) 0|
      ∂coarseLaw n (4*β₀) P) ≤ 16*β*(Real.exp (2*ε)-1)*∑ l, c l^2 := by
  have h:=generated_prior_comparison (s:=4*β₀) (by positivity) hε n (j+1)
    (wilsonDensity (scaleIndex (doubleIndex n) j) β₀) (wilsonDensity_pos _ _) R hR a c
  apply h.trans
  have he : 0 ≤ Real.exp (2*ε)-1:=sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hm : 0 ≤ ∑ l, c l^2:=sum_nonneg (fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hβ]) he) hm


lemma exponential_error_linear {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2) :
    Real.exp (2*ε)-1 ≤ 4*ε := by
  have h:=Real.abs_exp_sub_one_le (x:=2*ε) (by rw [abs_of_nonneg (by positivity)];linarith)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*ε)] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))
open WilsonKernelInputResponse

/-- A fixed next retained field changes the averaging law. Its forcing variance remains explicit. -/
theorem actual_conditional_curvature_comparison {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (n : ℕ) (t : ℝ) (V : Field n)
    (W R : C(Field (doubleIndex (doubleIndex n)), ℝ)) (hW : ∀ U, 0<W U) (hR : ∀ U, |R U| ≤ ε)
    (a : Link 4 (doubleIndex n) → Frame) (c : Link 4 (doubleIndex n) → ℝ) :
    let F:=coarseDensity (doubleIndex n) s W
    let F':=coarseDensity (doubleIndex n) s (tiltWeight W R 1)
    (∫ U, |deriv (deriv (fun r => -Real.log (F' (rotation a c r U)))) 0-
      deriv (deriv (fun r => -Real.log (F (rotation a c r U)))) 0|
      ∂conditionalLaw n t F V) ≤ (Real.exp (2*ε)-1)*
        (3*s*(∑ l, c l^2)+ProbabilityTheory.covariance (inputScore n t V a c) (inputScore n t V a c)
          (conditionalLaw n t F V)) := by
  let Q:=actualCenters (doubleIndex n)
  let F:=coarseDensity (doubleIndex n) s W
  let b:=inputScore n t V a c
  let w:=rowWeight n t V
  have hW':=tiltWeight_pos W R hW 1
  have hp : ∀ U, 0<(F*w) U:=fun U => mul_pos (coarseDensity_pos _ _ W hW U) (rowWeight_pos n t V U)
  have h:=curvatureError_weighted_mean_le volume hs Q (fun U l => norm_mean_le U l)
    W (tiltWeight W R 1) hW hW' (Real.one_le_exp_iff.mpr hε)
    (fun x => (tiltWeight_bounds W R hW hR x).1) (fun x => (tiltWeight_bounds W R hW hR x).2)
    a c w b (rowWeight_pos n t V) (fun r U => hasDerivAt_rowWeight n t V a c U r)
  change expectation volume (F*w) (curvatureError volume s Q W (tiltWeight W R 1) hW hW' a c) ≤
    ((Real.exp ε)^2-1)*(3*s*(∑ i, c i^2)+covariance volume (F*w) b b) at h
  rw [←integral_normalizedLaw volume (F*w) hp,
    ←covariance_normalizedLaw volume (F*w) hp b b, exp_sq] at h
  have hLaw : normalizedLaw volume (F*w) = conditionalLaw n t F V := rfl
  rw [hLaw] at h
  simpa only [curvatureError, ContinuousMap.coe_mk, curvature_eq, Q, F, b, w, actual_generatedWeight] using h

/-- Linear perturbation cost on `0 ≤ ε ≤ 1/2`, uniform in volume and prior depth. -/
theorem wilson_current_comparison_small {β₀ β ε : ℝ} (hβ₀ : 0 ≤ β₀) (hβ : β₀/2 ≤ β)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2) (n j : ℕ)
    (R : C(Field (doubleIndex n), ℝ)) (hR : ∀ U, |R U| ≤ ε)
    (a : Link 4 n → Frame) (c : Link 4 n → ℝ) :
    let P:=SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) (j+1)
      (wilsonDensity (scaleIndex (doubleIndex n) j) β₀)
    (∫ V, |deriv (deriv (fun t => -Real.log (coarseDensity n (4*β₀) (tiltWeight P R 1) (rotation a c t V)))) 0-
      deriv (deriv (fun t => -Real.log (coarseDensity n (4*β₀) P (rotation a c t V)))) 0|
      ∂coarseLaw n (4*β₀) P) ≤ 64*β*ε*∑ l, c l^2 := by
  apply (wilson_current_comparison hβ₀ hβ hε n j R hR a c).trans
  have hb:0 ≤ β:= by linarith only [hβ₀, hβ]
  have h:=mul_le_mul_of_nonneg_left (exponential_error_linear hε hsmall)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hb)
  exact (mul_le_mul_of_nonneg_right h (sum_nonneg (fun _ _ => sq_nonneg _))).trans_eq (by ring)

/-- The actual current Wilson family may be perturbed by a single physical
plaquette source, with an explicit uniform amplitude bound. -/
lemma plaquetteSource_bound (n : ℕ) (p : Plaquette 4 (doubleIndex n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (U : Field (doubleIndex n)) : |((δ/2) • SU2WilsonAssembly.ScaleTwo.plaquetteAction p) U| ≤ δ := by
  have h:=SU2WilsonBlockIntegration.potential_bounds (holonomy (fun i => U (linkAt p i)))
  rw [ContinuousMap.smul_apply, SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply, smul_eq_mul]
  rw [abs_of_nonneg (mul_nonneg (by positivity) h.1)]
  nlinarith only [mul_le_mul_of_nonneg_left h.2 hδ]
/-- The bounded plaquette source is nonconstant whenever its amplitude is nonzero. -/
lemma plaquetteSource_values (n : ℕ) (p : Plaquette 4 (doubleIndex n)) (δ : ℝ) :
    ((δ/2) • SU2WilsonAssembly.ScaleTwo.plaquetteAction p) 1 = 0 ∧
      ((δ/2) • SU2WilsonAssembly.ScaleTwo.plaquetteAction p) (SU2BoundaryResponse.plaquetteFlip p) = δ := by
  have h0 : SU2WilsonAssembly.ScaleTwo.plaquetteAction p 1 = 0 := by
    change SU2BoundaryResponse.plaquetteTrace p 1+1 = 0
    change SU2BoundaryResponse.plaquetteTrace p (fun _ => 1)+1 = 0
    rw [SU2BoundaryResponse.plaquetteTrace_one]
    norm_num
  have h1 : SU2WilsonAssembly.ScaleTwo.plaquetteAction p (SU2BoundaryResponse.plaquetteFlip p) = 2 := by
    change SU2BoundaryResponse.plaquetteTrace p (SU2BoundaryResponse.plaquetteFlip p)+1 = 2
    have h:=SU2BoundaryResponse.plaquetteTrace_flip p (1 : Field (doubleIndex n))
    simp only [mul_one] at h
    change SU2BoundaryResponse.plaquetteTrace p (SU2BoundaryResponse.plaquetteFlip p) =
      -SU2BoundaryResponse.plaquetteTrace p (fun _ => 1) at h
    rw [SU2BoundaryResponse.plaquetteTrace_one] at h
    linarith only [h]
  constructor
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, h0, mul_zero]
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, h1]
    ring

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedComparison
