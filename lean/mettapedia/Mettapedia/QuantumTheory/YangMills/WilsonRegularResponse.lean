/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
import Mettapedia.QuantumTheory.YangMills.WilsonGibbsCumulants

/-!
# Spatial response comparison for the completed Wilson conditional action

All primitive cutoff Taylor remainders are present simultaneously. The profile
laws retain the complete constant, linear and quadratic Wilson, normalized-kernel
and logarithmic Haar terms. The finite-range cumulant bounds apply uniformly
along every coefficient profile in [-1,1].

Write eta = WilsonRegularCovariance.spatialRate, delta = beta*B3*cutoff^3,
V(a) = exponentialVolumeBound 4 a and Q = exp(updateRate/2). Comparing the
fully completed law with its complete quadratic reference gives

* |Cov_1(F,G)-Cov_0(F,G)| <= 9996 Q V(eta/2) delta A B exp(-eta*d/2);
* |Cum3_1(F,G,H)-Cum3_0(F,G,H)| <= 73304 Q V(eta/3) delta A B C
  exp(-eta*(d(l,m)+d(l,k))/3).

The geometry and constants precede the chart, volume, admissible retained data,
frozen exterior, profile and marks. The factor 3332 = 68*49 combines support
incidence and root multiplicity. At cutoff=p/sqrt(beta), delta=B3*p^3/sqrt(beta).
The covariance difference has a spatially weighted row bound at rate eta/4.

Actual remainder derivatives of orders zero, one and two are continuous local
marks with budgets beta*B3*cutoff^(3-k)*(1+cutoffBudget 33)^k. Their derivative
identification includes every cutoff contact. These are derivatives in root
coordinates; they are not identified with retained-field derivatives.

These are normalized regular-sector comparison theorems. The completed law
agrees with the primitive action on its previously specified chart. Later
generated-prior remainders, the full-Haar complement and connected bad-region
interfaces remain separate obligations. No all-order estimate, positive signed
contact-minus-variance reserve, or RG rate preservation is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open MeasureTheory Finset
open scoped Classical Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
open WilsonRegularCovariance WilsonLocalInsertions StrongCouplingCrossing
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedResolvent
open SU2WilsonAveragedEntropyLocality WilsonBlockGauge WilsonConvexCompletion
open WilsonBoundaryResponse WilsonBlockElimination WilsonLocalResponse
open SU2WilsonSmallField.Spatial
open _root_.ProbabilityTheory

/-- Constants are fixed before the chart, its volume, exterior data and interpolation profile. -/
def responseComparisonConstant : ℝ :=
  9996 * Real.exp (updateRate / 2) * exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate / 2)
lemma responseComparisonConstant_nonneg : 0 ≤ responseComparisonConstant := by
  unfold responseComparisonConstant exponentialVolumeBound
  positivity

namespace Profile
variable {R : Chart} (P : Profile R)
lemma mark_bound (f : Index R.n) (B : P.system.Field) : |P.mark f B| ≤ budget (R := R) :=
  regularTerm_bound R.n R.coupling (by linarith [R.width_lower]) R.width_upper
    R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f _

theorem thirdCumulant_tree (l m k : Link 4 R.n) (F G H : C(P.system.Field, ℝ))
    (hFdep : DependsOn (P.system.ball 4 l) F)
    (hGdep : DependsOn (P.system.ball 4 m) G)
    (hHdep : DependsOn (P.system.ball 4 k) H)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B) (hH : ∀ x, |H x| ≤ C) :
    |thirdCumulant P.system.law 1 F G H| ≤ 3 * A * B * C * Real.exp (updateRate / 2) *
      Real.exp (-WilsonRegularCovariance.spatialRate * threeTreeLength l m k) := by
  let : DecidableEq R.region := fun a b => a.instDecidableEq b
  have h := P.system.thirdCumulant_tree (by exact P.locality) updateRate updateRate_pos
    (fun F => by exact P.variance_heatBath F) l m k F G H hFdep hGdep hHdep hA hB hC hF hG hH
  have he : updateRate / (16 * P.system.range) = WilsonRegularCovariance.spatialRate := by
    change updateRate / (16 * 4) = WilsonRegularCovariance.spatialRate
    unfold WilsonRegularCovariance.spatialRate
    ring
  simpa only [he] using h

/-- The extensive regular remainder has a summable connected response to two local marks. -/
theorem sum_abs_thirdCumulant_mark_le (l m : Link 4 R.n) (F G : C(P.system.Field, ℝ))
    (hFdep : DependsOn (P.system.ball 4 l) F) (hGdep : DependsOn (P.system.ball 4 m) G)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B) :
    (∑ f : Index R.n, |thirdCumulant P.system.law 1 F G (P.mark f)|) ≤
      responseComparisonConstant * A * B * budget (R := R) *
        Real.exp (-(WilsonRegularCovariance.spatialRate / 2) * dist l m) := by
  have := P.system.probability
  let C := 3 * A * B * budget (R := R) * Real.exp (updateRate / 2) *
    Real.exp (-(WilsonRegularCovariance.spatialRate / 2) * dist l m)
  have hC : 0 ≤ C := by dsimp [C]; positivity [budget_pos R]
  let a := fun i : RootIndex R.n => Real.exp (-(WilsonRegularCovariance.spatialRate / 2) * dist l (origin R.n 0 i))
  have ha (i : RootIndex R.n) : 0 ≤ a i := Real.exp_nonneg _
  have hf (f : Index R.n) : |thirdCumulant P.system.law 1 F G (P.mark f)| ≤
      C * ∑ i ∈ support R.n f, a i := by
    rcases (support R.n f).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rw [P.mark_zero_of_empty f he]
      simp [thirdCumulant, thirdMoment, expectation_zero, he]
    · have h := P.thirdCumulant_tree l m (origin R.n 0 i) F G (P.mark f) hFdep hGdep
        (P.mark_depends f i hi) hA hB (budget_pos R).le hF hG (P.mark_bound f)
      have hx : Real.exp (-WilsonRegularCovariance.spatialRate * threeTreeLength l m (origin R.n 0 i)) ≤
          Real.exp (-(WilsonRegularCovariance.spatialRate / 2) * dist l m) * a i := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hh := half_star_le_threeTreeLength l m (origin R.n 0 i)
        have hm := mul_le_mul_of_nonneg_left hh WilsonRegularCovariance.spatialRate_pos.le
        change -WilsonRegularCovariance.spatialRate * threeTreeLength l m (origin R.n 0 i) ≤
          -(WilsonRegularCovariance.spatialRate / 2) * dist l m +
          -(WilsonRegularCovariance.spatialRate / 2) * dist l (origin R.n 0 i)
        nlinarith only [hm]
      have ht := h.trans (mul_le_mul_of_nonneg_left hx
        (show 0 ≤ 3 * A * B * budget (R := R) * Real.exp (updateRate / 2) by
          positivity [budget_pos R]))
      change |thirdCumulant P.system.law 1 F G (P.mark f)| ≤ _
      exact ht.trans ((show 3 * A * B * budget (R := R) * Real.exp (updateRate / 2) *
        (Real.exp (-(WilsonRegularCovariance.spatialRate / 2) * dist l m) * a i) = C * a i by dsimp [C]; ring).le.trans
          (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => ha j) hi) hC))
  have hs := support_sum R.n a ha
  have hv := sum_exp_origins (show 0 < WilsonRegularCovariance.spatialRate / 2 by positivity [WilsonRegularCovariance.spatialRate_pos]) R.n 0 l
  norm_num only [SU2WilsonAveragedPressure.noiseMultiplicity, Nat.cast_ofNat] at hv
  calc
    _ ≤ ∑ f : Index R.n, C * ∑ i ∈ support R.n f, a i := sum_le_sum (fun f _ => hf f)
    _ ≤ C * (68 * ∑ i, a i) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs hC
    _ ≤ C * (68 * (49 * exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate / 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) hC
    _ = _ := by dsimp [C, responseComparisonConstant]; ring

end Profile
end Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
open WilsonRegularCovariance WilsonLocalInsertions StrongCouplingCrossing
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedResolvent
open SU2WilsonAveragedEntropyLocality WilsonBlockGauge WilsonConvexCompletion
open WilsonBoundaryResponse WilsonBlockElimination WilsonLocalResponse
open SU2WilsonSmallField.Spatial Mettapedia.ProbabilityTheory.LogConcave
open Set

variable (R : Chart)
def interpolationReference : C((zeroProfile R).system.Field, ℝ) := -(zeroProfile R).system.logWeight
def interpolationRemainder : C((zeroProfile R).system.Field, ℝ) := ∑ f, (zeroProfile R).mark f
abbrev referenceMeasure : Measure (zeroProfile R).system.Field :=
  Measure.pi (fun _ : R.region => closedBallProbability (E := SU2WilsonCoordinates.Vector) R.r)
lemma referenceMeasure_probability : IsProbabilityMeasure (referenceMeasure R) := by
  have := closedBallProbability_probability (E := SU2WilsonCoordinates.Vector) R.radius_pos
  infer_instance

def constantProfile {s : ℝ} (hs : |s| ≤ 1) : Profile R := ⟨fun _ => s, fun _ => hs⟩
attribute [local irreducible] Real.exp in
lemma constantProfile_law {s : ℝ} (hs : |s| ≤ 1) :
    (constantProfile R hs).system.law = normalizedLaw (referenceMeasure R)
      (interpolationWeight (interpolationReference R) (interpolationRemainder R) s) := by
  rw [normalizedLaw_eq_tilted_log _ _ (interpolationWeight_pos _ _ _)]
  unfold FiniteRangeGibbs.law
  refine congrArg (MeasureTheory.Measure.tilted (referenceMeasure R)) ?_
  funext B
  simp only [Profile.system, ContinuousMap.coe_mk, Profile.hamiltonian, fullHamiltonian,
    term, constantProfile, interpolationWeight, Real.log_exp, interpolationReference,
    ContinuousMap.neg_apply, zeroProfile, zero_mul, add_zero, neg_neg,
    interpolationRemainder, ContinuousMap.sum_apply, Profile.mark, sum_add_distrib, ← mul_sum]

/-- Both end-point laws are normalized; every regular primitive remainder is switched on. -/
theorem covariance_regular_comparison (l m : Link 4 R.n)
    (F G : C((zeroProfile R).system.Field, ℝ))
    (hFdep : DependsOn ((zeroProfile R).system.ball 4 l) F)
    (hGdep : DependsOn ((zeroProfile R).system.ball 4 m) G)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B) :
    |ProbabilityTheory.covariance F G (oneProfile R).system.law -
      ProbabilityTheory.covariance F G (zeroProfile R).system.law| ≤
      responseComparisonConstant * A * B * budget (R := R) *
        Real.exp (-(WilsonRegularCovariance.spatialRate / 2) * dist l m) := by
  have := referenceMeasure_probability R
  let W := interpolationWeight (interpolationReference R) (interpolationRemainder R)
  let f := fun t => WilsonBlockElimination.covariance (referenceMeasure R) (W t) F G
  let df := fun t => -thirdCumulant (referenceMeasure R) (W t) F G (interpolationRemainder R)
  have hd (t : ℝ) : HasDerivAt f (df t) t :=
    hasDerivAt_interpolated_covariance (referenceMeasure R) _ _ F G t
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖df t‖ ≤
      responseComparisonConstant * A * B * budget (R := R) *
        Real.exp (-(WilsonRegularCovariance.spatialRate / 2) * dist l m) := by
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    let P := constantProfile R ht'
    have : BorelSpace P.system.Field := (inferInstance : BorelSpace (zeroProfile R).system.Field)
    have : CompactSpace P.system.Field := (inferInstance : CompactSpace (zeroProfile R).system.Field)
    have he : P.system.law = normalizedLaw (referenceMeasure R) (W t) := constantProfile_law R ht'
    have hh := P.sum_abs_thirdCumulant_mark_le l m F G hFdep hGdep hA hB hF hG
    have := P.system.probability
    have hp : thirdCumulant (referenceMeasure R) (W t) F G (interpolationRemainder R) =
        ∑ i : Index R.n, thirdCumulant P.system.law 1 F G (P.mark i) := by
      rw [← thirdCumulant_unit_normalizedLaw (referenceMeasure R) (W t)
        (interpolationWeight_pos _ _ _) F G (interpolationRemainder R), ← he]
      exact thirdCumulant_sum_right P.system.law 1 F G univ P.mark
    dsimp only [df]
    rw [norm_neg, Real.norm_eq_abs, hp]
    exact (abs_sum_le_sum_abs _ _).trans hh
  have hc := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  have he1 : (oneProfile R).system.law = normalizedLaw (referenceMeasure R) (W 1) :=
    constantProfile_law R (show |(1 : ℝ)| ≤ 1 by norm_num)
  have he0 : (zeroProfile R).system.law = normalizedLaw (referenceMeasure R) (W 0) :=
    constantProfile_law R (show |(0 : ℝ)| ≤ 1 by norm_num)
  rw [he1, he0, covariance_normalizedLaw _ _ (interpolationWeight_pos _ _ _) F G,
    covariance_normalizedLaw _ _ (interpolationWeight_pos _ _ _) F G]
  exact hc
end Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
open WilsonRegularCovariance WilsonLocalInsertions StrongCouplingCrossing
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedResolvent
open SU2WilsonAveragedEntropyLocality WilsonBlockGauge WilsonConvexCompletion
open WilsonBoundaryResponse WilsonBlockElimination WilsonLocalResponse
open SU2WilsonCoordinates Mettapedia.ProbabilityTheory.LogConcave
open Mettapedia.Analysis.QuadraticCompletion

namespace Profile
variable {R : Chart} (P : Profile R)
/-- Genuine root-coordinate derivatives of the cutoff remainder, including cutoff contacts. -/
def jet (f : Index R.n) (k : ℕ) (hk : k ≤ 2) (A : Fin k → Tangent R.n) : C(P.system.Field, ℝ) where
  toFun B := iteratedFDeriv ℝ k (regularTerm R.n R.β R.α R.cutoff R.retained f)
    (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B)) A
  continuous_toFun := by
    have hk4 : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk.trans (by decide : 2 ≤ 4)
    have hc := ContDiff.continuous_iteratedFDeriv hk4
      (regularTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f)
    exact (continuous_eval_const A).comp (hc.comp
      ((contDiff_freezeCoordinates R.region R.exterior (k := 2)).continuous.comp
        (continuous_closedBallPiInclusion R.r)))

def jetBudget (R : Chart) (k : ℕ) : ℝ :=
  R.β * localThirdBudget * R.cutoff^(3-k) * (1+cutoffBudget 33)^k
lemma jetBudget_nonneg (R : Chart) (k : ℕ) : 0 ≤ jetBudget R k := by
  unfold jetBudget cutoffBudget
  have hb : 0 < R.β := by linarith [R.coupling]
  positivity [R.cutoff_pos, localThirdBudget_pos]

lemma jet_bound (f : Index R.n) (k : ℕ) (hk : k ≤ 2) (A : Fin k → Tangent R.n)
    (hA : ∀ a, ‖A a‖ ≤ 1) (B : P.system.Field) : |P.jet f k hk A B| ≤ jetBudget R k := by
  have h := regularTerm_jets R.n R.coupling (by linarith [R.width_lower]) R.width_upper
    R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f
    (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B)) k hk
  have hn := @ContinuousMultilinearMap.le_opNorm ℝ (Fin k) (fun _ => Tangent R.n) ℝ
    inferInstance (fun _ => inferInstance) (fun _ => inferInstance) inferInstance inferInstance inferInstance
    (iteratedFDeriv ℝ k (regularTerm R.n R.β R.α R.cutoff R.retained f)
      (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B))) A
  have hp : (∏ a : Fin k, ‖A a‖) ≤ 1 := prod_le_one₀ (fun _ _ => norm_nonneg _) (fun a _ => hA a)
  exact (hn.trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans h

lemma jet_depends (f : Index R.n) (k : ℕ) (hk : k ≤ 2) (A : Fin k → Tangent R.n)
    (i : RootIndex R.n) (hi : i ∈ support R.n f) :
    DependsOn (P.system.ball 4 (origin R.n 0 i)) (P.jet f k hk A) := by
  intro B C hBC
  have he : restriction R.n f (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B)) =
      restriction R.n f (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r C)) := by
    funext j
    change freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B) j.val =
      freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r C) j.val
    by_cases hs : j.val ∈ R.region
    · have hd := support_distance R.n f i j.val hi j.property
      have hm : (⟨j.val, hs⟩ : R.region) ∈ P.system.ball 4 (origin R.n 0 i) := by
        simpa only [SU2WilsonSmallField.Spatial.FiniteRangeGibbs.mem_ball, system] using hd
      simpa only [restriction, ContinuousLinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        freezeCoordinates_apply, dite_eq_left hs, closedBallPiInclusion] using
        congrArg Subtype.val (hBC ⟨j.val, hs⟩ hm)
    · simp [freezeCoordinates_apply, hs]
  have hk4 : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk.trans (by decide : 2 ≤ 4)
  change (iteratedFDeriv ℝ k (localRemainder R.n R.β R.α R.cutoff R.retained f ∘ restriction R.n f) _) A =
    (iteratedFDeriv ℝ k (localRemainder R.n R.β R.α R.cutoff R.retained f ∘ restriction R.n f) _) A
  rw [(restriction R.n f).iteratedFDeriv_comp_right
    (localRemainder_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f) _ hk4,
    (restriction R.n f).iteratedFDeriv_comp_right
    (localRemainder_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f) _ hk4,
    he]
end Profile
end Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
open WilsonRegularCovariance WilsonLocalInsertions StrongCouplingCrossing
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedResolvent
open SU2WilsonAveragedEntropyLocality WilsonBlockGauge WilsonConvexCompletion
open WilsonBoundaryResponse WilsonBlockElimination WilsonLocalResponse

def thirdComparisonConstant : ℝ :=
  73304 * Real.exp (updateRate / 2) * exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate / 3)
lemma thirdComparisonConstant_nonneg : 0 ≤ thirdComparisonConstant := by
  unfold thirdComparisonConstant exponentialVolumeBound
  positivity
namespace Profile
variable {R : Chart} (P : Profile R)
theorem fourthCumulant_star (l m k j : Link 4 R.n) (F G H K : C(P.system.Field, ℝ))
    (hFl : DependsOn (P.system.ball 4 l) F) (hGm : DependsOn (P.system.ball 4 m) G)
    (hHk : DependsOn (P.system.ball 4 k) H) (hKj : DependsOn (P.system.ball 4 j) K)
    {A B C D : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B)
    (hH : ∀ x, |H x| ≤ C) (hK : ∀ x, |K x| ≤ D) :
    |fourthCumulant P.system.law 1 F G H K| ≤ 22 * A * B * C * D * Real.exp (updateRate / 2) *
      Real.exp (-(WilsonRegularCovariance.spatialRate / 3) * fourStarLength l m k j) := by
  let : DecidableEq R.region := fun a b => a.instDecidableEq b
  have h := P.system.fourthCumulant_star_budgets P.locality updateRate updateRate_pos
    P.variance_heatBath l m k j F G H K hFl hGm hHk hKj hA hB hC hD hF hG hH hK
  have he : (updateRate / (8 * P.system.range)) / 6 = WilsonRegularCovariance.spatialRate / 3 := by
    change (updateRate / (8 * 4)) / 6 = WilsonRegularCovariance.spatialRate / 3
    unfold WilsonRegularCovariance.spatialRate
    ring
  simpa only [he] using h

/-- Summation over every primitive remainder retains spatial decay of three fixed marks. -/
theorem sum_abs_fourthCumulant_mark_le (l m k : Link 4 R.n) (F G H : C(P.system.Field, ℝ))
    (hFdep : DependsOn (P.system.ball 4 l) F) (hGdep : DependsOn (P.system.ball 4 m) G)
    (hHdep : DependsOn (P.system.ball 4 k) H)
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B) (hH : ∀ x, |H x| ≤ C) :
    (∑ f : Index R.n, |fourthCumulant P.system.law 1 F G H (P.mark f)|) ≤
      thirdComparisonConstant * A * B * C * budget (R := R) *
        Real.exp (-(WilsonRegularCovariance.spatialRate / 3) * (dist l m + dist l k)) := by
  have := P.system.probability
  let D := 22 * A * B * C * budget (R := R) * Real.exp (updateRate / 2) *
    Real.exp (-(WilsonRegularCovariance.spatialRate / 3) * (dist l m + dist l k))
  have hD : 0 ≤ D := by dsimp [D]; positivity [budget_pos R]
  let a := fun i : RootIndex R.n => Real.exp (-(WilsonRegularCovariance.spatialRate / 3) * dist l (origin R.n 0 i))
  have ha (i : RootIndex R.n) : 0 ≤ a i := Real.exp_nonneg _
  have hf (f : Index R.n) : |fourthCumulant P.system.law 1 F G H (P.mark f)| ≤
      D * ∑ i ∈ support R.n f, a i := by
    rcases (support R.n f).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rw [P.mark_zero_of_empty f he]
      simp [fourthCumulant, fourthMoment, expectation_zero, he]
    · have h := P.fourthCumulant_star l m k (origin R.n 0 i) F G H (P.mark f) hFdep hGdep hHdep
        (P.mark_depends f i hi) hA hB hC (budget_pos R) hF hG hH (P.mark_bound f)
      have he : Real.exp (-(WilsonRegularCovariance.spatialRate / 3) * fourStarLength l m k (origin R.n 0 i)) =
          Real.exp (-(WilsonRegularCovariance.spatialRate / 3) * (dist l m + dist l k)) * a i := by
        rw [← Real.exp_add]
        congr 1
        change -(WilsonRegularCovariance.spatialRate / 3) * (dist l m + dist l k + dist l (origin R.n 0 i)) = _
        ring
      rw [he] at h
      exact h.trans ((show 22 * A * B * C * budget (R := R) * Real.exp (updateRate / 2) *
        (Real.exp (-(WilsonRegularCovariance.spatialRate / 3) * (dist l m + dist l k)) * a i) = D * a i by dsimp [D]; ring).le.trans
          (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => ha j) hi) hD))
  have hs := support_sum R.n a ha
  have hv := sum_exp_origins (show 0 < WilsonRegularCovariance.spatialRate / 3 by
    positivity [WilsonRegularCovariance.spatialRate_pos]) R.n 0 l
  norm_num only [SU2WilsonAveragedPressure.noiseMultiplicity, Nat.cast_ofNat] at hv
  calc
    _ ≤ ∑ f : Index R.n, D * ∑ i ∈ support R.n f, a i := sum_le_sum (fun f _ => hf f)
    _ ≤ D * (68 * ∑ i, a i) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs hD
    _ ≤ D * (68 * (49 * exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate / 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) hD
    _ = _ := by dsimp [D, thirdComparisonConstant]; ring
end Profile
end Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
open WilsonRegularCovariance WilsonLocalInsertions StrongCouplingCrossing
open WilsonBoundaryResponse WilsonBlockElimination WilsonLocalResponse WilsonConvexCompletion Set
variable (R : Chart)
theorem thirdCumulant_regular_comparison (l m k : Link 4 R.n)
    (F G H : C((zeroProfile R).system.Field, ℝ))
    (hFdep : DependsOn ((zeroProfile R).system.ball 4 l) F)
    (hGdep : DependsOn ((zeroProfile R).system.ball 4 m) G)
    (hHdep : DependsOn ((zeroProfile R).system.ball 4 k) H)
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B) (hH : ∀ x, |H x| ≤ C) :
    |thirdCumulant (oneProfile R).system.law 1 F G H -
      thirdCumulant (zeroProfile R).system.law 1 F G H| ≤
      thirdComparisonConstant * A * B * C * budget (R := R) *
        Real.exp (-(WilsonRegularCovariance.spatialRate / 3) * (dist l m + dist l k)) := by
  have := referenceMeasure_probability R
  let W := interpolationWeight (interpolationReference R) (interpolationRemainder R)
  let f := fun t => thirdCumulant (referenceMeasure R) (W t) F G H
  let df := fun t => -fourthCumulant (referenceMeasure R) (W t) F G H (interpolationRemainder R)
  have hd (t : ℝ) : HasDerivAt f (df t) t :=
    hasDerivAt_interpolated_thirdCumulant (referenceMeasure R) _ _ F G H t
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖df t‖ ≤
      thirdComparisonConstant * A * B * C * budget (R := R) *
        Real.exp (-(WilsonRegularCovariance.spatialRate / 3) * (dist l m + dist l k)) := by
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    let P := constantProfile R ht'
    have : BorelSpace P.system.Field := (inferInstance : BorelSpace (zeroProfile R).system.Field)
    have : CompactSpace P.system.Field := (inferInstance : CompactSpace (zeroProfile R).system.Field)
    have he : P.system.law = normalizedLaw (referenceMeasure R) (W t) := constantProfile_law R ht'
    have hh := P.sum_abs_fourthCumulant_mark_le l m k F G H hFdep hGdep hHdep hA hB hC hF hG hH
    have := P.system.probability
    have hp : fourthCumulant (referenceMeasure R) (W t) F G H (interpolationRemainder R) =
        ∑ i : Index R.n, fourthCumulant P.system.law 1 F G H (P.mark i) := by
      rw [← fourthCumulant_unit_normalizedLaw (referenceMeasure R) (W t)
        (interpolationWeight_pos _ _ _) F G H (interpolationRemainder R), ← he]
      exact fourthCumulant_sum_right P.system.law 1 F G H univ P.mark
    dsimp only [df]
    rw [norm_neg, Real.norm_eq_abs, hp]
    exact (abs_sum_le_sum_abs _ _).trans hh
  have hc := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  have he1 : (oneProfile R).system.law = normalizedLaw (referenceMeasure R) (W 1) :=
    constantProfile_law R (show |(1 : ℝ)| ≤ 1 by norm_num)
  have he0 : (zeroProfile R).system.law = normalizedLaw (referenceMeasure R) (W 0) :=
    constantProfile_law R (show |(0 : ℝ)| ≤ 1 by norm_num)
  rw [he1, he0, thirdCumulant_unit_normalizedLaw _ _ (interpolationWeight_pos _ _ _) F G H,
    thirdCumulant_unit_normalizedLaw _ _ (interpolationWeight_pos _ _ _) F G H]
  exact hc
end Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
open WilsonRegularCovariance WilsonLocalInsertions WilsonConvexCompletion
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedResolvent
open WilsonBlockGauge WilsonBlockElimination Mettapedia.Analysis.QuadraticCompletion
lemma Profile.jetBudget_pos (R : Chart) (k : ℕ) : 0 < Profile.jetBudget R k := by
  unfold Profile.jetBudget cutoffBudget
  have hb : 0 < R.β := by linarith [R.coupling]
  positivity [R.cutoff_pos, localThirdBudget_pos]

/-- The covariance comparison applies to genuine first and second root derivatives,
with their different powers of the cutoff and all cutoff contacts retained. -/
theorem covariance_jet_comparison (R : Chart) (f g : Index R.n)
    (i j : RootIndex R.n) (hi : i ∈ support R.n f) (hj : j ∈ support R.n g)
    (k h : ℕ) (hk : k ≤ 2) (hh : h ≤ 2)
    (A : Fin k → Tangent R.n) (B : Fin h → Tangent R.n)
    (hA : ∀ a, ‖A a‖ ≤ 1) (hB : ∀ b, ‖B b‖ ≤ 1) :
    |ProbabilityTheory.covariance ((zeroProfile R).jet f k hk A) ((zeroProfile R).jet g h hh B)
        (oneProfile R).system.law -
      ProbabilityTheory.covariance ((zeroProfile R).jet f k hk A) ((zeroProfile R).jet g h hh B)
        (zeroProfile R).system.law| ≤
      responseComparisonConstant * Profile.jetBudget R k * Profile.jetBudget R h * budget (R := R) *
        Real.exp (-(WilsonRegularCovariance.spatialRate / 2) * dist (origin R.n 0 i) (origin R.n 0 j)) :=
  covariance_regular_comparison R _ _ _ _
    ((zeroProfile R).jet_depends f k hk A i hi) ((zeroProfile R).jet_depends g h hh B j hj)
    (Profile.jetBudget_nonneg R k) (Profile.jetBudget_nonneg R h)
    ((zeroProfile R).jet_bound f k hk A hA) ((zeroProfile R).jet_bound g h hh B hB)

theorem thirdCumulant_jet_comparison (R : Chart) (f g v : Index R.n)
    (i j z : RootIndex R.n) (hi : i ∈ support R.n f) (hj : j ∈ support R.n g) (hz : z ∈ support R.n v)
    (k h t : ℕ) (hk : k ≤ 2) (hh : h ≤ 2) (ht : t ≤ 2)
    (A : Fin k → Tangent R.n) (B : Fin h → Tangent R.n) (C : Fin t → Tangent R.n)
    (hA : ∀ a, ‖A a‖ ≤ 1) (hB : ∀ b, ‖B b‖ ≤ 1) (hC : ∀ c, ‖C c‖ ≤ 1) :
    |thirdCumulant (oneProfile R).system.law 1 ((zeroProfile R).jet f k hk A)
        ((zeroProfile R).jet g h hh B) ((zeroProfile R).jet v t ht C) -
      thirdCumulant (zeroProfile R).system.law 1 ((zeroProfile R).jet f k hk A)
        ((zeroProfile R).jet g h hh B) ((zeroProfile R).jet v t ht C)| ≤
      thirdComparisonConstant * Profile.jetBudget R k * Profile.jetBudget R h *
        Profile.jetBudget R t * budget (R := R) *
        Real.exp (-(WilsonRegularCovariance.spatialRate / 3) *
          (dist (origin R.n 0 i) (origin R.n 0 j) + dist (origin R.n 0 i) (origin R.n 0 z))) :=
  thirdCumulant_regular_comparison R _ _ _ _ _ _
    ((zeroProfile R).jet_depends f k hk A i hi) ((zeroProfile R).jet_depends g h hh B j hj)
    ((zeroProfile R).jet_depends v t ht C z hz)
    (Profile.jetBudget_pos R k) (Profile.jetBudget_pos R h) (Profile.jetBudget_pos R t)
    ((zeroProfile R).jet_bound f k hk A hA) ((zeroProfile R).jet_bound g h hh B hB)
    ((zeroProfile R).jet_bound v t ht C hC)
end Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
open WilsonRegularCovariance WilsonLocalInsertions StrongCouplingCrossing
open WilsonBoundaryResponse WilsonLocalResponse
/-- Spatial summability of the complete covariance change, including coincident marks. -/
theorem covariance_comparison_weighted (R : Chart)
    (F : Link 4 R.n → C((zeroProfile R).system.Field, ℝ))
    (hFdep : ∀ l, DependsOn ((zeroProfile R).system.ball 4 l) (F l))
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ l x, |F l x| ≤ B) :
    weightedResponseSeminorm (WilsonRegularCovariance.spatialRate / 4)
      (fun l m => ProbabilityTheory.covariance (F l) (F m) (oneProfile R).system.law -
        ProbabilityTheory.covariance (F l) (F m) (zeroProfile R).system.law) ≤
      responseComparisonConstant * B * B * budget (R := R) *
        exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate / 4) := by
  apply weightedResponseSeminorm_le_of_envelope (WilsonRegularCovariance.spatialRate / 4)
    (WilsonRegularCovariance.spatialRate / 2) _
    (by positivity [responseComparisonConstant_nonneg, budget_pos R])
    (by unfold exponentialVolumeBound; positivity)
    (fun l m => covariance_regular_comparison R l m (F l) (F m) (hFdep l) (hFdep m) hB hB (hF l) (hF m))
  intro l
  rw [show WilsonRegularCovariance.spatialRate / 2 - WilsonRegularCovariance.spatialRate / 4 =
    WilsonRegularCovariance.spatialRate / 4 by ring]
  exact sum_exp_dist_le (by decide : 0 < 4)
    (show 0 < WilsonRegularCovariance.spatialRate / 4 by positivity [WilsonRegularCovariance.spatialRate_pos]) l

theorem covariance_thermal_comparison (R : Chart) (hthermal : R.cutoff = R.p / Real.sqrt R.β)
    (l m : Link 4 R.n) (F G : C((zeroProfile R).system.Field, ℝ))
    (hFdep : DependsOn ((zeroProfile R).system.ball 4 l) F)
    (hGdep : DependsOn ((zeroProfile R).system.ball 4 m) G)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B) :
    |ProbabilityTheory.covariance F G (oneProfile R).system.law -
      ProbabilityTheory.covariance F G (zeroProfile R).system.law| ≤
      responseComparisonConstant * A * B * (WilsonConvexCompletion.localThirdBudget * R.p^3 / Real.sqrt R.β) *
        Real.exp (-(WilsonRegularCovariance.spatialRate / 2) * dist l m) := by
  have h := covariance_regular_comparison R l m F G hFdep hGdep hA hB hF hG
  simpa only [budget, hthermal, thermal_budget (by linarith [R.coupling] : 0 < R.β)] using h
end Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
