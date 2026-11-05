/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularResponse
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedCurvature

/-!
# Actual output curvature on the regular Wilson chart

The fine input chart is frozen at the retained background V0. Only the output
of the actual normalized averaged kernel is rotated. Its score S_l and diagonal
contact C_l satisfy S_l(0)=0 and C_l(0)=s, with s=alpha*beta. The path means
and all ordered products are the existing SU(2) ones. On a chart of radius r<=1,

* |S_l|, |L_l| <= 6*s*r for the genuine linearization L_l;
* |S_l-L_l| <= 18*s*r^2 and |C_l-s| <= 6*s*r.

The full nonlinear profile law and its complete constant, linear and quadratic
reference are normalized on the same product balls. Their score means are
retained. Put eta=WilsonRegularCovariance.spatialRate, Q=exp(updateRate/2),
delta=beta*localThirdBudget*cutoff^3 and C2=responseComparisonConstant. The
output contact-minus-covariance matrix H and reference matrix H0 obey

  |H_lm-H0_lm| <= E*exp(-eta*dist(l,m)/2),
  E=6*s*r+216*s^2*r^3*Q+36*C2*delta*s^2*r^2.

The row seminorm at eta/4 is bounded by E*exponentialVolumeBound(4,eta/4).
At cutoff=r=p/sqrt(beta), alpha in [4,8] gives E/beta <= K(p)/sqrt(beta),
where K(p)=48*p+13824*Q*p^3+2304*C2*localThirdBudget*p^5. These constants
precede volume, admissible retained background, frozen region/exterior and
rotation frames. Diagonal and nearby output links are included.

`outputRatio` is positive and normalized to one at V0; it is not asserted to
have Haar integral one over its output argument. Its genuine negative-log
second derivative is the quadratic form of H. On the agreement chart,
`outputRatio_primitive_integral` identifies the two exact primitive integrals,
including the Wilson action, normalized kernel and logarithmic Haar Jacobian.
The integration region and input coordinates are held fixed under output
rotation. The quadratic reference is a product-ball conditioned quadratic law,
not an unrestricted centered Gaussian replacement.

The final error is relative to link-counting mass. A kinetic-relative error,
the complete later generated kinetic/winding reference, the full-Haar
complement and connected bad-region interfaces are separate obligations.
No positive signed reserve, repeated-scale preservation or dominance of the
frozen RG spatial rate is inferred from this regular-sector comparison.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open MeasureTheory Finset Set Filter
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularOutput
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonSmallField.Spatial
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedRooted
open SU2WilsonAveragedRegional SU2WilsonAveragedBlock SU2WilsonAveragedPaths
open WilsonRegularCovariance WilsonRegularComparison WilsonConditionalThird
open WilsonKernelOutputResponse WilsonGeneratedFisher WilsonBlockElimination
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.Analysis.DirectionalTaylor

/-- The actual ordered-path pairing in fixed input coordinates. -/
def meanPair (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ) (B : Tangent n) : ℝ :=
  ⟪q,mean (rootedChart n V B) l⟫_ℝ
lemma meanPair_smooth (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ) :
    ContDiff ℝ ω (meanPair n V l q) :=
  contDiff_const.inner ℝ (contDiff_mean_rootedChart n V l)
lemma meanPair_zero (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ) :
    meanPair n V l q 0=⟪q,quaternion (V l)⟫_ℝ := by
  simp [meanPair,rootedChart_zero,mean_referenceLift]
lemma meanPair_jet (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ) (hq : ‖q‖≤1)
    (B : Tangent n) (hB : ∀i,‖B i‖≤1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (meanPair n V l q) B‖ ≤ 6^k := by
  let L := innerSL ℝ q
  have hh := L.norm_iteratedFDeriv_comp_left (x:=B) (contDiff_mean_rootedChart n V l).contDiffAt
    (by simp : (k:ℕ∞ω)≤ω)
  have hL : ‖L‖≤1 := by simpa [L] using hq
  exact hh.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
    ((one_mul _).le.trans (rooted_mean_jet_bound n V B hB l k)))

lemma meanPair_first_norm (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ) (hq : ‖q‖≤1)
    (B : Tangent n) (hB : ∀i,‖B i‖≤1) : ‖fderiv ℝ (meanPair n V l q) B‖≤6 := by
  simpa only [norm_iteratedFDeriv_one,pow_one] using meanPair_jet n V l q hq B hB 1

lemma meanPair_linear_bound (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ) (hq : ‖q‖≤1)
    (B : Tangent n) : |fderiv ℝ (meanPair n V l q) 0 B|≤6*‖B‖ := by
  exact ((fderiv ℝ (meanPair n V l q) 0).le_opNorm B).trans
    (mul_le_mul_of_nonneg_right (meanPair_first_norm n V l q hq 0 (by simp)) (norm_nonneg _))

lemma meanPair_difference_bound (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ) (hq : ‖q‖≤1)
    (B : Tangent n) (hB : ‖B‖≤1) : |meanPair n V l q B-meanPair n V l q 0|≤6*‖B‖ := by
  have h := (convex_closedBall (0:Tangent n) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun X _ => (meanPair_smooth n V l q).differentiable (by simp) X)
    (fun X hX => meanPair_first_norm n V l q hq X (fun i =>
      (norm_le_pi_norm X i).trans (by simpa using hX)))
    (by simp : (0:Tangent n)∈Metric.closedBall 0 1)
    (by simpa using hB : B∈Metric.closedBall 0 1)
  simpa only [sub_zero,Real.norm_eq_abs] using h

lemma meanPair_linear_remainder (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ) (hq : ‖q‖≤1)
    (B : Tangent n) (hB : ‖B‖≤1) :
    |meanPair n V l q B-meanPair n V l q 0-fderiv ℝ (meanPair n V l q) 0 B|≤18*‖B‖^2 := by
  have ht (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ∀i,‖(t • B) i‖≤1 := by
    intro i
    simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm B i).trans hB) ht.1).trans
      (by simpa using ht.2)
  have h := quadratic_taylor_remainder_le (meanPair n V l q) (meanPair_smooth n V l q) B
    (K:=36*‖B‖^2) (by
      intro t ht'
      have hb := meanPair_jet n V l q hq (t • B) (ht t ht') 2
      have hn := @ContinuousMultilinearMap.le_opNorm ℝ (Fin 2) (fun _ => Tangent n) ℝ
        inferInstance (fun _=>inferInstance) (fun _=>inferInstance) inferInstance inferInstance inferInstance
        (iteratedFDeriv ℝ 2 (meanPair n V l q) (t • B)) (fun _=>B)
      apply hn.trans
      simp only [prod_const]
      exact mul_le_mul_of_nonneg_right (by norm_num at hb ⊢;exact hb) (sq_nonneg _))
  exact h.trans_eq (by ring)


lemma meanPair_depends (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ)
    (B C : Tangent n) (h : ∀i∈meanSupport n l,B i=C i) :
    meanPair n V l q B=meanPair n V l q C := by
  unfold meanPair rootedChart
  rw [mean_rootedSection_depends n V l _ _ (fun i hi=>congrArg expChart (h i hi))]

lemma meanPair_linear_depends (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ)
    (B C : Tangent n) (h : ∀i∈meanSupport n l,B i=C i) :
    fderiv ℝ (meanPair n V l q) 0 B=fderiv ℝ (meanPair n V l q) 0 C := by
  have he : (fun t : ℝ=>meanPair n V l q (t • B))=(fun t : ℝ=>meanPair n V l q (t • C)) := by
    funext t
    exact meanPair_depends n V l q _ _ (fun i hi=>by simp only [Pi.smul_apply,h i hi])
  have hd (A : Tangent n) : deriv (fun t : ℝ=>meanPair n V l q (t • A)) 0=
      fderiv ℝ (meanPair n V l q) 0 A := by
    have h := iteratedDeriv_line_eq (meanPair n V l q) (meanPair_smooth n V l q) 0 A 0 1
    simpa only [iteratedDeriv_one,zero_add,zero_smul,iteratedFDeriv_one_apply] using h
  rw [←hd B,←hd C,he]

abbrev Space (R : Chart) := R.region → Metric.closedBall (0 : Vector) R.r

def coordinates (R : Chart) (B : Space R) : Tangent R.n :=
  freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B)
lemma continuous_coordinates (R : Chart) : Continuous (coordinates R) :=
  (contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous.comp
    (continuous_closedBallPiInclusion R.r)
lemma coordinates_bound (R : Chart) {r : ℝ} (hr : 0≤r) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (B : Space R) : ‖coordinates R B‖≤r := by
  apply norm_freezeCoordinates_le R.region R.exterior _ hr _ hb
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  exact (by simpa only [closedBallPiInclusion,Metric.mem_closedBall,dist_zero_right,Profile.system] using (B i).property : ‖closedBallPiInclusion R.r B i‖≤R.r).trans hR

lemma coordinates_local (R : Chart) (l : Link 4 R.n) (B C : Space R)
    (h : ∀i∈(zeroProfile R).system.ball 4 l,B i=C i) :
    ∀i∈meanSupport R.n l,coordinates R B i=coordinates R C i := by
  intro i hi
  by_cases hs : i∈R.region
  · have hd := WilsonConditionalCenter.root_factor_distance R.n (.inr l) i hi
    have hm : (⟨i,hs⟩ : R.region)∈(zeroProfile R).system.ball 4 l := by
      rw [SU2WilsonSmallField.Spatial.FiniteRangeGibbs.mem_ball]
      change dist l (SU2WilsonAveragedResolvent.origin R.n 0 i)≤4
      rw [dist_comm]
      exact hd.trans (by norm_num)
    simpa only [coordinates,freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion]
      using congrArg Subtype.val (h ⟨i,hs⟩ hm)
  · simp [coordinates,freezeCoordinates_apply,hs]

def meanMark (R : Chart) (l : Link 4 R.n) (q : ℍ) : C(Space R,ℝ) :=
  ⟨fun B=>meanPair R.n R.retained l q (coordinates R B),
    (meanPair_smooth R.n R.retained l q).continuous.comp (continuous_coordinates R)⟩
def linearMark (R : Chart) (l : Link 4 R.n) (q : ℍ) : C(Space R,ℝ) :=
  ⟨fun B=>fderiv ℝ (meanPair R.n R.retained l q) 0 (coordinates R B),
    (fderiv ℝ (meanPair R.n R.retained l q) 0).continuous.comp (continuous_coordinates R)⟩
lemma meanMark_depends (R : Chart) (l : Link 4 R.n) (q : ℍ) :
    WilsonLocalResponse.DependsOn ((zeroProfile R).system.ball 4 l) (meanMark R l q) := by
  intro B C h
  exact meanPair_depends R.n R.retained l q _ _ (coordinates_local R l B C h)
lemma linearMark_depends (R : Chart) (l : Link 4 R.n) (q : ℍ) :
    WilsonLocalResponse.DependsOn ((zeroProfile R).system.ball 4 l) (linearMark R l q) := by
  intro B C h
  exact meanPair_linear_depends R.n R.retained l q _ _ (coordinates_local R l B C h)

lemma generator_pair_zero (a : Frame) (v : SU2) :
    ⟪generator a*quaternion v,quaternion v⟫_ℝ=0 := by
  rw [Quaternion.inner_def,mul_assoc,Quaternion.self_mul_star]
  have hn : Quaternion.normSq (quaternion v)=1 := by
    rw [Quaternion.normSq_eq_norm_mul_self,norm_quaternion];norm_num
  rw [hn,Quaternion.coe_one,mul_one,generator_re]
lemma generator_norm (a : Frame) (v : SU2) : ‖generator a*quaternion v‖≤1 := by
  simpa only [generator,norm_quaternion,mul_one] using norm_mul_le (quaternion a.val) (quaternion v)

def scoreMark (R : Chart) (l : Link 4 R.n) (a : Frame) : C(Space R,ℝ) :=
  (R.α*R.β) • meanMark R l (generator a*quaternion (R.retained l))
def linearScore (R : Chart) (l : Link 4 R.n) (a : Frame) : C(Space R,ℝ) :=
  (R.α*R.β) • linearMark R l (generator a*quaternion (R.retained l))
def contactMark (R : Chart) (l : Link 4 R.n) : C(Space R,ℝ) :=
  (R.α*R.β) • meanMark R l (quaternion (R.retained l))

lemma scoreMark_actual (R : Chart) (l : Link 4 R.n) (a : Frame) (B : Space R) :
    scoreMark R l a B=WilsonKernelOutputResponse.score (R.α*R.β) a
      (mean (rootedChart R.n R.retained (coordinates R B)) l) (R.retained l) := rfl

lemma scoreMark_bound (R : Chart) {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (l : Link 4 R.n) (a : Frame) (B : Space R) :
    |scoreMark R l a B|≤6*(R.α*R.β)*r := by
  have hs : 0≤R.α*R.β := by nlinarith [R.width_lower,R.coupling]
  have h := meanPair_difference_bound R.n R.retained l (generator a*quaternion (R.retained l)) (generator_norm a (R.retained l)) (coordinates R B)
    ((coordinates_bound R hr hR hb B).trans hr1)
  rw [meanPair_zero,generator_pair_zero,sub_zero] at h
  change |(R.α*R.β)*meanPair R.n R.retained l _ (coordinates R B)|≤_
  rw [abs_mul,abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (coordinates_bound R hr hR hb B) (by norm_num))) hs).trans_eq (by ring)

lemma linearScore_bound (R : Chart) {r : ℝ} (hr : 0≤r) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (l : Link 4 R.n) (a : Frame) (B : Space R) :
    |linearScore R l a B|≤6*(R.α*R.β)*r := by
  have hs : 0≤R.α*R.β := by nlinarith [R.width_lower,R.coupling]
  have h := meanPair_linear_bound R.n R.retained l (generator a*quaternion (R.retained l)) (generator_norm a (R.retained l)) (coordinates R B)
  change |(R.α*R.β)*fderiv ℝ (meanPair R.n R.retained l _) 0 (coordinates R B)|≤_
  rw [abs_mul,abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (coordinates_bound R hr hR hb B) (by norm_num))) hs).trans_eq (by ring)

lemma scoreMark_linear_error (R : Chart) {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (l : Link 4 R.n) (a : Frame) (B : Space R) :
    |scoreMark R l a B-linearScore R l a B|≤18*(R.α*R.β)*r^2 := by
  have hs : 0≤R.α*R.β := by nlinarith [R.width_lower,R.coupling]
  have h := meanPair_linear_remainder R.n R.retained l (generator a*quaternion (R.retained l)) (generator_norm a (R.retained l)) (coordinates R B)
    ((coordinates_bound R hr hR hb B).trans hr1)
  rw [meanPair_zero,generator_pair_zero,sub_zero] at h
  change |(R.α*R.β)*meanPair R.n R.retained l _ (coordinates R B)-
    (R.α*R.β)*fderiv ℝ (meanPair R.n R.retained l _) 0 (coordinates R B)|≤_
  rw [←mul_sub,abs_mul,abs_of_nonneg hs]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (coordinates_bound R hr hR hb B) 2
  exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))) hs).trans_eq (by ring)

lemma contactMark_error (R : Chart) {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (l : Link 4 R.n) (B : Space R) :
    |contactMark R l B-R.α*R.β|≤6*(R.α*R.β)*r := by
  have hs : 0≤R.α*R.β := by nlinarith [R.width_lower,R.coupling]
  have h := meanPair_difference_bound R.n R.retained l _ (by simp : ‖quaternion (R.retained l)‖≤1)
    (coordinates R B) ((coordinates_bound R hr hR hb B).trans hr1)
  rw [meanPair_zero,real_inner_self_eq_norm_sq,norm_quaternion,one_pow] at h
  change |(R.α*R.β)*meanPair R.n R.retained l _ (coordinates R B)-R.α*R.β|≤_
  rw [←mul_one (R.α*R.β)]
  simp only [mul_one]
  have he (x : ℝ) : (R.α*R.β)*x-R.α*R.β=(R.α*R.β)*(x-1) := by ring
  rw [he,abs_mul,abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (coordinates_bound R hr hR hb B) (by norm_num))) hs).trans_eq (by ring)


open _root_.ProbabilityTheory

lemma scoreMark_depends (R : Chart) (l : Link 4 R.n) (a : Frame) :
    WilsonLocalResponse.DependsOn ((zeroProfile R).system.ball 4 l) (scoreMark R l a) := by
  intro B C h
  change (R.α*R.β)*meanMark R l _ B=(R.α*R.β)*meanMark R l _ C
  rw [meanMark_depends R l _ B C h]
lemma linearScore_depends (R : Chart) (l : Link 4 R.n) (a : Frame) :
    WilsonLocalResponse.DependsOn ((zeroProfile R).system.ball 4 l) (linearScore R l a) := by
  intro B C h
  change (R.α*R.β)*linearMark R l _ B=(R.α*R.β)*linearMark R l _ C
  rw [linearMark_depends R l _ B C h]

lemma covariance_bounded (R : Chart) (P : Profile R) (l m : Link 4 R.n)
    (F G : C(Space R,ℝ))
    (hFdep : WilsonLocalResponse.DependsOn (P.system.ball 4 l) F)
    (hGdep : WilsonLocalResponse.DependsOn (P.system.ball 4 m) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (hF : ∀x,|F x|≤A) (hG : ∀x,|G x|≤B) :
    |ProbabilityTheory.covariance F G P.system.law|≤A*B*Real.exp (updateRate/2)*
      Real.exp (-(2*WilsonRegularCovariance.spatialRate)*dist l m) := by
  have := P.system.probability
  have hv (U : C(Space R,ℝ)) (C : ℝ) (hU : ∀x,|U x|≤C) :
      variance U P.system.law≤C^2 := by
    have h := variance_le_sq_of_bounded (ae_of_all P.system.law (fun x=>abs_le.mp (hU x)))
      U.continuous.aemeasurable
    simpa only [sub_neg_eq_add,add_self_div_two] using h
  have h := P.covariance_decay l m F G hFdep hGdep (sq_nonneg A) (sq_nonneg B) (hv F A hF) (hv G B hG)
  dsimp only [Space,Profile.system] at h ⊢
  simpa only [←mul_pow,Real.sqrt_sq (mul_nonneg hA hB)] using h

lemma covariance_score_linear_error (R : Chart) (P : Profile R)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (l m : Link 4 R.n) (a b : Frame) :
    |ProbabilityTheory.covariance (scoreMark R l a) (scoreMark R m b) P.system.law-
      ProbabilityTheory.covariance (linearScore R l a) (linearScore R m b) P.system.law|≤
      216*(R.α*R.β)^2*r^3*Real.exp (updateRate/2)*
        Real.exp (-(2*WilsonRegularCovariance.spatialRate)*dist l m) := by
  have := P.system.probability
  have hs : 0≤R.α*R.β := by nlinarith [R.width_lower,R.coupling]
  have h1 := covariance_bounded R P l m (scoreMark R l a-linearScore R l a) (scoreMark R m b)
    ((scoreMark_depends R l a).sub (linearScore_depends R l a)) (scoreMark_depends R m b)
    (show 0≤18*(R.α*R.β)*r^2 by positivity) (show 0≤6*(R.α*R.β)*r by positivity)
    (scoreMark_linear_error R hr hr1 hR hb l a) (scoreMark_bound R hr hr1 hR hb m b)
  have h2 := covariance_bounded R P l m (linearScore R l a) (scoreMark R m b-linearScore R m b)
    (linearScore_depends R l a) ((scoreMark_depends R m b).sub (linearScore_depends R m b))
    (show 0≤6*(R.α*R.β)*r by positivity) (show 0≤18*(R.α*R.β)*r^2 by positivity)
    (linearScore_bound R hr hR hb l a) (scoreMark_linear_error R hr hr1 hR hb m b)
  have he : ProbabilityTheory.covariance (scoreMark R l a) (scoreMark R m b) P.system.law-
      ProbabilityTheory.covariance (linearScore R l a) (linearScore R m b) P.system.law =
      ProbabilityTheory.covariance (scoreMark R l a-linearScore R l a) (scoreMark R m b) P.system.law+
        ProbabilityTheory.covariance (linearScore R l a) (scoreMark R m b-linearScore R m b) P.system.law := by
    have hsl := P.system.memLp (scoreMark R l a) 2
    have hll := P.system.memLp (linearScore R l a) 2
    have hsm := P.system.memLp (scoreMark R m b) 2
    have hlm := P.system.memLp (linearScore R m b) 2
    dsimp only [Space,Profile.system] at *
    simp only [ContinuousMap.coe_sub]
    rw [covariance_sub_left hsl hll hsm,covariance_sub_right hll hsm hlm]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

def covarianceError (R : Chart) (r : ℝ) : ℝ :=
  216*(R.α*R.β)^2*r^3*Real.exp (updateRate/2)+
    36*responseComparisonConstant*budget (R:=R)*(R.α*R.β)^2*r^2
lemma covarianceError_nonneg (R : Chart) {r : ℝ} (hr : 0≤r) : 0≤covarianceError R r := by
  unfold covarianceError
  positivity [responseComparisonConstant_nonneg,budget_pos R]

theorem covariance_output_comparison (R : Chart)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (l m : Link 4 R.n) (a b : Frame) :
    |ProbabilityTheory.covariance (scoreMark R l a) (scoreMark R m b) (oneProfile R).system.law-
      ProbabilityTheory.covariance (linearScore R l a) (linearScore R m b) (zeroProfile R).system.law|≤
      covarianceError R r*Real.exp (-(WilsonRegularCovariance.spatialRate/2)*dist l m) := by
  have hs : 0≤R.α*R.β := by nlinarith [R.width_lower,R.coupling]
  have h1 := covariance_score_linear_error R (oneProfile R) hr hr1 hR hb l m a b
  have h2 := covariance_regular_comparison R l m (linearScore R l a) (linearScore R m b)
    (linearScore_depends R l a) (linearScore_depends R m b)
    (show 0≤6*(R.α*R.β)*r by positivity) (show 0≤6*(R.α*R.β)*r by positivity)
    (linearScore_bound R hr hR hb l a) (linearScore_bound R hr hR hb m b)
  have he : Real.exp (-(2*WilsonRegularCovariance.spatialRate)*dist l m)≤
      Real.exp (-(WilsonRegularCovariance.spatialRate/2)*dist l m) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg WilsonRegularCovariance.spatialRate_pos.le (dist_nonneg (x:=l) (y:=m))]
  have h1' := h1.trans (mul_le_mul_of_nonneg_left he
    (show 0≤216*(R.α*R.β)^2*r^3*Real.exp (updateRate/2) by positivity))
  exact (abs_sub_le _ _ _).trans ((add_le_add h1' h2).trans_eq (by unfold covarianceError;ring))


lemma contact_expectation_error (R : Chart) (P : Profile R)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (l : Link 4 R.n) :
    |expectation P.system.law 1 (contactMark R l)-R.α*R.β|≤6*(R.α*R.β)*r := by
  have := P.system.probability
  have : BorelSpace P.system.Field := (inferInstance : BorelSpace (Space R))
  have : CompactSpace P.system.Field := (inferInstance : CompactSpace (Space R))
  have h := abs_expectation_le P.system.law 1
    (contactMark R l-ContinuousMap.const (Space R) (R.α*R.β)) (by intro x;norm_num)
    (contactMark_error R hr hr1 hR hb l)
  dsimp only [Space,Profile.system] at *
  rw [expectation_sub] at h
  simpa [expectation] using h

/-- Output contact minus the centered score covariance in the actual regular law. -/
def responseMatrix (R : Chart) (a : Link 4 R.n→Frame) (l m : Link 4 R.n) : ℝ :=
  (if l=m then expectation (oneProfile R).system.law 1 (contactMark R l) else 0)-
    ProbabilityTheory.covariance (scoreMark R l (a l)) (scoreMark R m (a m)) (oneProfile R).system.law
/-- The full quadratic reference law and linearized output scores, with their means retained. -/
def quadraticResponse (R : Chart) (a : Link 4 R.n→Frame) (l m : Link 4 R.n) : ℝ :=
  (if l=m then R.α*R.β else 0)-
    ProbabilityTheory.covariance (linearScore R l (a l)) (linearScore R m (a m)) (zeroProfile R).system.law

def responseError (R : Chart) (r : ℝ) : ℝ := 6*(R.α*R.β)*r+covarianceError R r
lemma responseError_nonneg (R : Chart) {r : ℝ} (hr : 0≤r) : 0≤responseError R r := by
  have hs : 0≤R.α*R.β := by nlinarith [R.width_lower,R.coupling]
  exact add_nonneg (by positivity) (covarianceError_nonneg R hr)

theorem response_comparison (R : Chart)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (a : Link 4 R.n→Frame) (l m : Link 4 R.n) :
    |responseMatrix R a l m-quadraticResponse R a l m|≤
      responseError R r*Real.exp (-(WilsonRegularCovariance.spatialRate/2)*dist l m) := by
  have hc := covariance_output_comparison R hr hr1 hR hb l m (a l) (a m)
  have hs : 0≤R.α*R.β := by nlinarith [R.width_lower,R.coupling]
  unfold responseMatrix quadraticResponse responseError
  by_cases he : l=m
  · subst m
    simp only [ite_true,dist_self,mul_zero,Real.exp_zero,mul_one] at hc ⊢
    have hh := contact_expectation_error R (oneProfile R) hr hr1 hR hb l
    have ht (x y z w : ℝ) : |(x-y)-(z-w)|≤|x-z|+|y-w| := by
      calc
        _=|(x-z)-(y-w)| := by congr 1;ring
        _≤_ := abs_sub _ _
    exact (ht _ _ _ _).trans (add_le_add hh hc)
  · simp only [ite_eq_right he,zero_sub,neg_sub_neg]
    rw [abs_sub_comm]
    exact hc.trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (show 0≤6*(R.α*R.β) by positivity) hr]) (Real.exp_nonneg _))

open WilsonBoundaryResponse SU2WilsonAveragedEntropyLocality

theorem response_comparison_weighted (R : Chart)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (a : Link 4 R.n→Frame) :
    weightedResponseSeminorm (WilsonRegularCovariance.spatialRate/4)
      (fun l m=>responseMatrix R a l m-quadraticResponse R a l m)≤
      responseError R r*exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate/4) := by
  apply weightedResponseSeminorm_le_of_envelope (WilsonRegularCovariance.spatialRate/4)
    (WilsonRegularCovariance.spatialRate/2) _ (responseError_nonneg R hr)
    (by unfold exponentialVolumeBound;positivity)
    (response_comparison R hr hr1 hR hb a)
  intro l
  rw [show WilsonRegularCovariance.spatialRate/2-WilsonRegularCovariance.spatialRate/4=
    WilsonRegularCovariance.spatialRate/4 by ring]
  exact sum_exp_dist_le (by decide : 0<4)
    (show 0<WilsonRegularCovariance.spatialRate/4 by positivity [WilsonRegularCovariance.spatialRate_pos]) l

def thermalResponseConstant (p : ℝ) : ℝ :=
  48*p+13824*Real.exp (updateRate/2)*p^3+
    2304*responseComparisonConstant*WilsonConvexCompletion.localThirdBudget*p^5
lemma thermalResponseConstant_nonneg {p : ℝ} (hp : 0≤p) : 0≤thermalResponseConstant p := by
  unfold thermalResponseConstant
  positivity [responseComparisonConstant_nonneg,WilsonConvexCompletion.localThirdBudget_pos]

lemma responseError_thermal (R : Chart) (hthermal : R.cutoff=R.p/Real.sqrt R.β) :
    responseError R R.cutoff≤R.β*thermalResponseConstant R.p/Real.sqrt R.β := by
  have hb : 0<R.β := by linarith [R.coupling]
  have ha : 0≤R.α := by linarith [R.width_lower]
  have ht : 0<Real.sqrt R.β := Real.sqrt_pos.mpr hb
  have hsq : (Real.sqrt R.β)^2=R.β := Real.sq_sqrt hb.le
  have ha2 : R.α^2≤64 := by nlinarith [R.width_upper]
  unfold responseError covarianceError budget thermalResponseConstant
  rw [hthermal]
  have h1 : 6*(R.α*R.β)*(R.p/Real.sqrt R.β)≤R.β*(48*R.p)/Real.sqrt R.β := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ht.le
    nlinarith [mul_nonneg (show 0≤8-R.α by linarith [R.width_upper])
      (mul_nonneg hb.le R.thermal_nonneg)]
  have he2 : 216*(R.α*R.β)^2*(R.p/Real.sqrt R.β)^3*Real.exp (updateRate/2)=
      (216*R.α^2*R.β*R.p^3*Real.exp (updateRate/2))/Real.sqrt R.β := by
    field_simp
    rw [hsq]
    ring
  have he3 : 36*responseComparisonConstant*(R.β*WilsonConvexCompletion.localThirdBudget*(R.p/Real.sqrt R.β)^3)*
      (R.α*R.β)^2*(R.p/Real.sqrt R.β)^2=
      (36*responseComparisonConstant*WilsonConvexCompletion.localThirdBudget*R.α^2*R.β*R.p^5)/Real.sqrt R.β := by
    have hsq4 : (Real.sqrt R.β)^4=R.β^2 := by nlinarith [sq_nonneg ((Real.sqrt R.β)^2-R.β)]
    field_simp
    rw [hsq4]
    ring
  rw [he2,he3]
  have h2 : 216*R.α^2*R.β*R.p^3*Real.exp (updateRate/2)≤
      R.β*(13824*Real.exp (updateRate/2)*R.p^3) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2)
      (show 0≤216*R.β*R.p^3*Real.exp (updateRate/2) by positivity [R.thermal_nonneg])]
  have h3 : 36*responseComparisonConstant*WilsonConvexCompletion.localThirdBudget*R.α^2*R.β*R.p^5≤
      R.β*(2304*responseComparisonConstant*WilsonConvexCompletion.localThirdBudget*R.p^5) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2)
      (show 0≤36*responseComparisonConstant*WilsonConvexCompletion.localThirdBudget*R.β*R.p^5 by
        positivity [R.thermal_nonneg,responseComparisonConstant_nonneg,WilsonConvexCompletion.localThirdBudget_pos])]
  exact (add_le_add h1 (add_le_add (div_le_div_of_nonneg_right h2 ht.le)
    (div_le_div_of_nonneg_right h3 ht.le))).trans_eq (by ring)


/-- The averaged path means of the fixed input chart. -/
def centers (R : Chart) : C(Space R,Link 4 R.n→ℍ) :=
  ⟨fun B=>mean (rootedChart R.n R.retained (coordinates R B)),by
    apply continuous_pi
    intro l
    exact (contDiff_mean_rootedChart R.n R.retained l).continuous.comp (continuous_coordinates R)⟩

/-- Removing the base output kernel retains every part of the actual input weight. -/
def counterweight (R : Chart) : C(Space R,ℝ) :=
  ⟨fun B=>(productDensity (R.α*R.β) (centers R B) R.retained)⁻¹,by
    have hp : Continuous (fun B : Space R=>(centers R B,R.retained)) :=
      (centers R).continuous.prodMk continuous_const
    have h : Continuous (fun B : Space R=>productDensity (R.α*R.β) (centers R B) R.retained) := by
      convert! (continuous_productDensity (ι:=Link 4 R.n) (R.α*R.β)).comp hp using 1
    exact h.inv₀ (fun _=>(productDensity_pos _ _ _).ne')⟩
lemma counterweight_pos (R : Chart) (B : Space R) : 0<counterweight R B :=
  inv_pos.mpr (productDensity_pos _ _ _)

local instance space_nonempty (R : Chart) : Nonempty (Space R) :=
  ⟨fun _=>⟨0,by simpa only [Metric.mem_closedBall,dist_self] using R.radius_pos.le⟩⟩
local instance output_nonempty (R : Chart) : Nonempty (oneProfile R).system.Field :=
  (inferInstance : Nonempty (Space R))
local instance output_compact (R : Chart) : CompactSpace (oneProfile R).system.Field :=
  (inferInstance : CompactSpace (Space R))
local instance output_borel (R : Chart) : BorelSpace (oneProfile R).system.Field :=
  (inferInstance : BorelSpace (Space R))

local instance output_probability (R : Chart) : IsProbabilityMeasure (oneProfile R).system.law :=
  (oneProfile R).system.probability

/-- The exact output-kernel ratio on a fixed input chart, normalized at its base output. -/
def outputRatio (R : Chart) : C(Field R.n,ℝ) :=
  generatedWeight (X:=Space R) (oneProfile R).system.law (R.α*R.β) (centers R) (counterweight R)
lemma joint_base (R : Chart) :
    (jointDensity (R.α*R.β) (centers R) (counterweight R)).curry R.retained=1 := by
  ext B
  exact inv_mul_cancel₀ (productDensity_pos _ _ _).ne'
lemma outputRatio_base (R : Chart) : outputRatio R R.retained=1 := by
  change (∫B, jointDensity (R.α*R.β) (centers R) (counterweight R) (R.retained,B)
    ∂(oneProfile R).system.law)=1
  have he (B : Space R) : jointDensity (R.α*R.β) (centers R) (counterweight R) (R.retained,B)=1 :=
    congrArg (fun F : C(Space R,ℝ)=>F B) (joint_base R)
  simp only [he,integral_const,probReal_univ,one_smul]

lemma completeScore_base (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    (completeScore (R.α*R.β) (centers R) a c).curry R.retained=
      ∑l,ContinuousMap.const (Space R) (c l)*scoreMark R l (a l) := by
  ext B
  simp only [completeScore,ContinuousMap.curry_apply,ContinuousMap.coe_mk,productScore,
    ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.const_apply]
  rfl
lemma completeContact_base (R : Chart) (c : Link 4 R.n→ℝ) :
    (WilsonConditionalFisher.completeContact (R.α*R.β) (centers R) c).curry R.retained=
      ∑l,ContinuousMap.const (Space R) (c l^2)*contactMark R l := by
  ext B
  simp only [WilsonConditionalFisher.completeContact,ContinuousMap.curry_apply,ContinuousMap.coe_mk,
    productContact,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.const_apply,mul_sum]
  apply sum_congr rfl
  intro l _
  change (R.α*R.β)*(c l^2*SU2WilsonAveragedKernel.pairing (R.retained l) (centers R B l))=
    c l^2*((R.α*R.β)*meanPair R.n R.retained l (quaternion (R.retained l)) (coordinates R B))
  dsimp only [SU2WilsonAveragedKernel.pairing,meanPair,centers,ContinuousMap.coe_mk]
  ring

lemma covariance_scaled (R : Chart) (F G : C(Space R,ℝ)) (a b : ℝ) :
    WilsonBlockElimination.covariance (oneProfile R).system.law 1
      (ContinuousMap.const (Space R) a*F) (ContinuousMap.const (Space R) b*G)=
      a*b*ProbabilityTheory.covariance F G (oneProfile R).system.law := by
  have h := (oneProfile R).system.covariance_unit
    (ContinuousMap.const (Space R) a*F) (ContinuousMap.const (Space R) b*G)
  dsimp only [Space,Profile.system] at h ⊢
  rw [h]
  change ProbabilityTheory.covariance (fun x=>a*F x) (fun x=>b*G x) _=_
  rw [covariance_const_mul_left,covariance_const_mul_right]
  dsimp only [FiniteRangeGibbs.Field,Profile.system] at *
  ring

/-- A genuine output second derivative, with the input chart and its measure fixed. -/
theorem output_curvature_identity (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t R.retained)))) 0=
      ∑l,∑m,c l*c m*responseMatrix R a l m := by
  have h := WilsonGeneratedCurvature.generated_curvature_identity (X:=Space R) (oneProfile R).system.law
    (R.α*R.β) (centers R) (counterweight R) (counterweight_pos R) a c R.retained
  rw [WilsonBlockElimination.project_apply] at h
  have hv : posteriorVariance (X:=Space R) (oneProfile R).system.law (R.α*R.β) (centers R)
      (counterweight R) (counterweight_pos R) a c R.retained=
      WilsonBlockElimination.covariance (oneProfile R).system.law 1
        ((completeScore (R.α*R.β) (centers R) a c).curry R.retained)
        ((completeScore (R.α*R.β) (centers R) a c).curry R.retained) := by
    dsimp only [posteriorVariance,fiberCovariance,ContinuousMap.sub_apply,ContinuousMap.mul_apply]
    simp only [WilsonBlockElimination.project_apply]
    rw [joint_base]
    rfl
  rw [hv,joint_base R,completeContact_base,completeScore_base,expectation_sum,covariance_sum] at h
  simp only [expectation_const_mul,covariance_scaled] at h
  rw [show deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t R.retained)))) 0=
    _ from h]
  simp only [responseMatrix,mul_sub,sum_sub_distrib]
  congr 1
  simp [pow_two]


theorem response_comparison_thermal (R : Chart)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    (a : Link 4 R.n→Frame) :
    weightedResponseSeminorm (WilsonRegularCovariance.spatialRate/4)
      (fun l m=>responseMatrix R a l m-quadraticResponse R a l m)≤
      R.β*(thermalResponseConstant R.p*exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate/4))/Real.sqrt R.β := by
  exact (response_comparison_weighted R R.cutoff_pos.le hr1 hR hb a).trans
    ((mul_le_mul_of_nonneg_right (responseError_thermal R hthermal)
      (by unfold exponentialVolumeBound;positivity)).trans_eq (by ring))

/-- A chosen relative error determines a volume-independent thermal threshold. -/
theorem response_comparison_small (R : Chart)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate/4)/ε)^2≤R.β)
    (a : Link 4 R.n→Frame) :
    weightedResponseSeminorm (WilsonRegularCovariance.spatialRate/4)
      (fun l m=>responseMatrix R a l m-quadraticResponse R a l m)≤ε*R.β := by
  have hpos : 0<R.β := by linarith [R.coupling]
  have ht : 0<Real.sqrt R.β := Real.sqrt_pos.mpr hpos
  have hK : 0≤thermalResponseConstant R.p*exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate/4) :=
    mul_nonneg (thermalResponseConstant_nonneg R.thermal_nonneg) (by unfold exponentialVolumeBound;positivity)
  have hs := Real.sqrt_le_sqrt hβ
  rw [Real.sqrt_sq (div_nonneg hK hε.le)] at hs
  have he := (div_le_iff₀ hε).mp hs
  exact (response_comparison_thermal R hthermal hr1 hR hb a).trans
    ((div_le_iff₀ ht).mpr (by nlinarith [mul_le_mul_of_nonneg_left he hpos.le]))

lemma responseMatrix_symm (R : Chart) (a : Link 4 R.n→Frame) (l m : Link 4 R.n) :
    responseMatrix R a l m=responseMatrix R a m l := by
  unfold responseMatrix
  rw [ProbabilityTheory.covariance_comm]
  by_cases h : l=m
  · subst m;rfl
  · simp [h,Ne.symm h]
lemma quadraticResponse_symm (R : Chart) (a : Link 4 R.n→Frame) (l m : Link 4 R.n) :
    quadraticResponse R a l m=quadraticResponse R a m l := by
  unfold quadraticResponse
  rw [ProbabilityTheory.covariance_comm]
  simp only [eq_comm]

/-- The finite symmetric row bound controls the complete signed quadratic form. -/
lemma quadratic_le_row {ι : Type*} [Fintype ι] (E : ι→ι→ℝ) (hE : ∀i j,E i j=E j i)
    {C : ℝ} (hrow : ∀i,∑j,|E i j|≤C) (c : ι→ℝ) :
    |∑i,∑j,c i*c j*E i j|≤C*∑i,c i^2 := by
  have he (i j : ι) : |c i*c j*E i j|≤((c i)^2+(c j)^2)/2*|E i j| := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_mul]
    nlinarith [sq_nonneg (|c i|-|c j|),sq_abs (c i),sq_abs (c j)]
  have hc (i : ι) : (∑j,|E i j|)*c i^2≤C*c i^2 :=
    mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  calc
    _≤∑i,∑j,|c i*c j*E i j| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>abs_sum_le_sum_abs _ _))
    _≤∑i,∑j,((c i)^2+(c j)^2)/2*|E i j| :=sum_le_sum (fun i _=>sum_le_sum (fun j _=>he i j))
    _=∑i,(∑j,|E i j|)*c i^2 := by
      simp only [add_div,add_mul,sum_add_distrib]
      have hh : (∑i,∑j,c j^2/2*|E i j|)=(∑i,∑j,c i^2/2*|E i j|) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rw [hE j i]
      rw [hh,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [←mul_sum]
      ring
    _≤∑i,C*c i^2 :=sum_le_sum (fun i _=>hc i)
    _=C*∑i,c i^2 := (mul_sum _ _ _).symm

/-- The regular output Hessian differs from the full quadratic response by a
spatially summable counting-mass error. No kinetic-relative reserve is inferred. -/
theorem output_curvature_comparison (R : Chart)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    |deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t R.retained)))) 0-
      ∑l,∑m,c l*c m*quadraticResponse R a l m|≤
      responseError R r*exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate/4)*(∑l,c l^2) := by
  rw [output_curvature_identity,←sum_sub_distrib]
  simp only [←sum_sub_distrib,←mul_sub]
  apply quadratic_le_row
  · intro l m
    rw [responseMatrix_symm R a l m,quadraticResponse_symm R a l m]
  · intro l
    have h := ((weightedResponseRow_le 0 l _).trans
      (weightedResponseSeminorm_mono_rate (show 0≤WilsonRegularCovariance.spatialRate/4 by positivity [WilsonRegularCovariance.spatialRate_pos]) _)).trans
        (response_comparison_weighted R hr hr1 hR hb a)
    simpa only [weightedResponseRow_apply,zero_mul,Real.exp_zero,one_mul] using h


/-- The product of normalized coordinate-ball measures used by the chart. -/
def chartReference (R : Chart) : Measure (Space R) :=
  Measure.pi (fun _ : R.region=>closedBallProbability (E:=Vector) R.r)

lemma primitive_logWeight (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) (B : Space R) :
    (oneProfile R).system.logWeight B=
      -WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (coordinates R B) := by
  change -(oneProfile R).hamiltonian (closedBallPiInclusion R.r B)=_
  rw [oneProfile_hamiltonian]
  apply congrArg Neg.neg
  exact WilsonConvexCompletion.completedHamiltonian_agrees R.n R.β R.α R.cutoff_pos R.retained _
    (coordinates_bound R (by linarith [R.cutoff_pos]) hr hb B)

/-- Exact agreement includes the normalized output kernel and logarithmic Haar
Jacobian. The region and exterior are frozen, not discarded. -/
theorem compact_law_eq_primitive (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) :
    (oneProfile R).system.law=(chartReference R).tilted
      (fun B=>-WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (coordinates R B)) := by
  apply tilted_congr
  exact ae_of_all _ (primitive_logWeight R hr hb)

lemma outputRatio_integral (R : Chart) (V : Field R.n) :
    outputRatio R V=∫B : Space R,productDensity (R.α*R.β) (centers R B) V/
      productDensity (R.α*R.β) (centers R B) R.retained ∂(oneProfile R).system.law := by
  change (∫B : Space R, (productDensity (R.α*R.β) (centers R B) R.retained)⁻¹*
    productDensity (R.α*R.β) (centers R B) V ∂(oneProfile R).system.law)=_
  dsimp only [Profile.system,FiniteRangeGibbs.Field]
  apply integral_congr_ae
  exact ae_of_all _ (fun B=>by dsimp only;rw [div_eq_mul_inv,mul_comm])

/-- The output ratio is precisely the ratio of primitive chart integrals;
all input coordinates and their integration domain remain fixed. -/
theorem outputRatio_primitive_integral (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) (V : Field R.n) :
    outputRatio R V=
      (∫B,Real.exp (-WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (coordinates R B))*
        (productDensity (R.α*R.β) (centers R B) V/productDensity (R.α*R.β) (centers R B) R.retained)
        ∂chartReference R)/
      (∫B,Real.exp (-WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (coordinates R B)) ∂chartReference R) := by
  rw [outputRatio_integral,compact_law_eq_primitive R hr hb]
  dsimp only [Profile.system,FiniteRangeGibbs.Field]
  rw [integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div]


lemma outputRatio_pos (R : Chart) (V : Field R.n) : 0<outputRatio R V :=
  WilsonKernelTransport.generated_pos (X:=Space R) (oneProfile R).system.law volume
    (outputKernel (R.α*R.β) (centers R)) (counterweight R) (counterweight_pos R) V

/-- An explicit thermal threshold makes the actual regular output-curvature
error arbitrarily small relative to beta times link-counting mass. -/
theorem output_curvature_small (R : Chart)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate/4)/ε)^2≤R.β)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    |deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t R.retained)))) 0-
      ∑l,∑m,c l*c m*quadraticResponse R a l m|≤ε*R.β*(∑l,c l^2) := by
  rw [output_curvature_identity,←sum_sub_distrib]
  simp only [←sum_sub_distrib,←mul_sub]
  apply quadratic_le_row
  · intro l m
    rw [responseMatrix_symm R a l m,quadraticResponse_symm R a l m]
  · intro l
    have h := ((weightedResponseRow_le 0 l _).trans
      (weightedResponseSeminorm_mono_rate (show 0≤WilsonRegularCovariance.spatialRate/4 by positivity [WilsonRegularCovariance.spatialRate_pos]) _)).trans
        (response_comparison_small R hthermal hr1 hR hb hε hβ a)
    simpa only [weightedResponseRow_apply,zero_mul,Real.exp_zero,one_mul] using h

end Mettapedia.QuantumTheory.YangMills.WilsonRegularOutput
