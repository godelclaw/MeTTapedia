/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonLogChartContact
import Mettapedia.QuantumTheory.YangMills.WilsonRegularCurrent
import Mettapedia.QuantumTheory.YangMills.WilsonRegularCurved

/-!
# The next regular Wilson conditional Hessian throughout its logarithmic chart

The generated prior of `WilsonRegularCurrent` is kept unchanged. Its next
root-coordinate density contains the actual normalized averaged kernel and
the exact logarithmic Haar Jacobian. The full root-Haar normalizer is kept;
it contributes a constant in the input coordinates. Tree variables remain
fixed, so this identity is not a gauge reduction of the unconditioned law.

For p>=0 and epsilon>0, `chartThreshold p epsilon` is chosen before the
volume, retained field, exterior and tangent directions. If beta exceeds
this threshold, delta is in [4,8], s=delta*beta, and the cutoff, twice the
input radius, exterior and next logarithms are at most p/sqrt(beta), then
`normalized_chart_lower_thermal` proves

  D2[-log(chartDensity/normalizer)](B)[A,A]
    >= Schur(V0,v) + delta*beta*norm(Q_V A)^2 - epsilon*beta*mass(A).

Here v is the actual left velocity of exp(B+t*A)*V0. All inherited Chart
hypotheses remain, including its own thermal parameter and retained
curvature bound; that parameter is not silently identified with p.
Primitive first-input integral agreement retains radius/exterior<=cutoff/2.

The kernel variation costs 1769472*s*r*mass(A); its radial normalizer and
Haar terms cost at most (4194304+64*exp(2))*mass(A). The prior coordinate
contact is the already proved 224*p^2*mass(A). All terms are absorbed by
an explicit threshold independent of volume.

`generatedQuadratic_chart_change` proves that replacing v by the raw log
tangent changes twice the covariant generated quadratic form by at most
32*r*mass(A). This uses the orthogonal-projection norm bound and retains
noncommutative multiplication order. `normalized_covariant_chart_lower`
therefore compares the actual Hessian with the generated covariant row
minimum plus the next soft-block square, retaining both curvature and
coordinate debits explicitly. It does not identify that row minimum with
the current nonlinear kinetic/winding interaction.

For flat retained V, including nontrivial flat holonomies, the existing
Gaussian gap gives `normalized_flat_chart_reserve`: at beta>=flatThreshold p,

  D2[-log(chartDensity/normalizer)](B)[A,A]
    >= 2*gamma*beta*mass(A),  gamma=1/(589896*pi^2).

This holds throughout the stated logarithmic chart for the same prior.
It is not an all-background reserve, all-depth preservation, a normalized
local source estimate or full-Haar reconstruction. Gauge-compatible chart
assembly, source-dependent minima and connected bad interfaces remain
separate obligations. No additive coupling shift follows from this bound.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion ContDiff Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentChart
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedRooted SU2WilsonAveragedBlock
open SU2WilsonAveragedSmallFieldHessian WilsonCycleResponse SU2WilsonAveragedHaarHistory
open WilsonRegularCovariance WilsonRegularComparison WilsonRegularOutput WilsonRegularSchur
open WilsonFixedChartSchur StrongCouplingCrossing WilsonConditionalThird WilsonGeneratedFisher
open WilsonLogChartContact WilsonRegularCurrent WilsonFlatGaussianSources WilsonFlatKineticElimination
open SU2WilsonAveragedNormalizer SU2WilsonAveragedRootedHistory SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHessian SU2WilsonAveragedClassical WilsonKernelOutputResponse
open WilsonFlatKineticComparison WilsonRegularKinetic
open WilsonBlockGauge WilsonDyadicGeometry SU2WilsonAveragedPaths SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedNormalizerHessian
open Mettapedia.ProbabilityTheory.LogConcave

lemma soft_chart_second_change (n : ℕ) (V : Field n) (B A : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    |deriv (deriv (fun t : ℝ=>softPenalty V (rootedChart n V (B+t • A)))) 0-
      countingMass (rootBlockL n V A)|≤1769472*r*SU2HaarLaplace.coordinateMass A := by
  have hh := relative_fixedChart_ray n 0 V B A hr (by linarith) hB
  have h := historyPenalty_hessian_variation n 0
    (fun t=>fixedChart n 0 V (B+t • A)) (fixedRay n 0 V A)
    (fixedAmplitudes n 0 (fun i=>3*‖A i‖)) (fun _=>V) (fun _=>V) (fun _=>0)
    (by positivity : 0≤3*r) (by linarith : 3*r≤1/22) hh
    (fun l=>(RelativeUnitCurveJet.const (V l) 0).mono_distance (by positivity : 0≤3*r))
    (aligned_fixedRay n 0 V A)
  have hmass := fixedAmplitudes_three_mass n 0 A
  change MaxwellAveragedGap.mass (fixedAmplitudes n 0 (fun i=>3*‖A i‖))=
    9*SU2HaarLaplace.coordinateMass A at hmass
  change |deriv (deriv (fun t : ℝ=>softPenalty V (rootedChart n V (B+t • A)))) 0-
    deriv (deriv (fun t : ℝ=>softPenalty V (rootedChart n V (t • A)))) 0|≤_ at h
  rw [softRay_second] at h
  dsimp only [historyAmplitudeMass,finestAmplitude] at h
  rw [hmass] at h
  simp only [MaxwellAveragedGap.mass,zero_pow (by decide : 2≠0),sum_const_zero] at h
  convert h using 1
  ring

lemma soft_chart_regular (n : ℕ) (V : Field n) (B A : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (fun t : ℝ=>softPenalty V (rootedChart n V (B+t • A))) 0 := by
  have hh := relative_fixedChart_ray n 0 V B A hr (by linarith) hB
  exact (historyPenalty_pair_regular n 0 _ _ _ (fun _=>V) (fun _=>V) (fun _=>0)
    (by positivity : 0≤3*r) (by linarith : 3*r≤1/22) hh
    (fun l=>(RelativeUnitCurveJet.const (V l) 0).mono_distance (by positivity : 0≤3*r))
    (aligned_fixedRay n 0 V A)).1

lemma normalizer_chart_second_bound (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (B A : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    |deriv (deriv (fun t : ℝ=>historyNormalizerRemainder n s 0
      (fixedChart n 0 V (B+t • A)))) 0|≤4194304*SU2HaarLaplace.coordinateMass A := by
  have hh := relative_fixedChart_ray n 0 V B A hr (by linarith) hB
  have hc := hh.wellCentered (by positivity) (by linarith : 3*r≤1/22)
    (fun _=>V) (aligned_fixedRay n 0 V A)
  have h := historyNormalizerRemainder_second_bound n hs 0 _ hh.smooth_left hc
  have hm := hh.jetMass_le
  rw [fixedAmplitudes_three_mass] at hm
  have hM : 0≤SU2HaarLaplace.coordinateMass A := sum_nonneg (fun _ _=>sq_nonneg _)
  exact h.trans (by linarith only [hm,hM])

def kernelHaar (n : ℕ) (s : ℝ) (V : Field n) (X : Tangent n) : ℝ :=
  (∑l,relativeKernelCost s (mean (rootedChart n V X) l) (V l))+∑i,haarPotential (X i)

lemma kernelHaar_chart_lower (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (B A : Tangent n)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    s*countingMass (rootBlockL n V A)-
      (1769472*s*r+4194304+64*Real.exp 2)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>kernelHaar n s V (B+t • A))) 0 := by
  let N (t : ℝ) := historyNormalizerRemainder n s 0 (fixedChart n 0 V (B+t • A))
  have hh := relative_fixedChart_ray n 0 V B A hr (by linarith) hB
  have hn : ContDiffAt ℝ 2 N 0 := contDiffAt_historyNormalizerRemainder n s 0 _ hh.smooth_left
    (hh.wellCentered (by positivity) (by linarith : 3*r≤1/22) (fun _=>V) (aligned_fixedRay n 0 V A))
  have hp := soft_chart_regular n V B A hr hrsmall hB
  have hJ (i : RootIndex n) := haarPotential_ray_regular ((hB i).trans (by linarith)) (A i)
  have he : (fun t : ℝ=>kernelHaar n s V (B+t • A))=
      fun t=>s*softPenalty V (rootedChart n V (B+t • A))+N t+∑i,haarPotential (B i+t • A i) := by
    funext t
    simp only [kernelHaar,relativeKernelCost_eq,sum_add_distrib,←mul_sum,Pi.add_apply,Pi.smul_apply,N]
    rfl
  rw [he,deriv_deriv_add_of_contDiffAt ((contDiffAt_const.mul hp).add hn)
    (ContDiffAt.sum (fun i _=>hJ i)),deriv_deriv_add_of_contDiffAt (contDiffAt_const.mul hp) hn,
    deriv2_const_mul,deriv2_sum _ hJ]
  have hP := mul_le_mul_of_nonneg_left (abs_le.mp (soft_chart_second_change n V B A hr hrsmall hB)).1 hs
  have hN := (abs_le.mp (normalizer_chart_second_bound n hs V B A hr hrsmall hB)).1
  have hsum := sum_le_sum (fun i (_ : i∈(univ : Finset (RootIndex n)))=>
    (abs_le.mp (haarPotential_ray_second_bound ((hB i).trans (by linarith)) (A i))).1)
  rw [sum_neg_distrib,←mul_sum,←neg_mul] at hsum
  change -(64*Real.exp 2)*SU2HaarLaplace.coordinateMass A≤_ at hsum
  dsimp only [N] at *
  nlinarith only [hP,hN,hsum]

private def fieldCastL {n m : ℕ} (h : n=m) : (Link 4 n→Vector)→ₗ[ℝ](Link 4 m→Vector) := by
  subst m
  exact LinearMap.id

private lemma fieldCastL_apply {n m : ℕ} (h : n=m) (B : Link 4 n→Vector) :
    fieldCastL h B=h ▸ B := by
  subst m
  rfl

private lemma fieldCastL_mass {n m : ℕ} (h : n=m) (B : Link 4 n→Vector) :
    (∑l,‖fieldCastL h B l‖^2)=∑l,‖B l‖^2 := by
  subst m
  rfl

def rootChartL (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) :
    Tangent n→L[ℝ](Link 4 R.n→Vector) :=
  ((fieldCastL hn.symm).comp (rootVectorL n)).toContinuousLinearMap

lemma rootChartL_apply (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (X : Tangent n) :
    rootChartL R hn X=hn.symm ▸ rootVectorL n X := by
  exact fieldCastL_apply hn.symm (rootVectorL n X)

lemma rootChartL_mass (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (X : Tangent n) :
    (∑l,‖rootChartL R hn X l‖^2)=SU2HaarLaplace.coordinateMass X := by
  exact (fieldCastL_mass hn.symm (rootVectorL n X)).trans (rootVectorL_mass n X)

private lemma coarseRay_one (n : ℕ) (V : Field n) (X : Link 4 n→Vector) :
    WilsonHaarSchurResponse.coarseRay n V X 1=(fun l=>expChart (X l)*V l) := by
  funext l
  change expChart (1 • vectorL (imaginary (X l)))*V l=_
  rw [vectorL_imaginary,one_smul]

lemma prior_chart (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (V : Field n)
    (hbase : hn ▸ R.retained=referenceLift V) (X : Tangent n) :
    prior R hn (rootedChart n V X)=outputRatio R (chartField R (rootChartL R hn X)) := by
  have h:=prior_ray R hn V hbase X 1
  rw [one_smul,←rootChartL_apply R hn X,coarseRay_one] at h
  exact h

lemma prior_chart_smooth (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (V : Field n)
    (hbase : hn ▸ R.retained=referenceLift V) :
    ContDiff ℝ 2 (fun X : Tangent n=>-Real.log (prior R hn (rootedChart n V X))) := by
  simp_rw [prior_chart R hn V hbase]
  exact (logOutput_smooth R R.retained).comp (rootChartL R hn).contDiff

lemma prior_chart_hessian (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (V : Field n)
    (hbase : hn ▸ R.retained=referenceLift V) (B A : Tangent n) :
    deriv (deriv (fun t : ℝ=>-Real.log (prior R hn (rootedChart n V (B+t • A))))) 0=
      fderiv ℝ (fderiv ℝ (pullback (fun U=>-Real.log (outputRatio R U)) R.retained))
        (rootChartL R hn B) (rootChartL R hn A) (rootChartL R hn A) := by
  simp_rw [prior_chart R hn V hbase,map_add,map_smul]
  exact deriv2_ray (logOutput_smooth R R.retained) (rootChartL R hn B) (rootChartL R hn A) 0 |>.trans (by simp)

lemma rootVectorL_bound (n : ℕ) {r : ℝ} (hr : 0≤r) (X : Tangent n)
    (hX : ∀i,‖X i‖≤r) (l : Link 4 (doubleIndex n)) : ‖rootVectorL n X l‖≤r := by
  obtain ⟨e,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases e with (k|k)|k
  all_goals change ‖vectorL (rootJet n X _)‖≤r
  all_goals simp only [rootJet,WilsonConditionalCoercivity.rootedExtension,Equiv.symm_apply_apply]
  · simpa only [map_zero,norm_zero] using hr
  · simpa only [vectorL_imaginary] using hX (.inl k)
  · split_ifs with h
    · simpa only [map_zero,norm_zero] using hr
    · simpa only [vectorL_imaginary] using hX (.inr ⟨k,h⟩)

private lemma fieldCastL_bound {n m : ℕ} (h : n=m) (B : Link 4 n→Vector) {r : ℝ}
    (hB : ∀l,‖B l‖≤r) : ∀l,‖fieldCastL h B l‖≤r := by
  subst m
  exact hB

lemma rootChartL_bound (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {r : ℝ} (hr : 0≤r) (X : Tangent n) (hX : ∀i,‖X i‖≤r) :
    ∀l,‖rootChartL R hn X l‖≤r :=
  fieldCastL_bound hn.symm (rootVectorL n X) (rootVectorL_bound n hr X hX)

lemma kernelHaar_chart_regular (n : ℕ) (s : ℝ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤1) :
    ContDiffAt ℝ 2 (fun t : ℝ=>kernelHaar n s V (B+t • A)) 0 := by
  have hk : ContDiff ℝ 2 (fun X : Tangent n=>∑l,relativeKernelCost s (mean (rootedChart n V X) l) (V l)) := by
    apply ContDiff.sum
    intro l _
    exact ((analytic_relativeKernelCost s (V l)).comp (contDiff_mean_rootedChart n V l)).of_le (by norm_num)
  have hc : ContDiff ℝ 2 (fun t : ℝ=>B+t • A) := by fun_prop
  exact (hk.comp hc).contDiffAt.add (ContDiffAt.sum (fun i _=>haarPotential_ray_regular (hB i) (A i)))

lemma hamiltonian_chart_split (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤1) :
    deriv (deriv (fun t : ℝ=>hamiltonian R hn s V (B+t • A))) 0=
      fderiv ℝ (fderiv ℝ (pullback (fun U=>-Real.log (outputRatio R U)) R.retained))
        (rootChartL R hn B) (rootChartL R hn A) (rootChartL R hn A)+
      deriv (deriv (fun t : ℝ=>kernelHaar n s V (B+t • A))) 0 := by
  have hp := (prior_chart_smooth R hn V hbase).comp
    (show ContDiff ℝ 2 (fun t : ℝ=>B+t • A) by fun_prop)
  dsimp only [Function.comp_def] at hp
  change deriv (deriv (fun t : ℝ=>-Real.log (prior R hn (rootedChart n V (B+t • A)))+
    kernelHaar n s V (B+t • A))) 0=_
  rw [deriv_deriv_add_of_contDiffAt hp.contDiffAt (kernelHaar_chart_regular n s V B A hB),
    prior_chart_hessian R hn V hbase]

theorem hamiltonian_chart_lower {p ε : ℝ} (hp : 0≤p) (hε : 0<ε)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {s : ℝ} (hs : 0≤s)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hβ : fixedChartThreshold p ε≤R.β) (hsmall : p/Real.sqrt R.β≤1/66)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤p/Real.sqrt R.β)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (ha : outputTangent R a c=WilsonCycleSecondResponse.velocity
      (chartCurve R (rootChartL R hn B) (rootChartL R hn A)) 0) :
    schur R a c+s*countingMass (rootBlockL n V A)-
      (ε*R.β+224*p^2+1769472*s*(p/Real.sqrt R.β)+4194304+64*Real.exp 2)*
        SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>hamiltonian R hn s V (B+t • A))) 0 := by
  have hr : 0≤p/Real.sqrt R.β := div_nonneg hp (Real.sqrt_nonneg _)
  have hB1 (i : RootIndex n) : ‖B i‖≤1 := (hB i).trans (hsmall.trans (by norm_num))
  have hp' := logOutput_hessian_lower_thermal hp hε R hβ hcutoff hradius hb
    (rootChartL R hn B) (rootChartL R hn A) (rootChartL_bound R hn hr B hB) a c ha
  rw [rootChartL_mass] at hp'
  have hk := kernelHaar_chart_lower n hs V B A hr hsmall hB
  rw [hamiltonian_chart_split R hn s V hbase B A hB1]
  linarith only [hp',hk]

lemma normalized_chart_second (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (B A : Tangent n) (hB : B∈logDomain (RootIndex n)) :
    deriv (deriv (fun t : ℝ=>-Real.log
      (chartDensity R hn s V (B+t • A)/normalizer R hn s V))) 0=
      deriv (deriv (fun t : ℝ=>hamiltonian R hn s V (B+t • A))) 0 := by
  have hd : IsOpen (logDomain (RootIndex n)) := isOpen_set_pi Set.finite_univ (fun _ _=>Metric.isOpen_ball)
  have hc : Continuous (fun t : ℝ=>B+t • A) := by fun_prop
  have hc0 : Tendsto (fun t : ℝ=>B+t • A) (𝓝 0) (𝓝 B) := by
    simpa only [zero_smul,add_zero] using hc.tendsto (0:ℝ)
  have he : ∀ᶠt : ℝ in 𝓝 0,B+t • A∈logDomain (RootIndex n) :=
    hc0.eventually (hd.mem_nhds hB)
  have heq : (fun t : ℝ=>-Real.log
      (chartDensity R hn s V (B+t • A)/normalizer R hn s V))=ᶠ[𝓝 (0:ℝ)]
      (fun t : ℝ=>hamiltonian R hn s V (B+t • A)+
        (Real.log (normalizer R hn s V)-
          (Fintype.card (Link 4 n):ℝ)*Real.log (SU2WilsonAveragedKernel.rho s (1:ℍ) 1))) := by
    filter_upwards [he] with t ht
    rw [Real.log_div (chartDensity_pos R hn s V ht).ne'
      (normalizer_pos R hn s V).ne',hamiltonian_log_density R hn s V ht]
    ring
  rw [heq.deriv.deriv_eq,deriv_add_const']

def chartConstant : ℝ :=4194304+64*Real.exp 2
lemma chartConstant_pos : 0<chartConstant := by unfold chartConstant;positivity

def chartThreshold (p ε : ℝ) : ℝ :=
  max (fixedChartThreshold p (ε/2))
    (max ((66*p)^2) (max ((4*14155776*p/ε)^2) (4*(224*p^2+chartConstant)/ε)))

lemma chartThreshold_positive (p ε : ℝ) : 0<chartThreshold p ε := by
  apply lt_of_lt_of_le (show 0<(1:ℝ) by norm_num)
  exact (le_max_left _ _).trans (le_max_left _ _)

lemma thermal_chart_budget {p ε β δ : ℝ} (hp : 0≤p) (hε : 0<ε) (hβ0 : 0<β)
    (hδ8 : δ≤8) (hβ : chartThreshold p ε≤β) :
    p/Real.sqrt β≤1/66 ∧
    (ε/2)*β+224*p^2+1769472*(δ*β)*(p/Real.sqrt β)+4194304+64*Real.exp 2≤ε*β := by
  have hfloor := (le_max_of_le_right (le_max_left _ _)).trans hβ
  have hrate := (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hβ
  have hconst := (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans hβ
  change (66*p)^2≤β at hfloor
  change (4*14155776*p/ε)^2≤β at hrate
  change 4*(224*p^2+chartConstant)/ε≤β at hconst
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hs2 := Real.sq_sqrt hβ0.le
  have hf : 66*p≤Real.sqrt β := by nlinarith only [hfloor,hs2,hs.le,hp]
  have hr : 4*14155776*p/ε≤Real.sqrt β := by
    have hn : 0≤4*14155776*p/ε := by positivity
    nlinarith only [hrate,hs2,hs.le,hn]
  have hr' := (div_le_iff₀ hε).mp hr
  have hconst' := (div_le_iff₀ hε).mp hconst
  have hwidth := mul_le_mul_of_nonneg_right hδ8 (show 0≤1769472*β*(p/Real.sqrt β) by positivity)
  have hrate' : 4*14155776*β*(p/Real.sqrt β)≤ε*β := by
    apply (le_of_eq (show 4*14155776*β*(p/Real.sqrt β)=
      (4*14155776*p)*(β/Real.sqrt β) by ring)).trans
    have hh := mul_le_mul_of_nonneg_right hr' (show 0≤β/Real.sqrt β by positivity)
    exact hh.trans_eq (by field_simp)
  constructor
  · apply (div_le_iff₀ hs).mpr
    nlinarith only [hf]
  · unfold chartConstant at hconst'
    nlinarith only [hwidth,hrate',hconst']

theorem normalized_chart_lower_thermal {p ε : ℝ} (hp : 0≤p) (hε : 0<ε)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hβ : chartThreshold p ε≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤p/Real.sqrt R.β)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (ha : outputTangent R a c=WilsonCycleSecondResponse.velocity
      (chartCurve R (rootChartL R hn B) (rootChartL R hn A)) 0) :
    schur R a c+(δ*R.β)*countingMass (rootBlockL n V A)-ε*R.β*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>-Real.log
        (chartDensity R hn (δ*R.β) V (B+t • A)/normalizer R hn (δ*R.β) V))) 0 := by
  have hβ0 : 0<R.β := by linarith [R.coupling]
  have hδ0 : 0≤δ := by linarith
  have hbgt := thermal_chart_budget hp hε hβ0 hδ8 hβ
  have hDom : B∈logDomain (RootIndex n) := by
    intro i _
    rw [Metric.mem_ball,dist_zero_right]
    exact ((hB i).trans hbgt.1).trans_lt (by linarith [Real.two_le_pi])
  rw [normalized_chart_second R hn (δ*R.β) V B A hDom]
  have hh := hamiltonian_chart_lower hp (half_pos hε) R hn (mul_nonneg hδ0 hβ0.le) V hbase
    ((le_max_left _ _).trans hβ) hbgt.1 hcutoff hradius hb B A hB a c ha
  have hm : 0≤SU2HaarLaplace.coordinateMass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_right hbgt.2 hm
  linarith only [hh,ht]

lemma expChart_first_zero (A : Vector) :
    fderiv ℝ (fun X : Vector=>quaternion (expChart X)) 0 A=imaginary A := by
  have hd : HasDerivAt (fun u : ℝ=>quaternion (expChart (u • A))) (imaginary A) 0 := by
    simpa only [quaternion_expChart,map_smul,zero_smul,NormedSpace.exp_zero,one_mul] using
      hasDerivAt_exp_smul_const (imaginary A) (0:ℝ)
  have he := deriv_ray (contDiff_quaternion_expChart.differentiable (by simp)) (0:Vector) A 0
  simp only [zero_add,zero_smul,add_zero] at he
  rw [←he]
  exact hd.deriv

lemma chartCurve_velocity_eq (R : Chart) (B A : Link 4 R.n→Vector) (l : Link 4 R.n) :
    WilsonCycleSecondResponse.velocity (chartCurve R B A) 0 l=
      vectorL ((fderiv ℝ (fun X : Vector=>quaternion (expChart X)) (B l) (A l))*
        star (quaternion (expChart (B l)))) := by
  have hc : ContDiff ℝ 2 (fun t : ℝ=>quaternion (expChart (B l+t • A l))) :=
    (contDiff_quaternion_expChart.of_le (by norm_num)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd := (((hc.differentiable (by norm_num)) 0).hasDerivAt.mul_const
    (quaternion (R.retained l))).deriv
  simp only [WilsonCycleSecondResponse.velocity,chartCurve,quaternion_mul]
  rw [hd,deriv_ray (contDiff_quaternion_expChart.differentiable (by simp)),zero_smul,add_zero,
    SU2WilsonAveragedLinearization.quaternion_inv_star,quaternion_mul,star_mul]
  have hn : quaternion (R.retained l)*star (quaternion (R.retained l))=1 := by
    rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,norm_quaternion]
    norm_num
  rw [show ∀a b : ℍ,(a*quaternion (R.retained l))*(star (quaternion (R.retained l))*b)=a*b from
    fun a b=>by rw [←mul_assoc,mul_assoc a,hn,mul_one]]

lemma chartCurve_velocity_change (R : Chart) (B A : Link 4 R.n→Vector)
    (l : Link 4 R.n) (hB : ‖B l‖≤1) :
    ‖WilsonCycleSecondResponse.velocity (chartCurve R B A) 0 l-A l‖≤4*‖B l‖*‖A l‖ := by
  have hf := quaternion_expChart_jet_apply_variation hB (A l) 1
  simp only [iteratedFDeriv_one_apply,pow_one,expChart_first_zero] at hf
  have he : ‖star (quaternion (expChart (B l)))-1‖≤‖B l‖ := by
    rw [show star (quaternion (expChart (B l)))-1=star (quaternion (expChart (B l))-1) by rw [star_sub,star_one],norm_star]
    simpa only [expChart_zero,quaternion_one,sub_zero] using expChart_chord_global (B l) 0
  have hprod := norm_product_difference
    (fderiv ℝ (fun X : Vector=>quaternion (expChart X)) (B l) (A l))
    (star (quaternion (expChart (B l)))) (imaginary (A l)) 1
  simp only [norm_star,norm_quaternion,mul_one,norm_imaginary] at hprod
  have hev : WilsonCycleSecondResponse.velocity (chartCurve R B A) 0 l-A l=
      vectorCLM ((fderiv ℝ (fun X : Vector=>quaternion (expChart X)) (B l) (A l))*
        star (quaternion (expChart (B l)))-imaginary (A l)) := by
    rw [chartCurve_velocity_eq,vectorCLM_apply,map_sub,vectorL_imaginary]
  rw [hev]
  have hv := vectorCLM.le_opNorm ((fderiv ℝ (fun X : Vector=>quaternion (expChart X)) (B l) (A l))*
    star (quaternion (expChart (B l)))-imaginary (A l))
  have hv' := hv.trans ((mul_le_mul_of_nonneg_right norm_vectorCLM_le (norm_nonneg _)).trans_eq (one_mul _))
  have hend : ‖(fderiv ℝ (fun X : Vector=>quaternion (expChart X)) (B l) (A l))*
      star (quaternion (expChart (B l)))-imaginary (A l)‖≤4*‖B l‖*‖A l‖ := by
    nlinarith only [hprod,hf,mul_le_mul_of_nonneg_left he (norm_nonneg (A l))]
  exact hv'.trans hend

lemma retainedRows_zero_mass (n : ℕ) (V : Field n) (A : Link 4 n→Vector) :
    ‖retainedRows n 0 4 V A‖^2=4*∑l,‖A l‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  simp only [retainedRows,rowL,LinearMap.comp_apply,LinearEquiv.coe_coe,WithLp.coe_symm_linearEquiv,
    LinearMap.pi_apply,Sum.elim_inl,Sum.elim_inr,LinearMap.proj_apply,LinearMap.snd_apply,
    LinearMap.inl_apply,LinearMap.smul_apply,map_zero,norm_zero,zero_pow (by decide : 2≠0),sum_const_zero,zero_add,
    penaltyL,retainedL,norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (show (0:ℝ)≤4 by norm_num)]
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  change 4*‖imaginary (A l)-rootBlockL n V 0 l‖^2=4*‖A l‖^2
  rw [map_zero,Pi.zero_apply,sub_zero,norm_imaginary]

def generatedRows (n : ℕ) (V : Field n) : (Link 4 n→Vector)→ₗ[ℝ]Rows n 0 :=
  (residualL (noiseRows n 0 4 V)).comp (retainedRows n 0 4 V)

lemma generatedRows_mass (n : ℕ) (V : Field n) (A : Link 4 n→Vector) :
    2*generatedQuadratic n 0 4 V A=‖generatedRows n V A‖^2 := by
  unfold generatedQuadratic Mettapedia.Analysis.HilbertQuadraticElimination.eliminated
  change 2*(‖generatedRows n V A‖^2/2)=_
  ring

lemma generatedRows_bound (n : ℕ) (V : Field n) (A : Link 4 n→Vector) :
    ‖generatedRows n V A‖^2≤4*∑l,‖A l‖^2 := by
  have h := Mettapedia.Analysis.HilbertQuadraticElimination.eliminated_le
    (noiseRows n 0 4 V) (retainedRows n 0 4 V A) 0
  simp only [map_zero,zero_add] at h
  change ‖generatedRows n V A‖^2≤_ at h
  exact h.trans_eq (retainedRows_zero_mass n V A)

lemma generatedQuadratic_chart_change (R : Chart) (B A : Link 4 R.n→Vector)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hB : ∀l,‖B l‖≤r) :
    |2*generatedQuadratic R.n 0 4 R.retained (WilsonCycleSecondResponse.velocity (chartCurve R B A) 0)-
      2*generatedQuadratic R.n 0 4 R.retained A|≤32*r*(∑l,‖A l‖^2) := by
  let v := WilsonCycleSecondResponse.velocity (chartCurve R B A) 0
  let G := generatedRows R.n R.retained
  let M : ℝ := ∑l,‖A l‖^2
  have hM : 0≤M := sum_nonneg (fun _ _=>sq_nonneg _)
  have hv : (∑l,‖v l‖^2)≤M := chartCurve_velocity_mass R B A
  have hdiff : (∑l,‖v l-A l‖^2)≤16*r^2*M := by
    have hh := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 R.n)))=>
      pow_le_pow_left₀ (norm_nonneg _) ((chartCurve_velocity_change R B A l ((hB l).trans hr1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB l) (by norm_num)) (norm_nonneg _))) 2)
    apply hh.trans_eq
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  have hGA := generatedRows_bound R.n R.retained A
  have hGv := (generatedRows_bound R.n R.retained v).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hGd := (generatedRows_bound R.n R.retained (v-A)).trans
    (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0:ℝ)≤4))
  change ‖G A‖^2≤4*M at hGA
  change ‖G v‖^2≤4*M at hGv
  change ‖G (v-A)‖^2≤4*(16*r^2*M) at hGd
  rw [map_sub] at hGd
  have hs2 := Real.sq_sqrt hM
  have hs := Real.sqrt_nonneg M
  have hAn : ‖G A‖≤2*Real.sqrt M := by nlinarith only [hGA,hs2,hs,norm_nonneg (G A)]
  have hvn : ‖G v‖≤2*Real.sqrt M := by nlinarith only [hGv,hs2,hs,norm_nonneg (G v)]
  have hdn : ‖G v-G A‖≤8*r*Real.sqrt M := by
    have hnon : 0≤8*r*Real.sqrt M := by positivity
    have heq : (8*r*Real.sqrt M)^2=64*r^2*M := by rw [mul_pow,mul_pow,hs2];ring
    nlinarith only [hGd,heq,hnon,norm_nonneg (G v-G A)]
  rw [generatedRows_mass,generatedRows_mass]
  change |‖G v‖^2-‖G A‖^2|≤32*r*M
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hc := mul_le_mul (abs_norm_sub_norm_le (G v) (G A))
    (add_le_add hvn hAn) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg (G v-G A))
  have hd := mul_le_mul_of_nonneg_right hdn (show 0≤2*Real.sqrt M+2*Real.sqrt M by positivity)
  have heq : (8*r*Real.sqrt M)*(2*Real.sqrt M+2*Real.sqrt M)=32*r*M := by
    calc
      _=32*r*(Real.sqrt M)^2 := by ring
      _=32*r*M := by rw [hs2]
  simpa only [mul_comm] using (hc.trans hd).trans_eq heq

private lemma generated_cast {n m : ℕ} (h : n=m) (V : Field n) (B : Link 4 m→Vector) :
    generatedQuadratic n 0 4 V (h.symm ▸ B)=generatedQuadratic m 0 4 (h ▸ V) B := by
  subst m
  rfl

private lemma action_cast {n m : ℕ} (h : n=m) (V : Field n) :
    SU2WilsonAssembly.ScaleTwo.totalAction m (h ▸ V)=SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  subst m
  rfl

theorem normalized_covariant_chart_lower {p ε : ℝ} (hp : 0≤p) (hε : 0<ε)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hβ : chartThreshold p ε≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤p/Real.sqrt R.β) :
    2*R.β*generatedQuadratic (doubleIndex n) 0 4 (referenceLift V) (rootVectorL n A)+
      (δ*R.β)*countingMass (rootBlockL n V A)-
      (ε+WilsonRegularCurved.curvatureDebit (R.p/Real.sqrt R.β)+32*(p/Real.sqrt R.β))*
        R.β*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>-Real.log
        (chartDensity R hn (δ*R.β) V (B+t • A)/normalizer R hn (δ*R.β) V))) 0 := by
  have hβ0 : 0<R.β := by linarith [R.coupling]
  have hr : 0≤p/Real.sqrt R.β := by positivity
  have hr1 : p/Real.sqrt R.β≤1 :=
    (thermal_chart_budget hp hε hβ0 hδ8 hβ).1.trans (by norm_num)
  let v := WilsonCycleSecondResponse.velocity (chartCurve R (rootChartL R hn B) (rootChartL R hn A)) 0
  obtain ⟨a,ha⟩ := exists_outputTangent R v
  have hh := normalized_chart_lower_thermal hp hε R hn hδ4 hδ8 V hbase hβ hcutoff hradius hb
    B A hB a (fun l=>‖v l‖) ha
  have hs := WilsonRegularCurved.schur_ge_covariant_rows R a (fun l=>‖v l‖)
  rw [ha] at hs
  have hchange := (abs_le.mp (generatedQuadratic_chart_change R (rootChartL R hn B)
    (rootChartL R hn A) hr hr1 (rootChartL_bound R hn hr B hB))).1
  have hgen : generatedQuadratic R.n 0 4 R.retained (rootChartL R hn A)=
      generatedQuadratic (doubleIndex n) 0 4 (referenceLift V) (rootVectorL n A) := by
    rw [rootChartL_apply,generated_cast hn,hbase]
  rw [rootChartL_mass,hgen] at hchange
  have hv := chartCurve_velocity_mass R (rootChartL R hn B) (rootChartL R hn A)
  rw [rootChartL_mass] at hv
  have hcurv := WilsonRegularCurved.curvatureDebit_nonneg
    (div_nonneg R.thermal_nonneg (Real.sqrt_nonneg R.β))
  have hpay := mul_le_mul_of_nonneg_left hv (mul_nonneg hβ0.le hcurv)
  have hchangeβ := mul_le_mul_of_nonneg_left hchange hβ0.le
  dsimp only [v] at hs
  nlinarith only [hh,hs,hpay,hchangeβ]

def flatThreshold (p : ℝ) : ℝ :=
  max (chartThreshold p (SU2WilsonAveragedStiffness.uniformConditionalRate 4))
    ((32*p/SU2WilsonAveragedStiffness.uniformConditionalRate 4)^2)

lemma flatThreshold_positive (p : ℝ) : 0<flatThreshold p :=
  (chartThreshold_positive _ _).trans_le (le_max_left _ _)

theorem normalized_flat_chart_reserve {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (hβ : flatThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤p/Real.sqrt R.β) :
    (2*SU2WilsonAveragedStiffness.uniformConditionalRate 4*R.β)*
      SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>-Real.log
        (chartDensity R hn (δ*R.β) V (B+t • A)/normalizer R hn (δ*R.β) V))) 0 := by
  let γ : ℝ := SU2WilsonAveragedStiffness.uniformConditionalRate 4
  have hγ : 0<γ := SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num)
  have hβ0 : 0<R.β := by linarith [R.coupling]
  have hr : 0≤p/Real.sqrt R.β := by positivity
  have hc : chartThreshold p γ≤R.β := (le_max_left _ _).trans hβ
  have hr1 : p/Real.sqrt R.β≤1 :=
    (thermal_chart_budget hp hγ hβ0 hδ8 hc).1.trans (by norm_num)
  let v := WilsonCycleSecondResponse.velocity (chartCurve R (rootChartL R hn B) (rootChartL R hn A)) 0
  obtain ⟨a,ha⟩ := exists_outputTangent R v
  have hh := normalized_chart_lower_thermal hp hγ R hn hδ4 hδ8 V hbase hc hcutoff hradius hb
    B A hB a (fun l=>‖v l‖) ha
  have hflatR : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0 := by
    rw [←action_cast hn R.retained,hbase,SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hflat,mul_zero]
  have hs := schur_ge_generated R a (fun l=>‖v l‖) hflatR
  rw [ha] at hs
  have hchange := (abs_le.mp (generatedQuadratic_chart_change R (rootChartL R hn B)
    (rootChartL R hn A) hr hr1 (rootChartL_bound R hn hr B hB))).1
  have hgen : generatedQuadratic R.n 0 4 R.retained (rootChartL R hn A)=
      generatedQuadratic (doubleIndex n) 0 4 (referenceLift V) (rootVectorL n A) := by
    rw [rootChartL_apply,generated_cast hn,hbase]
  rw [rootChartL_mass,hgen] at hchange
  have hsqrt : 0<Real.sqrt R.β := Real.sqrt_pos.mpr hβ0
  have hf : (32*p/γ)^2≤R.β := (le_max_right _ _).trans hβ
  have hf' : 32*p/γ≤Real.sqrt R.β := by
    nlinarith only [hf,Real.sq_sqrt hβ0.le,hsqrt.le,div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤32) hp) hγ.le]
  have hcoef : 32*(p/Real.sqrt R.β)≤γ := by
    have hh := (div_le_iff₀ hγ).mp hf'
    apply (le_of_eq (show 32*(p/Real.sqrt R.β)=(32*p)/Real.sqrt R.β by ring)).trans
    exact (div_le_iff₀ hsqrt).mpr (by linarith only [hh])
  have hM : 0≤SU2HaarLaplace.coordinateMass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hpay := mul_le_mul_of_nonneg_right hcoef hM
  have hchangeβ := mul_le_mul_of_nonneg_left hchange hβ0.le
  have hpayβ := mul_le_mul_of_nonneg_left hpay hβ0.le
  have hgap := mul_le_mul_of_nonneg_left
    (generated_conditional_coercivity (by norm_num : (4:ℝ)≤4) hδ4 n 0 V hflat A) hβ0.le
  change _≤R.β*(2*generatedQuadratic (doubleIndex n) 0 4 (referenceLift V)
    (rootVectorL n A)+δ*countingMass (rootBlockL n V A)) at hgap
  change R.β*(4*γ*SU2HaarLaplace.coordinateMass A)≤_ at hgap
  dsimp only [v] at hs
  nlinarith only [hh,hs,hchangeβ,hpayβ,hgap]

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentChart
