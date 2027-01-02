import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldVariance
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Chebyshev

/-!
# Joint boundary curvature for averaged Wilson histories

The rooting reference is independent of the retained field. Fixing it at
identity therefore allows simultaneous variation of a retained Cartan profile
and the actual fine logarithmic coordinates, without differentiating a
field-dependent change of variables.

For the coarse link at the origin in direction zero, put
 kappa=localHistoryCoercivity(alpha), gamma_j=4 fixedNoiseRate(alpha,j)/pi²,
 delta_j=kappa*gamma_j/(4(alpha+kappa)).
The genuine joint classical Hessian at identity is at least
 kappa*z²/2+delta_j*coordinateMass(A).
Its variation on radius r is at most 2²⁴(1+alpha)r*(z²+coordinateMass(A)).
Every normalized-kernel and Haar-volume correction is independent of the
retained parameter and costs at most (2²²+64 exp(2))*coordinateMass(A).
The positive joint radius and beta threshold are chosen before volume.
The lower bound uses this single-link profile; the variation estimate itself
is stated for arbitrary real link profiles.

Pointwise marginal convexity on the original product of logarithmic balls
gives positive chart-restricted curvature beta*kappa/4, with kappa chosen
before depth. The chart normalizer and every generated interaction remain.
This module does not remove the chart restriction. Full regional Haar
integration, with its specified exterior, is treated in
`SU2WilsonAveragedRegionalResponse`.

The explicit chart threshold is at least 17^j. Its admissible depth is
therefore at most log(beta)/log(17); a positive linear-in-beta horizon
requires an estimate beyond this whole-history chart certificate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset MeasureTheory Set
open scoped Classical Quaternion Topology InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedMarginalCurvature
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedClassical SU2WilsonAveragedBlock SU2WilsonAveragedLaplace
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedCartanJets SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedSmallFieldVariance
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedStability
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedPaths SU2WilsonAveragedNormalizer
open Mettapedia.ProbabilityTheory.LogConcave

lemma chain_density_eq_fixedReference (n : ℕ) (s : ℝ) (R : Field n) : ∀j
    (W : C(Field (scaleIndex n (j+1)),ℝ))
    (_hW : ∀ (g : Site 4 (scaleIndex n (j+1))→SU2) U,W (gaugeAct g U)=W U)
    (V : Field n),
    SU2WilsonAveragedChain.density n s (j+1) W V=
      ∫u : NoiseConfig n j,W (finestField n j (fixedRootMap n j R u))*
        historyKernel n s j (V,fixedRootMap n j R u) := by
  intro j
  induction j with
  | zero=>
    intro W hW V
    exact coarseDensity_eq_noise_reference n s W hW V R
  | succ j ih=>
    intro W hW V
    let H : C(NoiseConfig n j,History n j):=⟨fixedRootMap n j R,continuous_fixedRootMap n R j⟩
    let P : C(NoiseConfig n j,Field (scaleIndex n (j+1))):=
      ContinuousMap.const _ (referenceFamily n R (j+1))
    change SU2WilsonAveragedChain.density n s (j+1) (coarseDensity (scaleIndex n (j+1)) s W) V=_
    rw [ih _ (SU2WilsonAveragedGauge.coarseDensity_gauge _ _ W hW)]
    exact integral_chain_rooted_step n j s W hW V H P

lemma relativeDensity_eq_referenceIntegral (n j : ℕ) (β α : ℝ) (V R : Field n) :
    relativeDensity n j β α V=
      ∫u : NoiseConfig n j,Real.exp (-historyCost n j β α (V,fixedRootMap n j R u)) := by
  unfold relativeDensity
  simp only [ContinuousMap.coe_mk]
  rw [chain_density_eq_fixedReference n (α*β) R j (wilsonDensity (scaleIndex n j) β)
    (fun g U=>SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g U)]
  rw [←integral_div]
  apply integral_congr_ae
  filter_upwards [] with u
  exact (exp_neg_historyCost n j β α V (fixedRootMap n j R u)).symm

lemma neutralVector_add (s t : ℝ) : neutralVector (s+t)=neutralVector s+neutralVector t := by
  ext i
  fin_cases i <;> simp [neutralVector]

lemma norm_neutralVector (t : ℝ) : ‖neutralVector t‖=|t| := by
  simp [neutralVector,EuclideanSpace.norm_eq,Fin.sum_univ_three,Real.sqrt_sq_eq_abs]

def jointClassical (n j : ℕ) (α : ℝ) (a : Link 4 n→ℝ) (p : ℝ × HistoryTangent n j) : ℝ:=
  historyAction n j α (profileField n a p.1,fixedChart n j 1 p.2)

lemma relative_profile_ray (n : ℕ) (a : Link 4 n→ℝ) (x z : ℝ)
    {r : ℝ} (_hr : 0≤r) (hr1 : r≤1) (hx : ∀l,|x*a l|≤r) (l : Link 4 n) :
    RelativeUnitCurveJet (fun t=>quaternion (profileField n a (x+t*z) l))
      (fun t=>quaternion (profileField n a (t*z) l)) 0 (3*|z*a l|) (3*r) := by
  have hB : ‖neutralVector (x*a l)‖≤1:=(by rw [norm_neutralVector];exact (hx l).trans hr1)
  have hj:=(relativeUnitCurveJet_logRay hB (neutralVector (z*a l))).mono_distance
    (mul_le_mul_of_nonneg_left (show ‖neutralVector (x*a l)‖≤r by rw [norm_neutralVector];exact hx l)
      (by norm_num : (0:ℝ)≤3))
  have he (t : ℝ) : neutralVector (x*a l)+t • neutralVector (z*a l)=neutralVector ((x+t*z)*a l) := by
    rw [←neutralVector_smul,←neutralVector_add]
    congr 1
    ring
  have he0 (t : ℝ) : t • neutralVector (z*a l)=neutralVector ((t*z)*a l) := by
    rw [←neutralVector_smul]
    congr 1
    ring
  have hleft : (fun t : ℝ=>quaternion (expChart (neutralVector (x*a l)+t • neutralVector (z*a l))))=
      (fun t=>quaternion (profileField n a (x+t*z) l)) := by
    funext t
    rw [he,expChart_neutralVector]
    rfl
  have hright : (fun t : ℝ=>quaternion (expChart (t • neutralVector (z*a l))))=
      (fun t=>quaternion (profileField n a (t*z) l)) := by
    funext t
    rw [he0,expChart_neutralVector]
    rfl
  rw [hleft,hright,norm_neutralVector] at hj
  exact hj

lemma aligned_joint_ray (n j : ℕ) (a : Link 4 n→ℝ) (z : ℝ) (A : HistoryTangent n j) :
    AlignedHistoryCurve n j (fun t=>profileField n a (t*z)) (fixedRay n j 1 A) := by
  have h:=aligned_fixedRay n j (1:Field n) A
  induction j with
  | zero=>
    refine ⟨h.1,?_⟩
    intro l ε
    simpa only [zero_mul,profileField_zero,Pi.one_apply] using h.2 l ε
  | succ j ih=>
    refine ⟨h.1,h.2.1,?_⟩
    exact ih (fun i=>A (.inl i)) h.2.2

theorem jointClassical_hessian_variation {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (a : Link 4 n→ℝ) (x z : ℝ) (B A : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66)
    (hx : ∀l,|x*a l|≤r) (hB : ∀i,‖B i‖≤r) :
    |deriv (deriv (fun t=>jointClassical n j α a (x+t*z,B+t • A))) 0-
      deriv (deriv (fun t=>jointClassical n j α a (t*z,t • A))) 0|≤
        16777216*(1+α)*r*(SU2HaarLaplace.coordinateMass A+z^2*∑l : Link 4 n,(a l)^2) := by
  have hh:=relative_fixedChart_ray n j (1:Field n) B A hr (by linarith) hB
  have hP:=relative_profile_ray n a x z hr (by linarith) hx
  have hv:=historyAction_hessian_variation hα
    (fun t=>fixedChart n j 1 (B+t • A)) (fixedRay n j 1 A)
    (fixedAmplitudes n j (fun i=>3*‖A i‖))
    (fun t=>profileField n a (x+t*z)) (fun t=>profileField n a (t*z)) (fun l=>3*|z*a l|)
    (by positivity) (by linarith : 3*r≤1/22) hh hP (aligned_joint_ray n j a z A)
  rw [fixedAmplitudes_three_mass] at hv
  have hmass : MaxwellAveragedGap.mass (fun l : Link 4 n=>3*|z*a l|)=9*z^2*∑l : Link 4 n,(a l)^2 := by
    unfold MaxwellAveragedGap.mass
    simp only [mul_pow,sq_abs]
    rw [←Finset.mul_sum,←Finset.mul_sum]
    ring
  rw [hmass] at hv
  apply hv.trans
  have hM : 0≤SU2HaarLaplace.coordinateMass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have ha : 0≤∑l : Link 4 n,(a l)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  change _≤16777216*(1+α)*r*(SU2HaarLaplace.coordinateMass A+z^2*∑l : Link 4 n,(a l)^2)
  nlinarith only [mul_nonneg (add_nonneg zero_le_one hα)
    (mul_nonneg hr (add_nonneg hM (mul_nonneg (sq_nonneg z) ha)))]

lemma historyAction_source (n j : ℕ) (α : ℝ) (a : Link 4 n→ℝ) (t : ℝ) (h : History n j) :
    historyAction n j α (profileField n a t,h)=historyAction n j α (1,h)-phaseSource n j 1 α a t h := by
  have hV:=historyCost_sub_classical_eq_remainder n 1 α j (profileField n a t) h
  have h1:=historyCost_sub_classical_eq_remainder n 1 α j (1:Field n) h
  have hd:=historyCost_difference n 1 α j (profileField n a t) 1 h
  rw [retainedSource_profile] at hd
  simp only [one_mul] at hV h1
  linarith only [hV,h1,hd]

def chartSource (n j : ℕ) (β α : ℝ) (a : Link 4 n→ℝ) (p : ℝ × HistoryTangent n j) : ℝ:=
  phaseSource n j β α a p.1 (fixedChart n j 1 p.2)

lemma jointClassical_eq (n j : ℕ) (α : ℝ) (a : Link 4 n→ℝ) (p : ℝ × HistoryTangent n j) :
    jointClassical n j α a p=fixedChartAction n j α 1 p.2-chartSource n j 1 α a p:=
  historyAction_source n j α a p.1 _

@[fun_prop] lemma contDiff_coarsest_mean (n : ℕ) : ∀j (l : Link 4 n),
    ContDiff ℝ ω (fun B : HistoryTangent n j=>mean (coarsestField n j (fixedChart n j 1 B)) l) := by
  intro j
  induction j with
  | zero=>intro l;exact contDiff_mean_fixedChart n 0 1 l
  | succ j ih=>
    intro l
    change ContDiff ℝ ω (fun B : HistoryTangent n (j+1)=>
      mean (coarsestField n j (fixedChart n j 1 (fun i=>B (.inl i)))) l)
    exact (ih l).comp (by fun_prop)

@[local fun_prop] lemma contDiff_quaternion_re : ContDiff ℝ ω (fun q : ℍ=>q.re):=realCLM.contDiff
private def imICLM : ℍ→L[ℝ]ℝ where
  toFun:=fun q=>q.imI
  map_add':=by intros;rfl
  map_smul':=by intros;rfl
  cont:=Quaternion.continuous_imI
@[local fun_prop] lemma contDiff_quaternion_imI : ContDiff ℝ ω (fun q : ℍ=>q.imI):=
  imICLM.contDiff

@[fun_prop] lemma contDiff_chartSource (n j : ℕ) (β α : ℝ) (a : Link 4 n→ℝ) :
    ContDiff ℝ ω (chartSource n j β α a) := by
  unfold chartSource phaseSource
  dsimp only [ContinuousMap.coe_mk]
  have hm (l : Link 4 n) : ContDiff ℝ ω (fun p : ℝ × HistoryTangent n j=>
      mean (coarsestField n j (fixedChart n j 1 p.2)) l):=
    (contDiff_coarsest_mean n j l).comp contDiff_snd
  apply contDiff_const.mul
  apply ContDiff.sum
  intro l _
  exact (((contDiff_fst.mul contDiff_const).cos.sub contDiff_const).mul
    (contDiff_quaternion_re.comp (hm l))).add
    (((contDiff_fst.mul contDiff_const).sin).mul (contDiff_quaternion_imI.comp (hm l)))

lemma contDiffAt_jointClassical (n j : ℕ) (α : ℝ) (a : Link 4 n→ℝ)
    (x : ℝ) (B : HistoryTangent n j) (hc : WellCentered n j (fixedChart n j 1 B)) :
    ContDiffAt ℝ 2 (jointClassical n j α a) (x,B) := by
  have he : jointClassical n j α a=fun p=>fixedChartAction n j α 1 p.2-chartSource n j 1 α a p:=
    funext (jointClassical_eq n j α a)
  rw [he]
  exact (((contDiffAt_classical n j α 1 B hc).of_le (by norm_num : (2:ℕ∞ω)≤ω)).comp (x,B)
    (contDiffAt_snd)).sub ((contDiff_chartSource n j 1 α a).contDiffAt.of_le (by norm_num))

lemma contDiff_totalAction_profile (n : ℕ) (a : Link 4 n→ℝ) :
    ContDiff ℝ ω (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a t)) := by
  simp_rw [totalAction_profile]
  fun_prop

lemma secondDeriv_totalAction_scaled (n : ℕ) (a : Link 4 n→ℝ) (z : ℝ) :
    deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a (t*z)))) 0=
      z^2*∑p : Plaquette 4 n,(WilsonMaxwellBlock.curl a p)^2 := by
  have he : deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a (t*z)))=
      fun t=>(∑p : Plaquette 4 n,WilsonMaxwellBlock.curl a p*
        Real.sin (t*z*WilsonMaxwellBlock.curl a p))*z := by
    funext t
    simpa only [Function.comp_def,id_eq,one_mul] using
      ((hasDerivAt_totalAction_profile n a (t*z)).comp t ((hasDerivAt_id t).mul_const z)).deriv
  rw [he]
  have hlin : HasDerivAt (fun t : ℝ=>t*z) z (0:ℝ):=by
    simpa only [id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const z
  have hscore:=hasDerivAt_totalAction_profile_score n a ((0:ℝ)*z)
  have hd:=((hscore.comp (0:ℝ) hlin).mul_const z).deriv
  simpa only [Function.comp_def,zero_mul,mul_zero,Real.cos_zero,mul_one,one_mul,pow_two,mul_assoc,mul_comm,mul_left_comm] using hd

private lemma secondDeriv_nonneg_of_localMin {f : ℝ→ℝ}
    (hc : ContinuousAt f 0) (hmin : IsLocalMin f 0) : 0≤deriv (deriv f) 0 := by
  by_contra hn
  have hneg : deriv (deriv f) 0<0:=lt_of_not_ge hn
  have hmax:=isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have he : f=ᶠ[𝓝 0] (fun _=>f 0) := by
    change (∀ᶠt : ℝ in 𝓝 0,f 0≤f t) at hmin
    change (∀ᶠt : ℝ in 𝓝 0,f t≤f 0) at hmax
    filter_upwards [hmin,hmax] with t hlo hhi
    exact le_antisymm hhi hlo
  have hz:=he.deriv.deriv_eq
  have hz0 : deriv (deriv f) 0=0:=by simpa using hz
  exact (ne_of_lt hneg) hz0

lemma contDiffAt_jointClassical_zero (n j : ℕ) (α : ℝ) (a : Link 4 n→ℝ) :
    ContDiffAt ℝ 2 (jointClassical n j α a) (0,0) := by
  apply contDiffAt_jointClassical
  exact wellCentered_fixedChart n j 1 0 (r:=0) (by norm_num) (by norm_num) (by simp)

lemma jointClassical_zero (n j : ℕ) (α : ℝ) (a : Link 4 n→ℝ) :
    jointClassical n j α a (0,0)=0 := by
  rw [jointClassical_eq]
  simp only [chartSource,phaseSource_zero,
    ContinuousMap.coe_zero,Pi.zero_apply,sub_zero]
  rw [fixedChartAction_zero]
  have hS1 : SU2WilsonAssembly.ScaleTwo.totalAction n (1:Field n)=0 := by
    simpa only [profileField_zero,zero_mul,Real.cos_zero,sub_self,sum_const_zero] using
      totalAction_profile n a 0
  simp only [hS1,mul_zero]

theorem jointClassical_tangent_coarse_lower {α : ℝ} (hα : 0<α)
    (n j : ℕ) (a : Link 4 n→ℝ) (z : ℝ) (A : HistoryTangent n j) :
    localHistoryCoercivity α*z^2*(∑p : Plaquette 4 n,(WilsonMaxwellBlock.curl a p)^2)≤
      fderiv ℝ (fderiv ℝ (jointClassical n j α a)) (0,0) (z,A) (z,A) := by
  let H:=jointClassical n j α a
  let S:=fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a (t*z))
  have hH : ContDiffAt ℝ 2 H (0,0):=contDiffAt_jointClassical_zero n j α a
  have hHray : ContDiffAt ℝ 2 (fun t : ℝ=>H (t*z,t • A)) 0 := by
    have hh : ContDiffAt ℝ 2 H ((fun t : ℝ=>(t*z,t • A)) 0):=by simpa only [zero_mul,zero_smul] using hH
    exact ContDiffAt.comp (g:=H) (f:=fun t : ℝ=>(t*z,t • A)) (0:ℝ) hh (by fun_prop)
  have hS : ContDiffAt ℝ 2 S 0 := by
    exact ((contDiff_totalAction_profile n a).comp (contDiff_id.mul contDiff_const)).contDiffAt.of_le
      (by norm_num)
  have hmin : IsLocalMin (fun t=>H (t*z,t • A)-localHistoryCoercivity α*S t) 0 := by
    have h0 : H ((0:ℝ)*z,(0:ℝ) • A)=0:=by simpa [H] using jointClassical_zero n j α a
    have hs0 : S 0=0:=by simp [S,totalAction_profile]
    change ∀ᶠt : ℝ in 𝓝 0,H (0*z,0 • A)-localHistoryCoercivity α*S 0≤_
    rw [h0,hs0,mul_zero,sub_zero]
    filter_upwards [] with t
    exact sub_nonneg.mpr (historyAction_extensive_lower hα n j
      (profileField n a (t*z),fixedChart n j 1 (t • A)))
  have hh:=secondDeriv_nonneg_of_localMin
    (hHray.continuousAt.sub (continuousAt_const.mul hS.continuousAt)) hmin
  have he : (fun t : ℝ=>H (t*z,t • A)-localHistoryCoercivity α*S t)=
      fun t=>H (t*z,t • A)+(-localHistoryCoercivity α)*S t := by funext t;ring
  change 0≤deriv (deriv (fun t : ℝ=>H (t*z,t • A)-localHistoryCoercivity α*S t)) 0 at hh
  rw [he,deriv_deriv_add_of_contDiffAt hHray (contDiffAt_const.mul hS),deriv2_const_mul] at hh
  change 0≤deriv (deriv (fun t : ℝ=>H (t*z,t • A))) 0+
    (-localHistoryCoercivity α)*deriv (deriv S) 0 at hh
  dsimp only [S] at hh
  rw [secondDeriv_totalAction_scaled] at hh
  have hQ:=deriv2_ray_at hH (z,A)
  simp only [Prod.smul_mk,Prod.mk_add_mk,zero_add,smul_eq_mul] at hQ
  change deriv (deriv (fun t : ℝ=>H (t*z,t • A))) 0=_ at hQ
  rw [hQ] at hh
  linarith only [hh]

def probePlaquette (n : ℕ) : Plaquette 4 n:=(0,⟨(0,1),by decide⟩)
def probeProfile (n : ℕ) : Link 4 n→ℝ:=Pi.single (linkAt (probePlaquette n) 0) 1

lemma curl_single_first (n : ℕ) (p : Plaquette 4 n) :
    WilsonMaxwellBlock.curl (Pi.single (linkAt p 0) (1:ℝ)) p=1 := by
  change (Pi.single (linkAt p 0) 1 : Link 4 n→ℝ) (linkAt p 0)+
    (Pi.single (linkAt p 0) 1 : Link 4 n→ℝ) (linkAt p 1)-
    (Pi.single (linkAt p 0) 1 : Link 4 n→ℝ) (linkAt p 2)-
    (Pi.single (linkAt p 0) 1 : Link 4 n→ℝ) (linkAt p 3)=1
  have h1:= (linkAt_injective p).ne (show (1:Fin 4)≠0 by decide)
  have h2:= (linkAt_injective p).ne (show (2:Fin 4)≠0 by decide)
  have h3:= (linkAt_injective p).ne (show (3:Fin 4)≠0 by decide)
  simp [h1,h2,h3]

lemma probeProfile_mass (n : ℕ) : (∑l : Link 4 n,(probeProfile n l)^2)=1 := by
  simp [probeProfile,Pi.single_apply]

lemma probeProfile_curl_mass (n : ℕ) :
    1≤∑p : Plaquette 4 n,(WilsonMaxwellBlock.curl (probeProfile n) p)^2 := by
  have h:=Finset.single_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>
    sq_nonneg (WilsonMaxwellBlock.curl (probeProfile n) p)) (mem_univ (probePlaquette n))
  simpa only [probeProfile,curl_single_first,one_pow] using h

lemma coarsest_mean_zero (n : ℕ) : ∀j (l : Link 4 n),
    mean (coarsestField n j (fixedChart n j 1 0)) l=(1:ℍ) := by
  intro j
  induction j with
  | zero=>
    intro l
    rw [fixedChart_zero]
    change mean (rootedSection n 1 1) l=1
    rw [rootedSection_one,mean_referenceLift,Pi.one_apply,quaternion_one]
  | succ j ih=>
    intro l
    exact ih l

lemma secondDeriv_phaseSource_scaled (n j : ℕ) (β α : ℝ) (a : Link 4 n→ℝ)
    (h : History n j) (z : ℝ) :
    deriv (deriv (fun t=>phaseSource n j β α a (t*z) h)) 0=
      -(α*β)*z^2*phaseContact n j a 0 h := by
  have hlin (t : ℝ) : HasDerivAt (fun r : ℝ=>r*z) z t:=by
    simpa only [id_eq,one_mul] using (hasDerivAt_id t).mul_const z
  have he : deriv (fun t=>phaseSource n j β α a (t*z) h)=
      fun t=>(-(α*β)*phaseScore n j a (t*z) h)*z := by
    funext t
    exact ((hasDerivAt_phaseSource n j β α a h (t*z)).comp t (hlin t)).deriv
  rw [he]
  have hd:=((((hasDerivAt_phaseScore n j a h ((0:ℝ)*z)).comp (0:ℝ)
    (hlin 0)).const_mul (-(α*β))).mul_const z).deriv
  simpa only [Function.comp_def,zero_mul,mul_zero,pow_two,mul_assoc,mul_comm,mul_left_comm] using hd

lemma jointClassical_tangent_external (n j : ℕ) (α : ℝ) (a : Link 4 n→ℝ) (z : ℝ) :
    fderiv ℝ (fderiv ℝ (jointClassical n j α a)) (0,0) (z,0) (z,0)=
      α*z^2*∑l : Link 4 n,(a l)^2 := by
  have hQ:=deriv2_ray_at (contDiffAt_jointClassical_zero n j α a) (z,0)
  simp only [Prod.smul_mk,Prod.mk_add_mk,zero_add,smul_eq_mul,smul_zero] at hQ
  rw [←hQ]
  have he : (fun t : ℝ=>jointClassical n j α a (t*z,0))=
      fun t=>(-1:ℝ)*phaseSource n j 1 α a (t*z) (fixedChart n j 1 0) := by
    funext t
    rw [jointClassical_eq]
    have h0 : fixedChartAction n j α 1 0=0:=by
      rw [fixedChartAction_zero]
      have hs:=totalAction_profile n a 0
      simp only [profileField_zero,zero_mul,Real.cos_zero,sub_self,sum_const_zero] at hs
      rw [hs,mul_zero]
    simp only [h0,chartSource,zero_sub,neg_one_mul]
  rw [he,deriv2_const_mul,secondDeriv_phaseSource_scaled]
  simp only [phaseContact,ContinuousMap.coe_mk,zero_mul,Real.cos_zero,Real.sin_zero,
    one_mul,add_zero,coarsest_mean_zero,Quaternion.re_one,mul_one]
  ring

lemma jointClassical_tangent_internal {α : ℝ} (hα : 0<α) (n j : ℕ)
    (a : Link 4 n→ℝ) (A : HistoryTangent n j) :
    fixedClassicalHessianRate α j*SU2HaarLaplace.coordinateMass A≤
      fderiv ℝ (fderiv ℝ (jointClassical n j α a)) (0,0) (0,A) (0,A) := by
  have hQ:=deriv2_ray_at (contDiffAt_jointClassical_zero n j α a) (0,A)
  simp only [Prod.smul_mk,Prod.mk_add_mk,zero_add,smul_eq_mul,mul_zero] at hQ
  rw [←hQ]
  have he : (fun t : ℝ=>jointClassical n j α a (0,t • A))=
      fun t=>fixedChartAction n j α 1 (t • A) := by
    funext t
    simp only [jointClassical,profileField_zero]
    rfl
  rw [he]
  have hV : SU2WilsonAssembly.ScaleTwo.totalAction n (1:Field n)=0 := by
    simpa only [profileField_zero,zero_mul,Real.cos_zero,sub_self,sum_const_zero] using totalAction_profile n a 0
  have h:=SU2WilsonAveragedGaussian.fixedTangentAction_lower hα n j 1 hV A
  change (2*fixedNoiseRate α j/Real.pi^2)*SU2HaarLaplace.coordinateMass A≤
    deriv (deriv (fun t : ℝ=>fixedChartAction n j α 1 (t • A))) 0/2 at h
  have he : fixedClassicalHessianRate α j*SU2HaarLaplace.coordinateMass A=
      2*((2*fixedNoiseRate α j/Real.pi^2)*SU2HaarLaplace.coordinateMass A) := by
    unfold fixedClassicalHessianRate
    ring
  rw [he]
  linarith only [h]

attribute [local irreducible] localHistoryCoercivity

def jointInnerRate (α : ℝ) (j : ℕ) : ℝ:=
  localHistoryCoercivity α*fixedClassicalHessianRate α j/(4*(α+localHistoryCoercivity α))

lemma jointInnerRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<jointInnerRate α j := by
  have hκ:=localHistoryCoercivity_pos hα
  have hγ:=fixedClassicalHessianRate_pos hα j
  unfold jointInnerRate
  positivity

theorem jointClassical_tangent_gap {α : ℝ} (hα : 0<α) (n j : ℕ)
    (z : ℝ) (A : HistoryTangent n j) :
    localHistoryCoercivity α/2*z^2+jointInnerRate α j*SU2HaarLaplace.coordinateMass A≤
      fderiv ℝ (fderiv ℝ (jointClassical n j α (probeProfile n))) (0,0) (z,A) (z,A) := by
  let B:=fderiv ℝ (fderiv ℝ (jointClassical n j α (probeProfile n))) (0,0)
  let κ:=localHistoryCoercivity α
  let γ:=fixedClassicalHessianRate α j
  let M:=SU2HaarLaplace.coordinateMass A
  let ε:=κ/(2*(α+κ))
  have hκ : 0<κ:=localHistoryCoercivity_pos hα
  have hγ : 0<γ:=fixedClassicalHessianRate_pos hα j
  have hε : 0≤ε:=by dsimp [ε];positivity
  have hε1 : ε≤1:=by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(α+κ))).mpr
    linarith only [hα,hκ]
  have hεeq : ε*(α+κ)=κ/2:=by dsimp [ε];field_simp
  have hcoarse : κ*z^2≤B (z,A) (z,A) := by
    have h:=jointClassical_tangent_coarse_lower hα n j (probeProfile n) z A
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left (probeProfile_curl_mass n)
      (mul_nonneg hκ.le (sq_nonneg z))).trans h
  have hnonneg : 0≤B (2*z,A) (2*z,A) := by
    have h:=jointClassical_tangent_coarse_lower hα n j (probeProfile n) (2*z) A
    exact (by positivity : (0:ℝ)≤κ*(2*z)^2*
      (∑p : Plaquette 4 n,(WilsonMaxwellBlock.curl (probeProfile n) p)^2)).trans h
  have hint : γ*M≤B (0,A) (0,A):=jointClassical_tangent_internal hα n j (probeProfile n) A
  have hext : B (z,0) (z,0)=α*z^2:=by
    simpa only [probeProfile_mass,mul_one] using
      jointClassical_tangent_external n j α (probeProfile n) z
  have hbil : B (2*z,A) (2*z,A)+B (0,A) (0,A)=
      2*B (z,A) (z,A)+2*B (z,0) (z,0) := by
    have h2 : (2*z,A)=(z,0)+(z,0)+(0,A) := by
      apply Prod.ext
      · change 2*z=z+z+0
        ring
      · change A=0+0+A
        simp
    have h1 : (z,A)=(z,0)+(0,A):=by ext <;> simp
    rw [h2,h1]
    simp only [map_add,add_apply]
    ring
  rw [hext] at hbil
  have haux : γ*M/2-α*z^2≤B (z,A) (z,A):=by linarith only [hnonneg,hint,hbil]
  have h1:=mul_le_mul_of_nonneg_left hcoarse (sub_nonneg.mpr hε1)
  have h2:=mul_le_mul_of_nonneg_left haux hε
  have hδ : jointInnerRate α j=ε*γ/2 := by
    change κ*γ/(4*(α+κ))=(κ/(2*(α+κ)))*γ/2
    field_simp
    ring
  rw [hδ]
  change κ/2*z^2+ε*γ/2*M≤B (z,A) (z,A)
  have heq:=congrArg (fun r : ℝ=>r*z^2) hεeq
  nlinarith only [h1,h2,heq]

lemma jointClassical_frechet_variation {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (a : Link 4 n→ℝ) (x z : ℝ) (B A : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66)
    (hx : ∀l,|x*a l|≤r) (hB : ∀i,‖B i‖≤r) :
    |fderiv ℝ (fderiv ℝ (jointClassical n j α a)) (x,B) (z,A) (z,A)-
      fderiv ℝ (fderiv ℝ (jointClassical n j α a)) (0,0) (z,A) (z,A)|≤
        16777216*(1+α)*r*(SU2HaarLaplace.coordinateMass A+z^2*∑l : Link 4 n,(a l)^2) := by
  have hv:=jointClassical_hessian_variation hα n j a x z B A hr hrsmall hx hB
  have hreg:=contDiffAt_jointClassical n j α a x B (wellCentered_fixedChart n j 1 B hr hrsmall hB)
  have h1:=deriv2_ray_at hreg (z,A)
  have h0:=deriv2_ray_at (contDiffAt_jointClassical_zero n j α a) (z,A)
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] at h1
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,zero_add] at h0
  rwa [h1,h0] at hv

def jointRadius (α : ℝ) (j : ℕ) : ℝ:=min (1/128)
  (min (localHistoryCoercivity α/4) (jointInnerRate α j/2)/(16777216*(1+α)))

lemma jointRadius_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<jointRadius α j := by
  have hκ:=localHistoryCoercivity_pos hα
  have hδ:=jointInnerRate_pos hα j
  unfold jointRadius
  positivity

lemma jointRadius_le (α : ℝ) (j : ℕ) : jointRadius α j≤1/128:=min_le_left _ _

theorem jointClassical_hessian_gap {α : ℝ} (hα : 0<α) (j : ℕ)
    (n : ℕ) (x z : ℝ) (B A : HistoryTangent n j)
    (hx : |x|≤jointRadius α j) (hB : ∀i,‖B i‖≤jointRadius α j) :
    localHistoryCoercivity α/4*z^2+jointInnerRate α j/2*SU2HaarLaplace.coordinateMass A≤
      fderiv ℝ (fderiv ℝ (jointClassical n j α (probeProfile n))) (x,B) (z,A) (z,A) := by
  let r:=jointRadius α j
  let κ:=localHistoryCoercivity α
  let δ:=jointInnerRate α j
  let M:=SU2HaarLaplace.coordinateMass A
  have hM : 0≤M:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hκ:=localHistoryCoercivity_pos hα
  have hδ:=jointInnerRate_pos hα j
  have hr : 0≤r:=(jointRadius_pos hα j).le
  have hK : 0<16777216*(1+α):=by positivity
  have hsmall : r≤1/66:=(jointRadius_le α j).trans (by norm_num)
  have hxp : ∀l : Link 4 n,|x*probeProfile n l|≤r := by
    intro l
    by_cases hl : l=linkAt (probePlaquette n) 0
    · subst l;simpa [probeProfile] using hx
    · simp [probeProfile,hl,hr]
  have hv:=jointClassical_frechet_variation hα.le n j (probeProfile n) x z B A hr hsmall hxp hB
  rw [probeProfile_mass,mul_one] at hv
  have hrate : 16777216*(1+α)*r≤min (κ/4) (δ/2) := by
    have hh:= (le_div_iff₀ hK).mp (min_le_right (1/128)
      (min (κ/4) (δ/2)/(16777216*(1+α))))
    change r*(16777216*(1+α))≤min (κ/4) (δ/2) at hh
    linarith only [hh]
  have hrate1 : 16777216*(1+α)*r≤κ/4:=hrate.trans (min_le_left _ _)
  have hrate2 : 16777216*(1+α)*r≤δ/2:=hrate.trans (min_le_right _ _)
  have he1:=mul_le_mul_of_nonneg_right hrate1 (sq_nonneg z)
  have he2:=mul_le_mul_of_nonneg_right hrate2 hM
  have hbase:=jointClassical_tangent_gap hα n j z A
  have hlo:=(abs_le.mp hv).1
  change κ/4*z^2+δ/2*M≤_
  nlinarith only [hlo,hbase,he1,he2]

def jointLogHamiltonian (n j : ℕ) (β α : ℝ) (a : Link 4 n→ℝ)
    (p : ℝ × HistoryTangent n j) : ℝ:=
  fixedLogHamiltonian n j β α 1 p.2-chartSource n j β α a p

lemma chartSource_scale (n j : ℕ) (β α : ℝ) (a : Link 4 n→ℝ)
    (p : ℝ × HistoryTangent n j) :
    chartSource n j β α a p=β*chartSource n j 1 α a p := by
  unfold chartSource phaseSource
  dsimp only [ContinuousMap.coe_mk]
  ring

lemma jointLogHamiltonian_correction (n j : ℕ) (β α : ℝ) (a : Link 4 n→ℝ)
    (p : ℝ × HistoryTangent n j) :
    jointLogHamiltonian n j β α a p-β*jointClassical n j α a p=
      fixedLogHamiltonian n j β α 1 p.2-β*fixedChartAction n j α 1 p.2 := by
  rw [jointLogHamiltonian,jointClassical_eq,chartSource_scale]
  ring

lemma contDiffAt_jointLogHamiltonian (n j : ℕ) (β α : ℝ) (a : Link 4 n→ℝ)
    (x : ℝ) (B : HistoryTangent n j) {r : ℝ} (hr : 0≤r) (hrs : r≤1/66)
    (hB : ∀i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (jointLogHamiltonian n j β α a) (x,B) := by
  exact ((contDiffAt_logHamiltonian n j β α 1 B hr hrs hB).comp (x,B) contDiffAt_snd).sub
    ((contDiff_chartSource n j β α a).contDiffAt.of_le (by norm_num))

private lemma deriv2_sub {f g : ℝ→ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun t=>f t-g t)) 0=deriv (deriv f) 0-deriv (deriv g) 0 := by
  have he : (fun t=>f t-g t)=fun t=>f t+(-1:ℝ)*g t := by funext t;ring
  rw [he,deriv_deriv_add_of_contDiffAt hf (contDiffAt_const.mul hg),deriv2_const_mul]
  ring

theorem jointLogHamiltonian_second_error (n j : ℕ) {β α : ℝ} (hs : 0≤α*β)
    (a : Link 4 n→ℝ) (x z : ℝ) (B A : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrs : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    |fderiv ℝ (fderiv ℝ (jointLogHamiltonian n j β α a)) (x,B) (z,A) (z,A)-
      β*fderiv ℝ (fderiv ℝ (jointClassical n j α a)) (x,B) (z,A) (z,A)|≤
        (4194304+64*Real.exp 2)*SU2HaarLaplace.coordinateMass A := by
  have hreg:=contDiffAt_jointLogHamiltonian n j β α a x B hr hrs hB
  have hregC:=contDiffAt_jointClassical n j α a x B
    (wellCentered_fixedChart n j 1 B hr hrs hB)
  have hc (f : (ℝ × HistoryTangent n j)→ℝ) (hf : ContDiffAt ℝ 2 f (x,B)) :
      ContDiffAt ℝ 2 (fun t : ℝ=>f (x+t*z,B+t • A)) 0 := by
    have hh : ContDiffAt ℝ 2 f ((fun t : ℝ=>(x+t*z,B+t • A)) 0):=by
      simpa only [zero_mul,zero_smul,add_zero] using hf
    exact ContDiffAt.comp (g:=f) (f:=fun t : ℝ=>(x+t*z,B+t • A)) (0:ℝ) hh (by fun_prop)
  have he : (fun t : ℝ=>jointLogHamiltonian n j β α a (x+t*z,B+t • A)-
      β*jointClassical n j α a (x+t*z,B+t • A))=
      fun t=>fixedLogHamiltonian n j β α 1 (B+t • A)-β*fixedChartAction n j α 1 (B+t • A) :=
    funext (fun t=>jointLogHamiltonian_correction n j β α a (x+t*z,B+t • A))
  have hd:=congrArg (fun f : ℝ→ℝ=>deriv (deriv f) 0) he
  have hfine : ContDiffAt ℝ 2 (fun t : ℝ=>fixedLogHamiltonian n j β α 1 (B+t • A)) 0 := by
    have hh : ContDiffAt ℝ 2 (fixedLogHamiltonian n j β α 1)
        ((fun t : ℝ=>B+t • A) 0):=by
      simpa only [zero_smul,add_zero] using contDiffAt_logHamiltonian n j β α 1 B hr hrs hB
    exact ContDiffAt.comp (g:=fixedLogHamiltonian n j β α 1)
      (f:=fun t : ℝ=>B+t • A) (0:ℝ) hh (by fun_prop)
  rw [deriv2_sub (hc _ hreg) (contDiffAt_const.mul (hc _ hregC)),
    deriv2_sub (f:=fun t : ℝ=>fixedLogHamiltonian n j β α 1 (B+t • A))
      (g:=fun t : ℝ=>β*fixedChartAction n j α 1 (B+t • A)) hfine
      (contDiffAt_const.mul (fixedChartAction_regular n j 1 B A hr hrs hB)),
    deriv2_const_mul,deriv2_const_mul] at hd
  have h1:=deriv2_ray_at hreg (z,A)
  have h2:=deriv2_ray_at hregC (z,A)
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] at h1 h2
  rw [←h1,←h2,hd]
  exact fixedLogHamiltonian_second_error n j hs 1 B A hr hrs hB

def jointBeta (α : ℝ) (j : ℕ) : ℝ:=4*(4194304+64*Real.exp 2)/jointInnerRate α j

lemma jointBeta_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<jointBeta α j := by
  have hδ:=jointInnerRate_pos hα j
  unfold jointBeta
  positivity

lemma jointInnerRate_le_fixedNoiseRate {α : ℝ} (hα : 0<α) (j : ℕ) :
    jointInnerRate α j≤fixedNoiseRate α j := by
  have hκ:=localHistoryCoercivity_pos hα
  have hc:=fixedNoiseRate_pos hα j
  have hγ:=fixedClassicalHessianRate_pos hα j
  have hπ : (4:ℝ)≤Real.pi^2:=by nlinarith [Real.two_le_pi]
  have hγc : fixedClassicalHessianRate α j≤fixedNoiseRate α j := by
    unfold fixedClassicalHessianRate
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith only [hπ,hc]
  have hδγ : jointInnerRate α j≤fixedClassicalHessianRate α j := by
    unfold jointInnerRate
    apply (div_le_iff₀ (by positivity : (0:ℝ)<4*(α+localHistoryCoercivity α))).mpr
    have hκle : localHistoryCoercivity α≤4*(α+localHistoryCoercivity α):=by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hκle hγ.le]
  exact hδγ.trans hγc

/-- The present joint logarithmic-chart threshold grows at least geometrically. -/
lemma pow_le_jointBeta {α : ℝ} (hα : 0<α) (j : ℕ) :
    (17:ℝ)^j≤jointBeta α j := by
  let P:=fixedNoiseFactor α j*(SU2WilsonAveragedEntropy.curvatureAmplification α j+1)
  have hF:=fixedNoiseFactor_pos hα j
  have hA:=SU2WilsonAveragedEntropy.curvatureAmplification_pos hα j
  have hP : 0<P:=by dsimp only [P];positivity
  have hpow : (17:ℝ)^j≤fixedNoiseFactor α j := by
    unfold fixedNoiseFactor
    have hq : 0≤32/α:=by positivity
    have hc : (1:ℝ)≤2*(65536+32/α):=by linarith only [hq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ)≤17^j)
  have hFP : fixedNoiseFactor α j≤P := by
    dsimp only [P]
    nlinarith only [mul_nonneg hF.le hA.le]
  have hδ:=jointInnerRate_pos hα j
  have hδP : jointInnerRate α j*P≤1 := by
    have hh:=mul_le_mul_of_nonneg_right (jointInnerRate_le_fixedNoiseRate hα j) hP.le
    have he : fixedNoiseRate α j*P=1 := by
      change P⁻¹*P=1
      exact inv_mul_cancel₀ hP.ne'
    rwa [he] at hh
  have hPB : P≤jointBeta α j := by
    unfold jointBeta
    apply (le_div_iff₀ hδ).mpr
    have he:=Real.exp_pos (2:ℝ)
    nlinarith only [hδP,he]
  exact hpow.trans (hFP.trans hPB)

/-- A depth certified by this threshold is at most logarithmic in beta. -/
theorem depth_le_log_of_jointBeta_le {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : jointBeta α j≤β) : (j:ℝ)≤Real.log β/Real.log 17 := by
  have hp : 0<(17:ℝ)^j:=by positivity
  have hl:=Real.log_le_log hp ((pow_le_jointBeta hα j).trans hβ)
  rw [Real.log_pow] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<17))).mpr hl

private lemma succ_sq_le_seventeen_pow (j : ℕ) : ((j:ℝ)+1)^2≤(17:ℝ)^j := by
  induction j with
  | zero=>norm_num
  | succ j ih=>
    rw [Nat.cast_add,Nat.cast_one,pow_succ (17:ℝ) j]
    nlinarith only [ih,(Nat.cast_nonneg j : (0:ℝ)≤(j:ℝ))]

/-- This threshold cannot certify a positive linear-in-beta depth horizon.
This is a restriction of the certificate, not a bound on the actual kernel. -/
theorem not_jointBeta_le_of_linear_depth {α c β : ℝ} (hα : 0<α) (hc : 0<c)
    (j : ℕ) (hβ : 1/c^2<β) (hj : c*β≤(j:ℝ)) : ¬jointBeta α j≤β := by
  intro hcert
  have hβpos : 0<β:=(jointBeta_pos hα j).trans_le hcert
  have hsq : (j:ℝ)^2≤β := by
    have hh:=(succ_sq_le_seventeen_pow j).trans ((pow_le_jointBeta hα j).trans hcert)
    nlinarith only [hh,(Nat.cast_nonneg j : (0:ℝ)≤(j:ℝ))]
  have hmul:=mul_le_mul hj hj (mul_nonneg hc.le hβpos.le) (Nat.cast_nonneg j : (0:ℝ)≤(j:ℝ))
  have hbig : (1:ℝ)<β*c^2:=(div_lt_iff₀ (sq_pos_of_pos hc)).mp hβ
  have hstrict:=mul_lt_mul_of_pos_right hbig hβpos
  nlinarith only [hsq,hmul,hstrict]

theorem jointLogHamiltonian_hessian_gap {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : jointBeta α j≤β)
    (n : ℕ) (x z : ℝ) (B A : HistoryTangent n j)
    (hx : |x|≤jointRadius α j) (hB : ∀i,‖B i‖≤jointRadius α j) :
    β*localHistoryCoercivity α/4*z^2+β*jointInnerRate α j/4*SU2HaarLaplace.coordinateMass A≤
      fderiv ℝ (fderiv ℝ (jointLogHamiltonian n j β α (probeProfile n))) (x,B) (z,A) (z,A) := by
  have hβ0 : 0≤β:=(jointBeta_pos hα j).le.trans hβ
  have hδ:=jointInnerRate_pos hα j
  have hM : 0≤SU2HaarLaplace.coordinateMass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hpay : 4194304+64*Real.exp 2≤β*jointInnerRate α j/4 := by
    have hh:=(div_le_iff₀ hδ).mp hβ
    change 4*(4194304+64*Real.exp 2)≤β*jointInnerRate α j at hh
    linarith only [hh]
  have hpayM:=mul_le_mul_of_nonneg_right hpay hM
  have hclass:=mul_le_mul_of_nonneg_left
    (jointClassical_hessian_gap hα j n x z B A hx hB) hβ0
  have herr:=(abs_le.mp (jointLogHamiltonian_second_error n j (mul_nonneg hα.le hβ0)
    (probeProfile n) x z B A (jointRadius_pos hα j).le
    ((jointRadius_le α j).trans (by norm_num)) hB)).1
  nlinarith only [hpayM,hclass,herr]

theorem exp_neg_jointLogHamiltonian (n j : ℕ) (β α : ℝ) (a : Link 4 n→ℝ)
    (x : ℝ) (B : HistoryTangent n j) (hB : B∈logDomain (NoiseIndex n j)) :
    Real.exp (-jointLogHamiltonian n j β α a (x,B))=
      productJacobian B*Real.exp (-historyCost n j β α
        (profileField n a x,fixedChart n j 1 B)) := by
  have hd:=historyCost_difference n β α j (profileField n a x) 1 (fixedChart n j 1 B)
  rw [retainedSource_profile] at hd
  rw [jointLogHamiltonian]
  have he : -(fixedLogHamiltonian n j β α 1 (x,B).2-chartSource n j β α a (x,B))=
      -fixedLogHamiltonian n j β α 1 B+chartSource n j β α a (x,B) := by ring
  rw [he,Real.exp_add,exp_neg_fixedLogHamiltonian β α 1 B hB]
  change (productJacobian B*Real.exp (-fixedChartCost n j β α 1 B))*
    Real.exp (phaseSource n j β α a x (fixedChart n j 1 B))=_
  rw [mul_assoc,←Real.exp_add]
  apply congrArg (fun q : ℝ=>productJacobian B*Real.exp q)
  change -historyCost n j β α (1,fixedChart n j 1 B)+
    phaseSource n j β α a x (fixedChart n j 1 B)=-historyCost n j β α _
  linarith only [hd]

section ProductBallMarginal
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma productBalls_marginal_hessian_lower {r : ℝ} (hr : 0<r)
    (H : ℝ × (ι × κ→ℝ)→ℝ) (hH : ContDiff ℝ 2 H) (x c d : ℝ) (hd : 0<d)
    (hfull : ∀b∈Icc (fun _=>-r) (fun _=>r),∀v : ℝ × (ι × κ→ℝ),
      c*v.1^2+d*(∑i,(v.2 i)^2)≤fderiv ℝ (fderiv ℝ H) (x,b) v v) :
    c≤fderiv ℝ (fderiv ℝ (fun t=>-Real.log (∫b in productBalls r,Real.exp (-H (t,b))))) x 1 1 := by
  let L:=ContinuousLinearMap.fst ℝ ℝ (ι × κ→ℝ)
  let K:=fun p : ℝ × (ι × κ→ℝ)=>H p+(-c/2)*(L p)^2
  have hsq : ContDiff ℝ 2 (fun p : ℝ × (ι × κ→ℝ)=>(L p)^2):=L.contDiff.pow 2
  have hK : ContDiff ℝ 2 K:=hH.add (contDiff_const.mul hsq)
  have hh (p v : ℝ × (ι × κ→ℝ)) :
      fderiv ℝ (fderiv ℝ K) p v v=fderiv ℝ (fderiv ℝ H) p v v-c*v.1^2 := by
    dsimp only [K]
    rw [hessian_add _ _ hH (contDiff_const.mul hsq),hessian_const_mul _ _ hsq,
      hessian_square_linear]
    change _+(-c/2)*(2*v.1*v.1)=_
    ring
  have hv:=variance_score_productBalls_le hr K hK x hd
    (by
      intro b hb v
      rw [hh]
      have hm : 0≤∑i,(v.2 i)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
      have h:=hfull b hb v
      nlinarith only [h,mul_nonneg hd.le hm])
    (by
      intro b hb w
      rw [hh]
      have h:=hfull b hb (0,w)
      simpa only [Prod.fst,Prod.snd,zero_pow (by decide : 2≠0),mul_zero,zero_add,sub_zero] using h)
    (1:ℝ)
  have hid:=variance_score_eq_hessian_sub_marginal K hK (productBalls_isCompact hr.le)
    (fun y=>productBalls_partition_pos hr _ (by fun_prop)) x (1:ℝ)
  have hnonneg : 0≤fderiv ℝ (fderiv ℝ
      (fun t=>-Real.log (∫b in productBalls r,Real.exp (-K (t,b))))) x 1 1 := by
    rw [hid] at hv
    linarith only [hv]
  let g:=fun t : ℝ=>-Real.log (∫b in productBalls r,Real.exp (-H (t,b)))
  have hZ (t : ℝ) : 0<∫b in productBalls r,Real.exp (-H (t,b)):=
    productBalls_partition_pos hr _ (by fun_prop)
  have hg : ContDiff ℝ 2 g:=
    ((contDiff_two_integral_compact _ hH.neg.exp (productBalls_isCompact hr.le)).log
      (fun t=>(hZ t).ne')).neg
  have he : (fun t : ℝ=>-Real.log (∫b in productBalls r,Real.exp (-K (t,b))))=
      fun t=>g t+(-c/2)*t^2 := by
    funext t
    have hpart : (∫b in productBalls r,Real.exp (-K (t,b)))=
        Real.exp (c/2*t^2)*(∫b in productBalls r,Real.exp (-H (t,b))) := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun (productBalls_isCompact hr.le).measurableSet
      intro b _
      dsimp only
      rw [←Real.exp_add]
      congr 1
      change -(H (t,b)+(-c/2)*t^2)=_
      ring
    rw [hpart,Real.log_mul (Real.exp_pos _).ne' (hZ t).ne',Real.log_exp]
    dsimp only [g]
    ring
  rw [he,hessian_add _ _ hg (by fun_prop),hessian_const_mul _ _ (by fun_prop)] at hnonneg
  have hs : fderiv ℝ (fderiv ℝ (fun t : ℝ=>t^2)) x 1 1=2 := by
    have h:=hessian_square_linear (ContinuousLinearMap.id ℝ ℝ) x 1 1
    simpa only [ContinuousLinearMap.id_apply,mul_one] using h
  rw [hs] at hnonneg
  linarith only [hnonneg]

end ProductBallMarginal

def responseRadius (α : ℝ) (j : ℕ) : ℝ:=jointRadius α j/8

def chartLogMarginal (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (t : ℝ) : ℝ:=
  -Real.log (∫b : S × Fin 3→ℝ in productBalls (responseRadius α j),Real.exp (-jointLogHamiltonian n j β α (probeProfile n)
      (t,insertCoordinates S (blockCoordinates b))))

theorem chartLogMarginal_regular_and_gap {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : jointBeta α j≤β) (n : ℕ) (S : Finset (NoiseIndex n j)) :
    ContDiff ℝ 2 (chartLogMarginal n j β α S) ∧
    ∀x : ℝ,|x|≤responseRadius α j→β*localHistoryCoercivity α/4≤
      fderiv ℝ (fderiv ℝ (chartLogMarginal n j β α S)) x 1 1 := by
  let R:=jointRadius α j
  let r:=responseRadius α j
  let A : (S × Fin 3→ℝ)→L[ℝ]HistoryTangent n j:=
    (insertCoordinates S).comp (blockCoordinates (ι:=S) (κ:=Fin 3)).toContinuousLinearMap
  have hR : 0<R:=jointRadius_pos hα j
  have hr : 0<r:=div_pos hR (by norm_num)
  have hsmall : R≤1/66:=(jointRadius_le α j).trans (by norm_num)
  obtain ⟨F,hF,hFeq⟩:=exists_contDiff_extension_ball (fixedLogHamiltonian n j β α 1)
    (r:=R/2) (R:=R) (by positivity) (by linarith) (by
      intro B hB
      exact contDiffAt_logHamiltonian n j β α 1 B hR.le hsmall
        (fun i=>(norm_le_pi_norm B i).trans hB.le))
  let J:=fun p : ℝ × HistoryTangent n j=>F p.2-chartSource n j β α (probeProfile n) p
  have hJ : ContDiff ℝ 2 J:=
    (hF.comp contDiff_snd).sub ((contDiff_chartSource n j β α (probeProfile n)).of_le (by norm_num))
  have hJeq (x : ℝ) (B : HistoryTangent n j) (hB : ‖B‖<R/2) :
      J=ᶠ[𝓝 (x,B)] jointLogHamiltonian n j β α (probeProfile n) := by
    have he:= (hFeq B hB).comp_tendsto
      (continuous_snd.continuousAt.tendsto (x:=(x,B)))
    filter_upwards [he] with p hp
    change F p.2-chartSource n j β α (probeProfile n) p=
      fixedLogHamiltonian n j β α 1 p.2-chartSource n j β α (probeProfile n) p
    change F p.2=fixedLogHamiltonian n j β α 1 p.2 at hp
    rw [hp]
  let P : ℝ × (S × Fin 3→ℝ)→L[ℝ] ℝ × HistoryTangent n j:=
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      (A.comp (ContinuousLinearMap.snd ℝ ℝ _))
  let K:=fun p=>J (P p)
  have hK : ContDiff ℝ 2 K:=hJ.comp P.contDiff
  have hnorm (b : S × Fin 3→ℝ)
      (hb : b∈Icc (fun _=>-r) (fun _=>r)) : ‖A b‖≤2*r:=
    (norm_insertCoordinates_le S (blockCoordinates b)).trans
      ((blockCoordinates_norm_le b).trans
        (mul_le_mul_of_nonneg_left (norm_le_of_mem_symmetric_box hr.le hb) (by norm_num)))
  have hRhalf : 2*r<R/2 := by dsimp only [r,responseRadius,R];linarith
  have he : chartLogMarginal n j β α S=
      fun t=>-Real.log (∫b : S × Fin 3→ℝ in productBalls r,Real.exp (-K (t,b))) := by
    funext t
    unfold chartLogMarginal
    refine congrArg (fun y : ℝ => -Real.log y) ?_
    apply setIntegral_congr_fun (productBalls_isCompact hr.le).measurableSet
    intro b hb
    have hh:=(hJeq t (A b) ((hnorm b (productBalls_subset_box hr.le hb)).trans_lt hRhalf)).self_of_nhds
    change Real.exp (-jointLogHamiltonian n j β α (probeProfile n) (t,A b))=
      Real.exp (-J (t,A b))
    rw [hh]
  have hβpos : 0<β:=(jointBeta_pos hα j).trans_le hβ
  have hδ:=jointInnerRate_pos hα j
  rw [he]
  constructor
  · exact ((contDiff_two_integral_compact _ hK.neg.exp (productBalls_isCompact hr.le)).log
      (fun t=>(productBalls_partition_pos hr _ (by fun_prop)).ne')).neg
  · intro x hx
    apply productBalls_marginal_hessian_lower hr K hK x
      (β*localHistoryCoercivity α/4) (β*jointInnerRate α j/4) (by positivity)
    intro b hb v
    rw [hessian_comp_linear_apply J hJ P]
    change β*localHistoryCoercivity α/4*v.1^2+β*jointInnerRate α j/4*(∑i,(v.2 i)^2)≤
      fderiv ℝ (fderiv ℝ J) (x,A b) (v.1,A v.2) (v.1,A v.2)
    rw [(hJeq x (A b) ((hnorm b hb).trans_lt hRhalf)).fderiv.fderiv_eq]
    have hh:=jointLogHamiltonian_hessian_gap hα j hβ n x v.1 (A b) (A v.2)
      (hx.trans (by dsimp only [r,responseRadius,R];linarith))
      (fun i=>(norm_le_pi_norm (A b) i).trans
        ((hnorm b hb).trans (by dsimp only [r,responseRadius,R];linarith)))
    have hmass : SU2HaarLaplace.coordinateMass (A v.2)=∑i,(v.2 i)^2 := by
      change (∑i,‖insertCoordinates S (blockCoordinates v.2) i‖^2)=_
      rw [sum_norm_sq_insertCoordinates,blockCoordinates_norm_square]
    rwa [hmass] at hh

theorem chartLogMarginal_second_lower {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : jointBeta α j≤β) (n : ℕ) (S : Finset (NoiseIndex n j)) {x : ℝ} (hx : |x|≤responseRadius α j) :
    β*localHistoryCoercivity α/4≤deriv (deriv (chartLogMarginal n j β α S)) x := by
  obtain ⟨hc,hgap⟩:=chartLogMarginal_regular_and_gap hα j hβ n S
  have h:=hgap x hx
  have hderiv : fderiv ℝ (fderiv ℝ (chartLogMarginal n j β α S)) x 1 1=
      deriv (deriv (chartLogMarginal n j β α S)) x := by
    have hd:=(hasFDerivAt_directional _ hc x (1:ℝ)).hasDerivAt.deriv
    simpa only [fderiv_apply_one_eq_deriv,ContinuousLinearMap.flip_apply] using hd.symm
  rwa [hderiv] at h

lemma real_quadratic_lower (f : ℝ→ℝ) (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) {r : ℝ} (hr : 0≤r)
    (c : ℝ) (hcurv : ∀x,|x|≤r→c≤deriv (deriv f) x) {t : ℝ} (ht : |t|≤r) :
    c/2*t^2≤f t-f 0-t*deriv f 0 := by
  let g:=fun x : ℝ=>f x-(c/2)*x^2
  have hg : Differentiable ℝ g:=hf.sub (by fun_prop)
  have hd (x : ℝ) : HasDerivAt g (deriv f x-c*x) x := by
    convert! (hf x).hasDerivAt.sub (((hasDerivAt_id x).pow 2).const_mul (c/2)) using 1
    simp only [id_eq]
    ring
  have he : deriv g=fun x=>deriv f x-c*x:=funext (fun x=>(hd x).deriv)
  have hdg : Differentiable ℝ (deriv g) := by rw [he];exact hdf.sub (by fun_prop)
  have hd2 (x : ℝ) : deriv (deriv g) x=deriv (deriv f) x-c := by
    rw [he]
    have hh:=((hdf x).hasDerivAt.sub ((hasDerivAt_id x).const_mul c))
    change HasDerivAt (fun y : ℝ=>deriv f y-c*y) (deriv (deriv f) x-c*1) x at hh
    simpa only [mul_one] using hh.deriv
  have hconv : ConvexOn ℝ (Icc (-r) r) g:=convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    hg.differentiableOn hdg.differentiableOn (by
      intro x hx
      change 0≤deriv (deriv g) x
      rw [hd2]
      exact sub_nonneg.mpr (hcurv x (abs_le.mpr hx)))
  have h0 : (0:ℝ)∈Icc (-r) r:=⟨by linarith,hr⟩
  have htmem : t∈Icc (-r) r:=abs_le.mp ht
  have hsupport : g 0+t*deriv g 0≤g t := by
    rcases lt_trichotomy 0 t with hpos|hzero|hneg
    · have hh:=hconv.deriv_le_slope h0 htmem hpos (hg 0)
      rw [slope_def_field,sub_zero] at hh
      have hh':=(le_div_iff₀ hpos).mp hh
      linarith only [hh']
    · subst t;simp
    · have hh:=hconv.slope_le_deriv htmem h0 hneg (hg 0)
      rw [slope_def_field,zero_sub] at hh
      have hh':=(div_le_iff₀ (neg_pos.mpr hneg)).mp hh
      linarith only [hh']
  rw [he] at hsupport
  dsimp only [g] at hsupport
  norm_num only [zero_pow (by decide : 2≠0),mul_zero,sub_zero] at hsupport
  linarith only [hsupport]

theorem chartLogMarginal_centered_lower {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : jointBeta α j≤β) (n : ℕ) (S : Finset (NoiseIndex n j))
    {t : ℝ} (ht : |t|≤responseRadius α j) :
    β*localHistoryCoercivity α/8*t^2≤chartLogMarginal n j β α S t-
      chartLogMarginal n j β α S 0-t*deriv (chartLogMarginal n j β α S) 0 := by
  obtain ⟨hc,hgap⟩:=chartLogMarginal_regular_and_gap hα j hβ n S
  have hd : ContDiff ℝ 1 (deriv (chartLogMarginal n j β α S)):=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1:ℕ∞ω)+1) (chartLogMarginal n j β α S) from hc)).2.2
  have hh:=real_quadratic_lower _ (hc.differentiable (by norm_num))
    (hd.differentiable (by norm_num))
    (div_pos (jointRadius_pos hα j) (by norm_num)).le (β*localHistoryCoercivity α/4)
    (fun x hx=>chartLogMarginal_second_lower hα j hβ n S hx) ht
  convert! hh using 1
  ring

lemma curl_mass_upper (n : ℕ) (a : Link 4 n→ℝ) :
    (∑p : Plaquette 4 n,(WilsonMaxwellBlock.curl a p)^2)≤24*∑l : Link 4 n,(a l)^2 := by
  have hcurl (p : Plaquette 4 n) : (WilsonMaxwellBlock.curl a p)^2≤
      4*∑i : Fin 4,(a (linkAt p i))^2 := by
    let v : Fin 4→ℝ:=![a (linkAt p 0),a (linkAt p 1),-a (linkAt p 2),-a (linkAt p 3)]
    have h:=sq_sum_le_card_mul_sum_sq (s:=univ) (f:=v)
    simpa [v,Fin.sum_univ_four,WilsonMaxwellBlock.curl,WilsonMaxwellBlock.curlAt,
      linkAt,sub_eq_add_neg] using h
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hcurl p)
  rw [←Finset.mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total (fun l : Link 4 n=>(a l)^2)] at h
  nlinarith only [h]

lemma coarseAction_profile_upper (n : ℕ) (a : Link 4 n→ℝ) (t : ℝ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a t)≤
      12*t^2*∑l : Link 4 n,(a l)^2 := by
  rw [totalAction_profile]
  have hc (p : Plaquette 4 n) : 1-Real.cos (t*WilsonMaxwellBlock.curl a p)≤
      t^2/2*(WilsonMaxwellBlock.curl a p)^2 := by
    have hh : 1-(t*WilsonMaxwellBlock.curl a p)^2/2≤Real.cos (t*WilsonMaxwellBlock.curl a p):=
      Real.one_sub_sq_div_two_le_cos
    nlinarith only [hh]
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hc p)
  rw [←Finset.mul_sum] at h
  have hb:=mul_le_mul_of_nonneg_left (curl_mass_upper n a) (show 0≤t^2/2 by positivity)
  nlinarith only [h,hb]

lemma coarseAction_probe_lower (n : ℕ) (t : ℝ) :
    1-Real.cos t≤SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t) := by
  rw [totalAction_profile]
  have h:=Finset.single_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>
    sub_nonneg.mpr (Real.cos_le_one (t*WilsonMaxwellBlock.curl (probeProfile n) p)))
    (mem_univ (probePlaquette n))
  simpa only [probeProfile,curl_single_first,mul_one] using h


end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedMarginalCurvature
