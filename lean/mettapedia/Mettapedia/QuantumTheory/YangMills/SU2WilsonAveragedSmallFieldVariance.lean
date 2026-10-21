import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
import Mettapedia.ProbabilityTheory.LogConcave
import Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField

/-!
# Nonlinear small-field variance for the actual averaged Wilson history

The full normalized kernel and logarithmic Haar Jacobian remain explicit.
Multivariate C2 regularity identifies the proved ordinary-ray lower bound
with the actual Frechet Hessian throughout the small chart.

For alpha>0 and j+1 eliminated levels, use the positive gamma_j,r_j,B_j
of `SU2WilsonAveragedSmallFieldHessian`. At beta>=B_j and
0<r<=r_j/4, the actual rooted Haar posterior conditioned on that product
chart satisfies Var(F)<=2 E(gradient majorant)/(beta*gamma_j).
These constants precede volume and every flat retained field. Their depth
dependence is retained. The original finest Wilson plaquette potential has
gradient norm at most12 and squared gradient majorant144, hence variance
at most288/(beta*gamma_j). The physical beta times plaquette mark has
variance at most288*beta/gamma_j.

The same coefficients hold on every selected coordinate region with frozen
exterior norms at most2r. Exact exponentiation identifies both the full
chart law and every frozen law with their actual Haar kernels. The frozen
weight is the original full history weight with the exterior fixed; its
normalizer remains. The outside Haar Jacobian cancels only as an explicit
constant in a normalized tilt. The frozen kernel agrees with the existing
weighted integration map, rather than assuming an independent prior after
integration.

These are small-field-conditioned estimates. At fixed finite beta the
whole-volume small chart has vanishing mass, as proved in
`SU2WilsonAveragedFiniteEnergy`. No deconditioning, local bad-region upper
bound, spatial distance decay or finite-temperature relative free-energy
ordering follows here. Regional bad-field control and the signed entropy
comparison remain separate obligations.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
open Finset Filter Set MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldVariance
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel SU2WilsonAveragedBlock
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedHessian
open SU2WilsonAveragedLinearization
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory
open SU2WilsonAveragedLaplace SU2WilsonAveragedFixedRoot SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedNormalizer
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedFiniteEnergy
open Mettapedia.ProbabilityTheory.LogConcave

lemma wellCentered_fixedChart (n j : ℕ) (V : Field n) (B : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    WellCentered n j (fixedChart n j V B) := by
  have hh:=relative_fixedChart_ray n j V B 0 hr (by linarith : r≤1) hB
  have hc:=hh.wellCentered (by positivity) (by linarith : 3*r≤1/22)
    (fun _=>V) (aligned_fixedRay n j V 0)
  simpa only [zero_smul,add_zero] using hc

lemma contDiffAt_penalty (n : ℕ) : ∀j (V : Field n) (B : HistoryTangent n j),
    WellCentered n j (fixedChart n j V B) →
    ContDiffAt ℝ ω (fun A : HistoryTangent n j=>historyPenalty n j (V,fixedChart n j V A)) B := by
  intro j
  induction j with
  | zero=>
    intro V B hc
    change ContDiffAt ℝ ω (fun A : HistoryTangent n 0=>softPenalty V (fixedChart n 0 V A)) B
    unfold softPenalty pairing
    apply ContDiffAt.sum
    intro l _
    have hM:=contDiff_mean_fixedChart n 0 V l
    have hz : mean (fixedChart n 0 V B) l≠0:=norm_ne_zero_iff.mp (ne_of_gt (by linarith [hc l]))
    exact (hM.contDiffAt.norm ℝ hz).sub ((contDiff_const.inner ℝ hM).contDiffAt)
  | succ j ih=>
    intro V B hc
    let P (A : HistoryTangent n (j+1)):=finestField n j (fixedChart n j V (fun i=>A (.inl i)))
    let U (A : HistoryTangent n (j+1)):=finestField n (j+1) (fixedChart n (j+1) V A)
    have hp : ContDiff ℝ ω (fun A : HistoryTangent n (j+1)=>(fun i : NoiseIndex n j=>A (.inl i))):=by fun_prop
    have hP (l : Link 4 (scaleIndex n (j+1))) : ContDiff ℝ ω (fun A=>quaternion (P A l)):=
      (contDiff_finest_fixedChart n j V l).comp hp
    have hM (l : Link 4 (scaleIndex n (j+1))) : ContDiff ℝ ω (fun A=>mean (U A) l):=
      contDiff_mean_fixedChart n (j+1) V l
    have hz (l : Link 4 (scaleIndex n (j+1))) : mean (U B) l≠0:=by
      have hh : (1/2:ℝ)≤‖mean (U B) l‖:=hc.1 l
      exact norm_ne_zero_iff.mp (ne_of_gt (by linarith only [hh]))
    have hnew : ContDiffAt ℝ ω (fun A=>softPenalty (P A) (U A)) B:=by
      unfold softPenalty pairing
      apply ContDiffAt.sum
      intro l _
      exact ((hM l).contDiffAt.norm ℝ (hz l)).sub (((hP l).inner ℝ (hM l)).contDiffAt)
    have hprev:=(ih V (fun i=>B (.inl i)) hc.2).comp B hp.contDiffAt
    exact hnew.add hprev

lemma contDiffAt_classical (n j : ℕ) (α : ℝ) (V : Field n) (B : HistoryTangent n j)
    (hc : WellCentered n j (fixedChart n j V B)) :
    ContDiffAt ℝ ω (fixedChartAction n j α V) B := by
  exact (contDiff_action_components (fun A=>finestField n j (fixedChart n j V A))
    (contDiff_finest_fixedChart n j V)).contDiffAt.add
      (contDiffAt_const.mul (contDiffAt_penalty n j V B hc))

lemma contDiffAt_normalizer (n : ℕ) (s : ℝ) : ∀j (V : Field n) (B : HistoryTangent n j),
    WellCentered n j (fixedChart n j V B) →
    ContDiffAt ℝ 2 (fun A : HistoryTangent n j=>historyNormalizerRemainder n s j (fixedChart n j V A)) B := by
  intro j
  induction j with
  | zero=>
    intro V B hc
    change ContDiffAt ℝ 2 (fun A : HistoryTangent n 0=>∑l : Link 4 n,radialRemainder s ‖mean (fixedChart n 0 V A) l‖) B
    apply ContDiffAt.sum
    intro l _
    have hz : mean (fixedChart n 0 V B) l≠0:=norm_ne_zero_iff.mp (ne_of_gt (by linarith [hc l]))
    exact (contDiff_radialRemainder s).contDiffAt.comp B
      (((contDiff_mean_fixedChart n 0 V l).contDiffAt.norm ℝ hz).of_le (by simp))
  | succ j ih=>
    intro V B hc
    have hp : ContDiff ℝ 2 (fun A : HistoryTangent n (j+1)=>(fun i : NoiseIndex n j=>A (.inl i))):=by fun_prop
    have hnew : ContDiffAt ℝ 2 (fun A : HistoryTangent n (j+1)=>
        ∑l : Link 4 (scaleIndex n (j+1)),radialRemainder s
          ‖mean (finestField n (j+1) (fixedChart n (j+1) V A)) l‖) B:=by
      apply ContDiffAt.sum
      intro l _
      have hz : mean (finestField n (j+1) (fixedChart n (j+1) V B)) l≠0:=by
        have hh : (1/2:ℝ)≤‖mean (finestField n (j+1) (fixedChart n (j+1) V B)) l‖:=hc.1 l
        exact norm_ne_zero_iff.mp (ne_of_gt (by linarith only [hh]))
      exact (contDiff_radialRemainder s).contDiffAt.comp B
        (((contDiff_mean_fixedChart n (j+1) V l).contDiffAt.norm ℝ hz).of_le (by simp))
    have hprev:=(ih V (fun i=>B (.inl i)) hc.2).comp B hp.contDiffAt
    exact hnew.add hprev

lemma contDiffAt_logHamiltonian (n j : ℕ) (β α : ℝ) (V : Field n) (B : HistoryTangent n j)
    {r : ℝ} (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r) :
    ContDiffAt ℝ 2 (fixedLogHamiltonian n j β α V) B := by
  have hc:=wellCentered_fixedChart n j V B hr hrsmall hB
  have hclass:= (contDiffAt_classical n j α V B hc).of_le (by norm_num : (2:ℕ∞ω)≤ω)
  have hnorm:=contDiffAt_normalizer n (α*β) j V B hc
  have hcost : ContDiffAt ℝ 2 (fixedChartCost n j β α V) B:=by
    have he : fixedChartCost n j β α V=(fun A=>β*fixedChartAction n j α V A+
        historyNormalizerRemainder n (α*β) j (fixedChart n j V A)):=
      funext (fixedChartCost_eq_classical n j β α V)
    rw [he]
    exact (contDiffAt_const.mul hclass).add hnorm
  apply hcost.add
  apply ContDiffAt.sum
  intro i _
  have hb : ‖B i‖<Real.pi:=(hB i).trans_lt (hrsmall.trans_lt (by linarith [Real.two_le_pi]))
  have hf : ContDiffAt ℝ 2 haarPotential (B i):=
    (contDiffAt_haarPotential hb).of_le (by norm_num : (2:ℕ∞ω)≤ω)
  have hi : ContDiffAt ℝ 2 (fun A : HistoryTangent n j=>A i) B:=by fun_prop
  have hh:=hf.comp B hi
  exact hh

theorem logHamiltonian_frechet_hessian_gap {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : fixedSmallFieldBeta α j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (B A : HistoryTangent n j)
    (hB : ∀i,‖B i‖≤fixedSmallFieldRadius α j) :
    (β*fixedClassicalHessianRate α j/2)*SU2HaarLaplace.coordinateMass A≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B A A := by
  have h:=fixedLogHamiltonian_hessian_gap hα j hβ n V hV B A hB
  rw [deriv2_ray_at (contDiffAt_logHamiltonian n j β α V B
    (fixedSmallFieldRadius_pos hα j).le
    ((fixedSmallFieldRadius_le α j).trans (by norm_num : (1:ℝ)/128≤1/66)) hB) A] at h
  exact h

def localRadius (α : ℝ) (j : ℕ) : ℝ:=fixedSmallFieldRadius α j/4

lemma localRadius_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<localRadius α j:=
  div_pos (fixedSmallFieldRadius_pos hα j) (by norm_num)

/-- Exactly the actual logarithmic Hamiltonian, restricted and normalized
on the smaller product chart. No full-law concentration is asserted. -/
def logSmallFieldLaw (n j : ℕ) (β α r : ℝ) (V : Field n) : Measure (HistoryTangent n j):=
  (volume.restrict (Metric.ball 0 r)).tilted (fun A=>-fixedLogHamiltonian n j β α V A)

lemma logSmallFieldLaw_probability {α : ℝ} (hα : 0<α) (n j : ℕ) (β : ℝ)
    {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j) (V : Field n) :
    IsProbabilityMeasure (logSmallFieldLaw n j β α r V) := by
  apply ball_tilted_probability _ hr
  intro B hB
  apply (contDiffAt_logHamiltonian n j β α V B (fixedSmallFieldRadius_pos hα j).le
    ((fixedSmallFieldRadius_le α j).trans (by norm_num : (1:ℝ)/128≤1/66))
    (fun i=>(norm_le_pi_norm B i).trans ?_)).continuousAt.continuousWithinAt
  have hb : ‖B‖≤r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
  have hs : r≤fixedSmallFieldRadius α j:=by unfold localRadius at hrr;linarith [fixedSmallFieldRadius_pos hα j]
  exact hb.trans hs

/-- Dimension-independent nonlinear variance with actual normalizers and
Haar Jacobian retained. Constants precede volume and every flat V. -/
theorem logSmallFieldLaw_variance_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (F G : HistoryTangent n j → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hgrad : ∀B,‖B‖≤2*r→
      (∑i : NoiseIndex n j × Fin 3,(fderiv ℝ F B (blockCoordinates (Pi.single i 1)))^2)≤G B) :
    _root_.ProbabilityTheory.variance F (logSmallFieldLaw n j β α r V)≤
      (2/(β*fixedClassicalHessianRate α j))*(∫B,G B ∂logSmallFieldLaw n j β α r V) := by
  have hβ0 : 0<β:=(fixedSmallFieldBeta_pos hα j).trans_le hβ
  have hR : 0<fixedSmallFieldRadius α j:=fixedSmallFieldRadius_pos hα j
  have h2r : 2*r<fixedSmallFieldRadius α j:=by unfold localRadius at hrr;linarith only [hrr,hR]
  have h:=euclideanBlock_variance_le hr h2r (fixedLogHamiltonian n j β α V) F G
    (fun B hB=>contDiffAt_logHamiltonian n j β α V B hR.le
      ((fixedSmallFieldRadius_le α j).trans (by norm_num : (1:ℝ)/128≤1/66))
      (fun i=>(norm_le_pi_norm B i).trans hB.le)) hF hG
    (show 0<β*fixedClassicalHessianRate α j/2 from div_pos
      (mul_pos hβ0 (fixedClassicalHessianRate_pos hα j)) (by norm_num))
    (by
      intro B hB A
      exact logHamiltonian_frechet_hessian_gap hα j hβ n V hV B A
        (fun i=>(norm_le_pi_norm B i).trans (hB.trans h2r.le))) hgrad
  dsimp only [logSmallFieldLaw]
  convert! h using 1
  ring

theorem logSmallFieldLaw_variance_linear_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (L : HistoryTangent n j →L[ℝ] ℝ) :
    _root_.ProbabilityTheory.variance L (logSmallFieldLaw n j β α r V)≤
      (2/(β*fixedClassicalHessianRate α j))*‖L‖^2 := by
  have := logSmallFieldLaw_probability hα n j β hr hrr V
  have h:=logSmallFieldLaw_variance_le hα j hβ hr hrr n V hV L (fun _=>‖L‖^2)
    L.contDiff contDiff_const (by
      intro B _
      rw [ContinuousLinearMap.fderiv]
      exact sum_blockBasis_sq_le_opNorm_sq L)
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using h

open WilsonBlockElimination WilsonPinnedIntegral Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Exact conditioning of the original actual rooted Haar posterior. -/
def groupSmallFieldLaw (n j : ℕ) (β α r : ℝ) (V : Field n) : Measure (NoiseConfig n j):=
  _root_.ProbabilityTheory.cond (fixedLaw n j β α V)
    (Set.univ.pi (fun _ : NoiseIndex n j=>chartBall r))

lemma groupSmallFieldLaw_eq_normalized (n j : ℕ) (β α : ℝ) (V : Field n)
    {r : ℝ} (hrπ : r≤Real.pi) :
    groupSmallFieldLaw n j β α r V=
      normalizedLaw (Measure.pi (fun _ : NoiseIndex n j=>smallHaar r)) (fixedWeight n j β α V) := by
  rw [groupSmallFieldLaw,fixedLaw,cond_normalizedLaw volume _ (fixedWeight_pos n j β α V)
    (MeasurableSet.univ_pi (fun _=>measurableSet_chartBall hrπ))]
  rw [MeasureTheory.volume_pi,cond_pi_rectangle]
  · rfl
  · exact fun _=>measurableSet_chartBall hrπ

/-- Exponentiating the logarithmic Hamiltonian gives the actual posterior
conditioned on that same chart, with every Haar and kernel normalizer. -/
theorem measurePreserving_logSmallFieldLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    MeasurePreserving (fun A : HistoryTangent n j=>fun i=>expChart (A i))
      (logSmallFieldLaw n j β α r V) (groupSmallFieldLaw n j β α r V) := by
  have :=smallHaar_probability hr hrπ
  have hm:=measurePreserving_pi
    (fun _ : NoiseIndex n j=>_root_.ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))
    (fun _ : NoiseIndex n j=>smallHaar r) (fun _=>measurePreserving_smallHaar hrπ)
  let W:=fixedWeight n j β α V
  have hw : ∀u,0<W u:=fixedWeight_pos n j β α V
  have h:=measurePreserving_tilted_measurable hm (fun u=>Real.log (W u)) W.continuous.measurable.log
  rw [pi_cond_logHaar_ball_eq hr hrπ] at h
  have hj : Continuous (productJacobian (ι:=NoiseIndex n j)):=by unfold productJacobian;fun_prop
  have hp : ∀ᵐA : HistoryTangent n j ∂volume.restrict (Metric.ball 0 r),0<productJacobian A:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro i _
    have hn : ‖A‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A i).trans_lt hn).trans_le hrπ
  have hi : Integrable (fun A : HistoryTangent n j=>Real.exp (Real.log (productJacobian A)))
      (volume.restrict (Metric.ball 0 r)):=
    ((hj.continuousOn.integrableOn_compact (isCompact_closedBall (0:HistoryTangent n j) r)).mono_set
      Metric.ball_subset_closedBall).congr (hp.mono (fun A hA=>(Real.exp_log hA).symm))
  rw [tilted_tilted hi] at h
  have he : (volume.restrict (Metric.ball (0:HistoryTangent n j) r)).tilted
      ((fun A=>Real.log (productJacobian A))+
        (fun u=>Real.log (W u)) ∘ (fun A i=>expChart (A i)))=
      logSmallFieldLaw n j β α r V:=by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    have ha : A∈logDomain (NoiseIndex n j):=by
      intro i _
      have hn : ‖A‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hA
      simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A i).trans_lt hn).trans_le hrπ
    have hh:=congrArg Real.log (exp_neg_fixedLogHamiltonian β α V A ha)
    rw [Real.log_exp,Real.log_mul (productJacobian_pos ha).ne'
      (fixedWeight_pos n j β α V _).ne'] at hh
    exact hh.symm
  rw [he] at h
  rw [groupSmallFieldLaw_eq_normalized n j β α V hrπ,normalizedLaw_eq_tilted_log _ _ hw]
  exact h

lemma rootedAmplitude_le (n : ℕ) (a : RootIndex n → ℝ) {M : ℝ}
    (hM : 0≤M) (ha : ∀i,a i≤M) (e : Link 4 (doubleIndex n)) : rootedAmplitude n a e≤M := by
  dsimp only [rootedAmplitude]
  generalize (blockIndexEquiv 4 n).symm e=s
  rcases s with (i|i)|j
  · exact hM
  · exact ha _
  · dsimp only
    split_ifs
    · exact hM
    · exact ha _

lemma finestAmplitude_fixed_le (n j : ℕ) (A : HistoryTangent n j)
    (e : Link 4 (scaleIndex n (j+1))) :
    finestAmplitude n j (fixedAmplitudes n j (fun i=>3*‖A i‖)) e≤3*‖A‖ := by
  cases j with
  | zero=>exact rootedAmplitude_le n _ (by positivity) (fun i=>
      mul_le_mul_of_nonneg_left (norm_le_pi_norm A i) (by norm_num)) e
  | succ j=>exact rootedAmplitude_le (scaleIndex n (j+1)) _ (by positivity) (fun i=>
      mul_le_mul_of_nonneg_left (norm_le_pi_norm A (.inr i)) (by norm_num)) e

lemma potential_deriv_bound (U : ℝ → SU2) {a : ℝ}
    (hU : UnitCurveJet (fun t=>quaternion (U t)) 0 a) :
    |deriv (fun t=>SU2WilsonBlockIntegration.potential (U t)) 0|≤a := by
  have he : (fun t=>SU2WilsonBlockIntegration.potential (U t))=
      (fun t=>1-realCLM (quaternion (U t))):=by
    funext t
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,realCLM_apply]
  have hdq:=((hU.smooth.differentiable (by norm_num)).differentiableAt (x:=0)).hasDerivAt
  have hd:=((realCLM.hasFDerivAt).comp_hasDerivAt 0 hdq).const_sub 1
  simp only [Function.comp_def] at hd
  rw [he,hd.deriv,abs_neg]
  have h : ‖realCLM (deriv (fun t=>quaternion (U t)) 0)‖≤a:=
    (realCLM.le_opNorm _).trans ((mul_le_mul_of_nonneg_right norm_realCLM_le (norm_nonneg _)).trans
      (by simpa only [one_mul] using hU.speed))
  simpa only [Real.norm_eq_abs] using h

/-- The original fine Wilson plaquette potential in the actual eliminated history. -/
def finePlaquetteMark (n j : ℕ) (V : Field n) (p : Plaquette 4 (scaleIndex n (j+1)))
    (B : HistoryTangent n j) : ℝ:=
  SU2WilsonBlockIntegration.potential (holonomy (fun i=>finestField n j (fixedChart n j V B) (linkAt p i)))

lemma contDiff_finePlaquetteMark (n j : ℕ) (V : Field n) (p : Plaquette 4 (scaleIndex n (j+1))) :
    ContDiff ℝ ω (finePlaquetteMark n j V p) := by
  let U (B : HistoryTangent n j):=finestField n j (fixedChart n j V B)
  have hU (i : Fin 4) : ContDiff ℝ ω (fun B=>quaternion (U B (linkAt p i))):=
    contDiff_finest_fixedChart n j V (linkAt p i)
  have hQ : ContDiff ℝ ω (fun B=>quaternion (holonomy (fun i=>U B (linkAt p i)))):=by
    simp only [holonomy,quaternion_mul,quaternion_inv_star]
    exact (((hU 0).mul (hU 1)).mul
      ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU 2))).mul
        ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU 3))
  have he : finePlaquetteMark n j V p=(fun B=>1-realCLM
      (quaternion (holonomy (fun i=>U B (linkAt p i))))):=by
    funext B
    rw [finePlaquetteMark,SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,realCLM_apply]
  rw [he]
  exact contDiff_const.sub (realCLM.contDiff.comp hQ)

lemma finePlaquetteMark_fderiv_bound (n j : ℕ) (V : Field n)
    (p : Plaquette 4 (scaleIndex n (j+1))) (B : HistoryTangent n j)
    (hB : ∀i,‖B i‖≤1/66) : ‖fderiv ℝ (finePlaquetteMark n j V p) B‖≤12 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro A
  let U (t : ℝ):=finestField n j (fixedChart n j V (B+t • A))
  let a:=finestAmplitude n j (fixedAmplitudes n j (fun i=>3*‖A i‖))
  have hh:=relative_fixedChart_ray n j V B A (by norm_num : (0:ℝ)≤1/66)
    (by norm_num : (1:ℝ)/66≤1) hB
  have hJ (i : Fin 4) : UnitCurveJet (fun t=>quaternion (U t (linkAt p i))) 0 (a (linkAt p i)):=
    (hh.finest (linkAt p i)).left
  have hQ : UnitCurveJet (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0
      (a (linkAt p 0)+a (linkAt p 1)+a (linkAt p 2)+a (linkAt p 3)):=by
    simpa only [holonomy,quaternion_mul,quaternion_inv_star] using
      (((hJ 0).mul (hJ 1)).mul (hJ 2).conjugate).mul (hJ 3).conjugate
  have hder:=potential_deriv_bound (fun t=>holonomy (fun i=>U t (linkAt p i))) hQ
  have ha (i : Fin 4) : a (linkAt p i)≤3*‖A‖:=finestAmplitude_fixed_le n j A _
  have hder' : |deriv (fun t : ℝ=>finePlaquetteMark n j V p (B+t • A)) 0|≤12*‖A‖:=by
    exact hder.trans (by linarith only [ha 0,ha 1,ha 2,ha 3])
  have hc : HasDerivAt (fun t : ℝ=>B+t • A) A 0:=by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const A).const_add B
  have hf : HasFDerivAt (finePlaquetteMark n j V p)
      (fderiv ℝ (finePlaquetteMark n j V p) B) (B+(0:ℝ) • A):=by
    simpa only [zero_smul,add_zero] using
      ((contDiff_finePlaquetteMark n j V p).differentiable (by simp)).differentiableAt.hasFDerivAt (x:=B)
  have he:= (hf.comp_hasDerivAt 0 hc).deriv
  simp only [Function.comp_def] at he
  rw [he] at hder'
  simpa only [Real.norm_eq_abs] using hder'

theorem logSmallFieldLaw_finePlaquette_variance_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (p : Plaquette 4 (scaleIndex n (j+1))) :
    _root_.ProbabilityTheory.variance (finePlaquetteMark n j V p) (logSmallFieldLaw n j β α r V)≤
      288/(β*fixedClassicalHessianRate α j) := by
  have := logSmallFieldLaw_probability hα n j β hr hrr V
  have hβ0 : 0<β:=(fixedSmallFieldBeta_pos hα j).trans_le hβ
  have h:=logSmallFieldLaw_variance_le hα j hβ hr hrr n V hV (finePlaquetteMark n j V p)
    (fun _=>144) ((contDiff_finePlaquetteMark n j V p).of_le (by simp)) contDiff_const (by
      intro B hB
      have hb : ∀i,‖B i‖≤1/66:=by
        intro i
        have hrj : 2*r≤fixedSmallFieldRadius α j:=by
          unfold localRadius at hrr
          linarith [fixedSmallFieldRadius_pos hα j]
        exact (norm_le_pi_norm B i).trans (hB.trans (hrj.trans
          ((fixedSmallFieldRadius_le α j).trans (by norm_num : (1:ℝ)/128≤1/66))))
      have hgrad:=sum_blockBasis_sq_le_opNorm_sq (fderiv ℝ (finePlaquetteMark n j V p) B)
      have hm:=finePlaquetteMark_fderiv_bound n j V p B hb
      exact hgrad.trans (by nlinarith [norm_nonneg (fderiv ℝ (finePlaquetteMark n j V p) B)]))
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul,div_mul_eq_mul_div,(by norm_num : (2:ℝ)*144=288)] using h

/-- The same original Wilson plaquette as a mark on the independent group coordinates. -/
def groupFinePlaquetteMark (n j : ℕ) (V : Field n) (p : Plaquette 4 (scaleIndex n (j+1))) :
    C(NoiseConfig n j,ℝ):=
  (SU2WilsonAssembly.ScaleTwo.plaquetteAction p).comp
    ⟨fun u=>finestField n j (fixedRootMap n j V u),
      (continuous_finestField n j).comp (continuous_fixedRootMap n V j)⟩

lemma groupFinePlaquetteMark_expChart (n j : ℕ) (V : Field n)
    (p : Plaquette 4 (scaleIndex n (j+1))) (B : HistoryTangent n j) :
    groupFinePlaquetteMark n j V p (fun i=>expChart (B i))=finePlaquetteMark n j V p B := by
  change SU2WilsonAssembly.ScaleTwo.plaquetteAction p
    (finestField n j (fixedChart n j V B))=_
  rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  rfl

/-- A concrete gauge-invariant Wilson observable under the actual Haar
posterior conditioned on the small-field chart. -/
theorem groupSmallFieldLaw_finePlaquette_variance_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (p : Plaquette 4 (scaleIndex n (j+1))) :
    _root_.ProbabilityTheory.variance (groupFinePlaquetteMark n j V p)
      (groupSmallFieldLaw n j β α r V)≤288/(β*fixedClassicalHessianRate α j) := by
  have hrπ : r≤Real.pi:=by
    have hj:=fixedSmallFieldRadius_le α j
    unfold localRadius at hrr
    linarith [Real.two_le_pi]
  have hm:=measurePreserving_logSmallFieldLaw n j β α V hr hrπ
  have hv:=hm.variance_fun_comp (groupFinePlaquetteMark n j V p).continuous.measurable.aemeasurable
  have he : (fun B : HistoryTangent n j=>groupFinePlaquetteMark n j V p (fun i=>expChart (B i)))=
      finePlaquetteMark n j V p:=funext (groupFinePlaquetteMark_expChart n j V p)
  rw [he] at hv
  rw [←hv]
  exact logSmallFieldLaw_finePlaquette_variance_le hα j hβ hr hrr n V hV p

/-- The physical beta times Wilson potential mark retains its normalization. -/
theorem groupSmallFieldLaw_wilsonScore_variance_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (p : Plaquette 4 (scaleIndex n (j+1))) :
    _root_.ProbabilityTheory.variance (fun u=>β*groupFinePlaquetteMark n j V p u)
      (groupSmallFieldLaw n j β α r V)≤288*β/fixedClassicalHessianRate α j := by
  rw [_root_.ProbabilityTheory.variance_const_mul]
  have h:=mul_le_mul_of_nonneg_left
    (groupSmallFieldLaw_finePlaquette_variance_le hα j hβ hr hrr n V hV p) (sq_nonneg β)
  apply h.trans_eq
  have hb : β≠0:=((fixedSmallFieldBeta_pos hα j).trans_le hβ).ne'
  have hg : fixedClassicalHessianRate α j≠0:=(fixedClassicalHessianRate_pos hα j).ne'
  field_simp [hb,hg]

/-- The actual Hamiltonian on any selected region, with the exterior fixed. -/
def frozenLogSmallFieldLaw (n j : ℕ) (β α r : ℝ) (V : Field n)
    (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) : Measure (s → Vector):=
  (volume.restrict (Metric.ball 0 r)).tilted
    (fun A=>-fixedLogHamiltonian n j β α V (freezeCoordinates s b A))

lemma frozenLogSmallFieldLaw_probability {α : ℝ} (hα : 0<α) (n j : ℕ) (β : ℝ)
    {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j) (V : Field n)
    (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) (hb : ∀i∉s,‖b i‖≤2*r) :
    IsProbabilityMeasure (frozenLogSmallFieldLaw n j β α r V s b) := by
  apply ball_tilted_probability _ hr
  intro A hA
  have hn : ‖A‖≤2*r:=by
    have ha : ‖A‖≤r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
    linarith only [ha,hr]
  have hrj : 2*r≤fixedSmallFieldRadius α j:=by
    unfold localRadius at hrr
    linarith only [hrr, fixedSmallFieldRadius_pos hα j]
  have hB : ‖freezeCoordinates s b A‖≤fixedSmallFieldRadius α j:=
    (norm_freezeCoordinates_le s b A (by positivity) hn hb).trans hrj
  have hH:=contDiffAt_logHamiltonian n j β α V (freezeCoordinates s b A)
    (fixedSmallFieldRadius_pos hα j).le
    ((fixedSmallFieldRadius_le α j).trans (by norm_num : (1:ℝ)/128≤1/66))
    (fun i=>(norm_le_pi_norm _ i).trans hB)
  exact (hH.comp A (contDiff_freezeCoordinates s b).contDiffAt).continuousAt.continuousWithinAt

/-- Arbitrary frozen regions retain the variance coefficient. The exterior
smallness premise is explicit and extends to twice the integration radius. -/
theorem frozenLogSmallFieldLaw_variance_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) (hb : ∀i∉s,‖b i‖≤2*r)
    (F G : (s → Vector) → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hgrad : ∀A,‖A‖≤2*r→
      (∑i : s × Fin 3,(fderiv ℝ F A (blockCoordinates (Pi.single i 1)))^2)≤G A) :
    _root_.ProbabilityTheory.variance F (frozenLogSmallFieldLaw n j β α r V s b)≤
      (2/(β*fixedClassicalHessianRate α j))*(∫A,G A ∂frozenLogSmallFieldLaw n j β α r V s b) := by
  have hβ0 : 0<β:=(fixedSmallFieldBeta_pos hα j).trans_le hβ
  have hR:=fixedSmallFieldRadius_pos hα j
  have h2r : 2*r<fixedSmallFieldRadius α j:=by unfold localRadius at hrr;linarith only [hrr,hR]
  have h:=euclideanBlock_fiber_variance_le_of_exterior_le hr h2r (fixedLogHamiltonian n j β α V)
    (fun B hB=>contDiffAt_logHamiltonian n j β α V B hR.le
      ((fixedSmallFieldRadius_le α j).trans (by norm_num : (1:ℝ)/128≤1/66))
      (fun i=>(norm_le_pi_norm B i).trans hB.le))
    (show 0<β*fixedClassicalHessianRate α j/2 from div_pos
      (mul_pos hβ0 (fixedClassicalHessianRate_pos hα j)) (by norm_num))
    (fun B hB A=>logHamiltonian_frechet_hessian_gap hα j hβ n V hV B A
      (fun i=>(norm_le_pi_norm B i).trans (hB.trans h2r.le))) s b hb F G hF hG hgrad
  dsimp only [frozenLogSmallFieldLaw]
  convert! h using 1
  ring

/-- The actual full history weight with its outside group coordinates fixed. -/
def frozenGroupWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) : C(s → SU2,ℝ):=
  (fixedWeight n j β α V).comp
    ⟨Function.updateFinset (fun i=>expChart (b i)) s,continuous_updateFinset _ s⟩

lemma frozenGroupWeight_pos (n j : ℕ) (β α : ℝ) (V : Field n)
    (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) (u : s → SU2) :
    0<frozenGroupWeight n j β α V s b u:=fixedWeight_pos n j β α V _

def frozenGroupSmallFieldLaw (n j : ℕ) (β α r : ℝ) (V : Field n)
    (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) : Measure (s → SU2):=
  normalizedLaw (Measure.pi (fun _ : s=>smallHaar r)) (frozenGroupWeight n j β α V s b)

lemma exp_freeze (n j : ℕ) (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) (A : s → Vector) :
    (fun i=>expChart (freezeCoordinates s b A i))=
      Function.updateFinset (fun i=>expChart (b i)) s (fun i=>expChart (A i)) := by
  funext i
  by_cases hi : i∈s <;> simp only [freezeCoordinates_apply,Function.updateFinset,hi,↓reduceDIte]

/-- This frozen measure is the existing exact weighted conditional kernel. -/
theorem weightedProject_eq_frozenGroupSmallFieldLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (F : C(NoiseConfig n j,ℝ)) :
    letI : IsProbabilityMeasure (smallHaar r):=smallHaar_probability hr hrπ
    WilsonPinnedIntegral.weightedProject (smallHaar r) (fixedWeight n j β α V)
      (fixedWeight_pos n j β α V) sᶜ F (fun i=>expChart (b i))=
      ∫u,F (Function.updateFinset (fun i=>expChart (b i)) s u) ∂frozenGroupSmallFieldLaw n j β α r V s b := by
  have :=smallHaar_probability hr hrπ
  rw [frozenGroupSmallFieldLaw,normalizedLaw_eq_tilted_log _ _ (frozenGroupWeight_pos n j β α V s b)]
  exact WilsonPinnedIntegral.weightedProject_eq_integral_updateFinset _ _ _ _ _ _

/-- Exact selected-region transport retains the outside Haar constant; it
cancels by normalization, rather than being omitted from the Hamiltonian. -/
theorem measurePreserving_frozenLogSmallFieldLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (hb : ∀i∉s,‖b i‖<Real.pi) :
    MeasurePreserving (fun A : s → Vector=>fun i=>expChart (A i))
      (frozenLogSmallFieldLaw n j β α r V s b) (frozenGroupSmallFieldLaw n j β α r V s b) := by
  have :=smallHaar_probability hr hrπ
  have hm:=measurePreserving_pi (fun _ : s=>_root_.ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))
    (fun _ : s=>smallHaar r) (fun _=>measurePreserving_smallHaar hrπ)
  let W:=frozenGroupWeight n j β α V s b
  have hw : ∀u,0<W u:=frozenGroupWeight_pos n j β α V s b
  have h:=measurePreserving_tilted_measurable hm (fun u=>Real.log (W u)) W.continuous.measurable.log
  rw [pi_cond_logHaar_ball_eq hr hrπ] at h
  have hj : Continuous (productJacobian (ι:=s)):=by unfold productJacobian;fun_prop
  have hp : ∀ᵐA : s → Vector ∂volume.restrict (Metric.ball 0 r),0<productJacobian A:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro i _
    have hn : ‖A‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A i).trans_lt hn).trans_le hrπ
  have hi : Integrable (fun A : s → Vector=>Real.exp (Real.log (productJacobian A)))
      (volume.restrict (Metric.ball 0 r)):=
    ((hj.continuousOn.integrableOn_compact (isCompact_closedBall (0:s → Vector) r)).mono_set
      Metric.ball_subset_closedBall).congr (hp.mono (fun A hA=>(Real.exp_log hA).symm))
  rw [tilted_tilted hi] at h
  have he : (volume.restrict (Metric.ball (0:s → Vector) r)).tilted
      ((fun A=>Real.log (productJacobian A))+(fun u=>Real.log (W u)) ∘ (fun A i=>expChart (A i)))=
      frozenLogSmallFieldLaw n j β α r V s b:=by
    rw [frozenLogSmallFieldLaw,←tilted_add_const _
      (fun A=>-fixedLogHamiltonian n j β α V (freezeCoordinates s b A))
      (-(∑i : {i : NoiseIndex n j // i∉s},Real.log (haarJacobian (b i))))]
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    have ha : ∀i : s,‖A i‖<Real.pi:=by
      intro i
      have hn : ‖A‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hA
      exact ((norm_le_pi_norm A i).trans_lt hn).trans_le hrπ
    have hfull : freezeCoordinates s b A∈logDomain (NoiseIndex n j):=by
      intro i _
      simp only [Metric.mem_ball,dist_zero_right,freezeCoordinates_apply]
      split_ifs with hi
      · exact ha ⟨i,hi⟩
      · exact hb i hi
    have hh:=congrArg Real.log (exp_neg_fixedLogHamiltonian β α V (freezeCoordinates s b A) hfull)
    rw [Real.log_exp,Real.log_mul (productJacobian_pos hfull).ne'
      (fixedWeight_pos n j β α V _).ne',SU2WilsonSmallField.log_productJacobian_freeze s b hb A ha] at hh
    have hW : fixedWeight n j β α V (fun i=>expChart (freezeCoordinates s b A i))=
        W (fun i=>expChart (A i)):=by
      change fixedWeight n j β α V (fun i=>expChart (freezeCoordinates s b A i))=
        fixedWeight n j β α V (Function.updateFinset (fun i=>expChart (b i)) s (fun i=>expChart (A i)))
      exact congrArg (fixedWeight n j β α V) (exp_freeze n j s b A)
    rw [hW] at hh
    change Real.log (productJacobian A)+Real.log (W (fun i=>expChart (A i)))=
      -fixedLogHamiltonian n j β α V (freezeCoordinates s b A)+_
    linarith only [hh]
  rw [he] at h
  rw [frozenGroupSmallFieldLaw,normalizedLaw_eq_tilted_log _ _ hw]
  exact h

theorem frozenLogSmallFieldLaw_finePlaquette_variance_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) (hb : ∀i∉s,‖b i‖≤2*r)
    (p : Plaquette 4 (scaleIndex n (j+1))) :
    _root_.ProbabilityTheory.variance (fun A=>finePlaquetteMark n j V p (freezeCoordinates s b A))
      (frozenLogSmallFieldLaw n j β α r V s b)≤288/(β*fixedClassicalHessianRate α j) := by
  have :=frozenLogSmallFieldLaw_probability hα n j β hr hrr V s b hb
  let F:=fun A : s → Vector=>finePlaquetteMark n j V p (freezeCoordinates s b A)
  have hF : ContDiff ℝ 2 F:=((contDiff_finePlaquetteMark n j V p).of_le (by simp)).comp
    (contDiff_freezeCoordinates s b)
  have h:=frozenLogSmallFieldLaw_variance_le hα j hβ hr hrr n V hV s b hb F (fun _=>144)
    hF contDiff_const (by
      intro A hA
      have hrj : 2*r≤fixedSmallFieldRadius α j:=by
        unfold localRadius at hrr
        linarith only [hrr,fixedSmallFieldRadius_pos hα j]
      have hfull : ‖freezeCoordinates s b A‖≤1/66:=
        (norm_freezeCoordinates_le s b A (by positivity) hA hb).trans (hrj.trans
          ((fixedSmallFieldRadius_le α j).trans (by norm_num : (1:ℝ)/128≤1/66)))
      have hD:=finePlaquetteMark_fderiv_bound n j V p (freezeCoordinates s b A)
        (fun i=>(norm_le_pi_norm _ i).trans hfull)
      have hfreeze : HasFDerivAt (freezeCoordinates s b) (insertCoordinates s) A:=
        (insertCoordinates s).hasFDerivAt.add_const (fun i=>if i∈s then 0 else b i)
      have hreg:=((contDiff_finePlaquetteMark n j V p).differentiable (by simp)).differentiableAt.hasFDerivAt
        (x:=freezeCoordinates s b A)
      have he : fderiv ℝ F A=(fderiv ℝ (finePlaquetteMark n j V p) (freezeCoordinates s b A)).comp
          (insertCoordinates s):=by
        exact (hreg.comp A hfreeze).fderiv
      have hm : ‖fderiv ℝ F A‖≤12:=by
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro w
        rw [he,ContinuousLinearMap.comp_apply]
        exact ((fderiv ℝ (finePlaquetteMark n j V p) (freezeCoordinates s b A)).le_opNorm _).trans
          (mul_le_mul hD (norm_insertCoordinates_le s w) (norm_nonneg _) (by norm_num))
      have hgrad:=sum_blockBasis_sq_le_opNorm_sq (fderiv ℝ F A)
      exact hgrad.trans (by nlinarith only [hm,norm_nonneg (fderiv ℝ F A)]))
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul,div_mul_eq_mul_div,
    (by norm_num : (2:ℝ)*144=288)] using h

/-- The same original plaquette under the exact frozen Haar kernel. -/
theorem frozenGroupSmallFieldLaw_finePlaquette_variance_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) (hb : ∀i∉s,‖b i‖≤2*r)
    (p : Plaquette 4 (scaleIndex n (j+1))) :
    _root_.ProbabilityTheory.variance
      (fun u=>groupFinePlaquetteMark n j V p (Function.updateFinset (fun i=>expChart (b i)) s u))
      (frozenGroupSmallFieldLaw n j β α r V s b)≤288/(β*fixedClassicalHessianRate α j) := by
  have hrπ : 2*r<Real.pi:=by
    have hj:=fixedSmallFieldRadius_le α j
    unfold localRadius at hrr
    linarith [Real.two_le_pi]
  have hbπ : ∀i∉s,‖b i‖<Real.pi:=fun i hi=>(hb i hi).trans_lt hrπ
  have hm:=measurePreserving_frozenLogSmallFieldLaw n j β α V hr
    (by linarith only [hr,hrπ] : r≤Real.pi) s b hbπ
  let G : C(s → SU2,ℝ):=(groupFinePlaquetteMark n j V p).comp
    ⟨Function.updateFinset (fun i=>expChart (b i)) s,continuous_updateFinset _ s⟩
  have hv:=hm.variance_fun_comp G.continuous.measurable.aemeasurable
  have he : (fun A : s → Vector=>G (fun i=>expChart (A i)))=
      (fun A=>finePlaquetteMark n j V p (freezeCoordinates s b A)):=by
    funext A
    change groupFinePlaquetteMark n j V p
      (Function.updateFinset (fun i=>expChart (b i)) s (fun i=>expChart (A i)))=_
    rw [←exp_freeze n j s b A]
    exact groupFinePlaquetteMark_expChart n j V p _
  rw [he] at hv
  change _root_.ProbabilityTheory.variance G (frozenGroupSmallFieldLaw n j β α r V s b)≤_
  rw [←hv]
  exact frozenLogSmallFieldLaw_finePlaquette_variance_le hα j hβ hr hrr n V hV s b hb p

lemma frozenGroupSmallFieldLaw_probability (n j : ℕ) (β α : ℝ) (V : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) :
    IsProbabilityMeasure (frozenGroupSmallFieldLaw n j β α r V s b) := by
  have :=smallHaar_probability hr hrπ
  exact isProbabilityMeasure_normalizedLaw _ _ (frozenGroupWeight_pos n j β α V s b)

theorem frozenGroupSmallFieldLaw_wilsonScore_variance_le {α : ℝ} (hα : 0<α) (j : ℕ) {β : ℝ}
    (hβ : fixedSmallFieldBeta α j≤β) {r : ℝ} (hr : 0<r) (hrr : r≤localRadius α j)
    (n : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (s : Finset (NoiseIndex n j)) (b : HistoryTangent n j) (hb : ∀i∉s,‖b i‖≤2*r)
    (p : Plaquette 4 (scaleIndex n (j+1))) :
    _root_.ProbabilityTheory.variance (fun u=>β*groupFinePlaquetteMark n j V p
        (Function.updateFinset (fun i=>expChart (b i)) s u))
      (frozenGroupSmallFieldLaw n j β α r V s b)≤288*β/fixedClassicalHessianRate α j := by
  rw [_root_.ProbabilityTheory.variance_const_mul]
  have h:=mul_le_mul_of_nonneg_left
    (frozenGroupSmallFieldLaw_finePlaquette_variance_le hα j hβ hr hrr n V hV s b hb p) (sq_nonneg β)
  apply h.trans_eq
  have hb0 : β≠0:=((fixedSmallFieldBeta_pos hα j).trans_le hβ).ne'
  have hg : fixedClassicalHessianRate α j≠0:=(fixedClassicalHessianRate_pos hα j).ne'
  field_simp [hb0,hg]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldVariance
