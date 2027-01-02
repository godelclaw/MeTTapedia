import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedMarginalCurvature
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegional
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames

/-!
# Positive regional Haar response near the identity

A retained Cartan perturbation changes the coarse link at the origin in
direction zero. Independent rooted variables outside the selected region
are fixed at identity. The regional partition integrates the selected
variables over full SU(2) Haar measure, retaining the finest Wilson action,
every normalized ordered-path kernel and every generated prior.

For alpha>0 and depth j+1, write kappa=localHistoryCoercivity(alpha),
 r_c=responseRadius(alpha,j), c_j=fixedNoiseRate(alpha,j),
 b_j=c_j*r_c²/(16*34), a_j=b_j/2,
 r=min(r_c,b_j/(8alpha)), and
 B=max(jointBeta,activityThreshold(alpha,j,r_c²/(8*34)),
       1,8(8alpha+48alpha²)/(a_j²*kappa)).
These are the explicit regionalResponseRadius and regionalResponseBeta.
For beta>=B, every volume and every nonempty region of at most34 variables,
 the regional logarithmic marginal has second derivative >=beta*kappa/8
 for |t|<=r. Exact conjugation symmetry removes its linear response, giving
 G_region(t)>=beta*kappa*t²/16
             >=beta*(kappa/192)*S_coarse(profileField(t)).
The positive rate precedes depth and volume; radius and threshold retain
depth dependence. The canonical sourceRegion has at most33 variables and
contains every variable used by the changed coarse-link source. A nonflat
profile and strictly positive response exist before quantifying over volume.

Chart removal pays the actual bad-region probability, with exact response
error (4s+24s²)*P(bad), s=alpha*beta. It does not replace the regional law by
a truncated density. Exact collar locality then permits arbitrary remote exterior fields. For
regions containing the sourceRegion, the full relative partition ratio
agrees for every two exteriors matching on the interaction collar. In
particular only that collar must be identity; its canonical size is at
most72996, before depth and volume. No chart or remote-field condition is
imposed there. Averaging over the fluctuating collar's generated law still
introduces another score covariance. No
full-volume curvature-relative free-energy barrier, depth-independent
small-field neighborhood, spatial decay or weak-coupling entrance follows.
The retained family changes only the specified link, rather than covering
arbitrary coarse fields with small plaquette angles.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset MeasureTheory Set
open scoped Classical Quaternion Topology InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegionalResponse
attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedClassical SU2WilsonAveragedBlock SU2WilsonAveragedLaplace
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedCartanJets SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedSmallFieldVariance
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedStability
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedPaths SU2WilsonAveragedNormalizer
open Mettapedia.ProbabilityTheory.LogConcave
open SU2WilsonAveragedMarginalCurvature

open WilsonPinnedIntegral WilsonBlockElimination WilsonBoundaryResponse
open Mettapedia.ProbabilityTheory.ConditionalMoments
open SU2WilsonAveragedRegional

/-- Actual physical history with identity rooting reference and exterior. -/
def regionHistory (n j : ℕ) (S : Finset (NoiseIndex n j)) (u : S→SU2) : History n j:=
  fixedRootMap n j 1 (Function.updateFinset (1:NoiseConfig n j) S u)

@[fun_prop] lemma continuous_regionHistory (n j : ℕ) (S : Finset (NoiseIndex n j)) :
    Continuous (regionHistory n j S):=
  (continuous_fixedRootMap n 1 j).comp (continuous_updateFinset 1 S)

/-- The unchanged regional weight, tilted by the exact retained-link source. -/
def regionPhaseWeight (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (t : ℝ) : C(S→SU2,ℝ):=
  ⟨fun u=>regionWeight n j β α 1 S 1 u*
    Real.exp (phaseSource n j β α (probeProfile n) t (regionHistory n j S u)),by fun_prop⟩

def regionPhaseScore (n j : ℕ) (S : Finset (NoiseIndex n j)) (t : ℝ) : C(S→SU2,ℝ):=
  (phaseScore n j (probeProfile n) t).comp ⟨regionHistory n j S,continuous_regionHistory n j S⟩

def regionPhaseContact (n j : ℕ) (S : Finset (NoiseIndex n j)) (t : ℝ) : C(S→SU2,ℝ):=
  (phaseContact n j (probeProfile n) t).comp ⟨regionHistory n j S,continuous_regionHistory n j S⟩

lemma regionPhaseWeight_pos (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (t : ℝ)
    (u : S→SU2) : 0<regionPhaseWeight n j β α S t u:=
  mul_pos (regionWeight_pos n j β α 1 S 1 u) (Real.exp_pos _)

lemma regionPhaseWeight_exp (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (t : ℝ)
    (u : S→SU2) : regionPhaseWeight n j β α S t u=
      Real.exp (-historyCost n j β α (profileField n (probeProfile n) t,regionHistory n j S u)) := by
  have h:=historyWeight_source n j β α (profileField n (probeProfile n) t) 1 (regionHistory n j S u)
  rw [retainedSource_profile] at h
  exact h.symm

@[simp] lemma regionPhaseWeight_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) :
    regionPhaseWeight n j β α S 0=regionWeight n j β α 1 S 1 := by
  ext u
  simp [regionPhaseWeight]

@[fun_prop] lemma continuous_regionPhaseWeight (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) :
    Continuous (fun p : ℝ × (S→SU2)=>regionPhaseWeight n j β α S p.1 p.2) := by
  unfold regionPhaseWeight
  dsimp only [ContinuousMap.coe_mk]
  have hR : Continuous (fun p : ℝ × (S→SU2)=>(p.1,regionHistory n j S p.2)):=
    continuous_fst.prodMk ((continuous_regionHistory n j S).comp continuous_snd)
  have hS:=(continuous_phaseSource n j β α (probeProfile n)).comp hR
  dsimp only [Function.comp_def] at hS
  exact ((regionWeight n j β α 1 S 1).continuous.comp continuous_snd).mul
    (Real.continuous_exp.comp hS)

@[fun_prop] lemma continuous_regionPhaseScore (n j : ℕ) (S : Finset (NoiseIndex n j)) :
    Continuous (fun p : ℝ × (S→SU2)=>regionPhaseScore n j S p.1 p.2) := by
  change Continuous (fun p : ℝ × (S→SU2)=>phaseScore n j (probeProfile n) p.1 (regionHistory n j S p.2))
  have hR : Continuous (fun p : ℝ × (S→SU2)=>(p.1,regionHistory n j S p.2)):=
    continuous_fst.prodMk ((continuous_regionHistory n j S).comp continuous_snd)
  have h:=(continuous_phaseScore n j (probeProfile n)).comp hR
  dsimp only [Function.comp_def] at h
  exact h

@[fun_prop] lemma continuous_regionPhaseContact (n j : ℕ) (S : Finset (NoiseIndex n j)) :
    Continuous (fun p : ℝ × (S→SU2)=>regionPhaseContact n j S p.1 p.2) := by
  change Continuous (fun p : ℝ × (S→SU2)=>phaseContact n j (probeProfile n) p.1 (regionHistory n j S p.2))
  have hR : Continuous (fun p : ℝ × (S→SU2)=>(p.1,regionHistory n j S p.2)):=
    continuous_fst.prodMk ((continuous_regionHistory n j S).comp continuous_snd)
  have h:=(continuous_phaseContact n j (probeProfile n)).comp hR
  dsimp only [Function.comp_def] at h
  exact h

lemma hasDerivAt_regionPhaseWeight (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (t : ℝ) (u : S→SU2) :
    HasDerivAt (fun r=>regionPhaseWeight n j β α S r u)
      (-(α*β)*(regionPhaseWeight n j β α S t u*regionPhaseScore n j S t u)) t := by
  convert! ((hasDerivAt_phaseSource n j β α (probeProfile n) (regionHistory n j S u) t).exp).const_mul
    (regionWeight n j β α 1 S 1 u) using 1
  dsimp only [regionPhaseWeight,regionPhaseScore,ContinuousMap.coe_mk,ContinuousMap.comp_apply]
  ring

lemma hasDerivAt_regionPhaseScore (n j : ℕ) (S : Finset (NoiseIndex n j))
    (t : ℝ) (u : S→SU2) :
    HasDerivAt (fun r=>regionPhaseScore n j S r u) (regionPhaseContact n j S t u) t:=
  hasDerivAt_phaseScore n j (probeProfile n) (regionHistory n j S u) t

def regionLogMarginal (n j : ℕ) (β α : ℝ) (ν : Measure SU2)
    (S : Finset (NoiseIndex n j)) (t : ℝ) : ℝ:=
  -logPartition (Measure.pi (fun _ : S=>ν)) (regionPhaseWeight n j β α S t)

lemma hasDerivAt_regionLogMarginal (n j : ℕ) (β α : ℝ) (ν : Measure SU2)
    [IsProbabilityMeasure ν] (S : Finset (NoiseIndex n j)) (t : ℝ) :
    HasDerivAt (regionLogMarginal n j β α ν S)
      ((α*β)*expectation (Measure.pi (fun _ : S=>ν)) (regionPhaseWeight n j β α S t)
        (regionPhaseScore n j S t)) t := by
  have h:=hasDerivAt_logPartition (Measure.pi (fun _ : S=>ν)) (α*β)
    (regionPhaseWeight n j β α S) (regionPhaseScore n j S)
    (continuous_regionPhaseWeight n j β α S) (continuous_regionPhaseScore n j S)
    (fun r u=>hasDerivAt_regionPhaseWeight n j β α S r u) t (regionPhaseWeight_pos n j β α S t)
  convert! h.neg using 1
  ring

lemma hasDerivAt_regionLogMarginal_deriv (n j : ℕ) (β α : ℝ) (ν : Measure SU2)
    [IsProbabilityMeasure ν] (S : Finset (NoiseIndex n j)) (t : ℝ) :
    HasDerivAt (deriv (regionLogMarginal n j β α ν S))
      ((α*β)*expectation (Measure.pi (fun _ : S=>ν)) (regionPhaseWeight n j β α S t)
        (regionPhaseContact n j S t)-
      (α*β)^2*covariance (Measure.pi (fun _ : S=>ν)) (regionPhaseWeight n j β α S t)
        (regionPhaseScore n j S t) (regionPhaseScore n j S t)) t := by
  have he : deriv (regionLogMarginal n j β α ν S)=fun r=>(α*β)*
      expectation (Measure.pi (fun _ : S=>ν)) (regionPhaseWeight n j β α S r) (regionPhaseScore n j S r):=
    funext (fun r=>(hasDerivAt_regionLogMarginal n j β α ν S r).deriv)
  rw [he]
  have h:=hasDerivAt_logPartitionScore (Measure.pi (fun _ : S=>ν)) (α*β)
    (regionPhaseWeight n j β α S) (regionPhaseScore n j S) (regionPhaseScore n j S)
    (regionPhaseContact n j S) (continuous_regionPhaseWeight n j β α S)
    (continuous_regionPhaseScore n j S) (continuous_regionPhaseScore n j S)
    (continuous_regionPhaseContact n j S) (fun r u=>hasDerivAt_regionPhaseWeight n j β α S r u)
    (fun r u=>hasDerivAt_regionPhaseScore n j S r u) t (regionPhaseWeight_pos n j β α S t)
  have hd : HasDerivAt (fun r=>(α*β)*expectation (Measure.pi (fun _ : S=>ν))
      (regionPhaseWeight n j β α S r) (regionPhaseScore n j S r))
      ((α*β)*expectation (Measure.pi (fun _ : S=>ν)) (regionPhaseWeight n j β α S t)
        (regionPhaseContact n j S t)-(α*β)^2*covariance (Measure.pi (fun _ : S=>ν))
        (regionPhaseWeight n j β α S t) (regionPhaseScore n j S t) (regionPhaseScore n j S t)) t := by
    convert! h.neg using 1
    · funext r;simp only [Pi.neg_apply];ring
    · ring
  exact hd

lemma regionLogMarginal_second (n j : ℕ) (β α : ℝ) (ν : Measure SU2)
    [IsProbabilityMeasure ν] (S : Finset (NoiseIndex n j)) (t : ℝ) :
    deriv (deriv (regionLogMarginal n j β α ν S)) t=
      (α*β)*expectation (Measure.pi (fun _ : S=>ν)) (regionPhaseWeight n j β α S t)
        (regionPhaseContact n j S t)-
      (α*β)^2*covariance (Measure.pi (fun _ : S=>ν)) (regionPhaseWeight n j β α S t)
        (regionPhaseScore n j S t) (regionPhaseScore n j S t):=
  (hasDerivAt_regionLogMarginal_deriv n j β α ν S t).deriv

lemma integral_smallHaar_chart {ι : Type*} [Fintype ι] {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (W : C(ι→SU2,ℝ)) :
    (∫u,W u ∂Measure.pi (fun _ : ι=>smallHaar r))=
      (∫A in Metric.ball (0:ι→Vector) r,productJacobian A*W (fun i=>expChart (A i)))/
        (∫A in Metric.ball (0:ι→Vector) r,productJacobian A) := by
  have :=smallHaar_probability hr hrπ
  have hm:=measurePreserving_pi
    (fun _ : ι=>_root_.ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))
    (fun _ : ι=>smallHaar r) (fun _=>measurePreserving_smallHaar hrπ)
  have hmap:=integral_map (μ:=Measure.pi (fun _ : ι=>
      _root_.ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r)))
    hm.measurable.aemeasurable W.continuous.measurable.aestronglyMeasurable
  rw [hm.map_eq,pi_cond_logHaar_ball_eq hr hrπ] at hmap
  rw [hmap,integral_tilted]
  have hp : ∀ᵐA : ι→Vector ∂volume.restrict (Metric.ball 0 r),0<productJacobian A := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro i _
    have hn : ‖A‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using
      ((norm_le_pi_norm A i).trans_lt hn).trans_le hrπ
  have hJ : (∫A in Metric.ball (0:ι→Vector) r,Real.exp (Real.log (productJacobian A)))=
      ∫A in Metric.ball (0:ι→Vector) r,productJacobian A:=
    integral_congr_ae (hp.mono (fun A hA=>Real.exp_log hA))
  rw [hJ]
  rw [←integral_div]
  apply integral_congr_ae
  filter_upwards [hp] with A hA
  change Real.exp (Real.log (productJacobian A)) / _*W (fun i=>expChart (A i))=
    (productJacobian A*W (fun i=>expChart (A i)))/_
  rw [Real.exp_log hA]
  ring

lemma chartLogMarginal_ball (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (hr : 0<responseRadius α j) :
    chartLogMarginal n j β α S=
      fun t=>-Real.log (∫B in Metric.ball (0:S→Vector) (responseRadius α j),
        Real.exp (-jointLogHamiltonian n j β α (probeProfile n) (t,insertCoordinates S B))) := by
  funext t
  unfold chartLogMarginal
  have hm:=blockCoordinates_restrict (ι:=S) (κ:=Fin 3) hr.le
  have he:=hm.integral_comp blockCoordinates.toHomeomorph.measurableEmbedding
    (fun B : S→Vector=>Real.exp (-jointLogHamiltonian n j β α (probeProfile n)
      (t,insertCoordinates S B)))
  rw [volume_restrict_closedBall_eq_ball (0:S→Vector) hr.ne'] at he
  rw [he]

lemma freezeCoordinates_zero (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    freezeCoordinates S (0:HistoryTangent n j) A=insertCoordinates S A := by
  ext i
  by_cases hi : i∈S <;> simp [freezeCoordinates_apply,insertCoordinates_apply,hi]

lemma exp_insert (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    (fun i=>expChart (insertCoordinates S A i))=
      Function.updateFinset (1:NoiseConfig n j) S (fun i=>expChart (A i)) := by
  funext i
  by_cases hi : i∈S <;> simp [insertCoordinates_apply,Function.updateFinset,hi]

lemma regionHistory_exp (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector) :
    regionHistory n j S (fun i=>expChart (A i))=fixedChart n j 1 (insertCoordinates S A) := by
  unfold regionHistory fixedChart
  rw [exp_insert]

lemma productJacobian_insert (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S→Vector)
    (hA : ∀i,‖A i‖<Real.pi) :
    productJacobian (insertCoordinates S A)=productJacobian A*
      Real.exp (∑_i : {i : NoiseIndex n j // i∉S},Real.log (haarJacobian (0:Vector))) := by
  have hfull : insertCoordinates S A∈logDomain (NoiseIndex n j) := by
    intro i _
    rw [insertCoordinates_apply]
    split_ifs with hi
    · simpa only [Metric.mem_ball,dist_zero_right] using hA ⟨i,hi⟩
    · simpa using Real.pi_pos
  have hS : A∈logDomain S:=fun i _=>by simpa only [Metric.mem_ball,dist_zero_right] using hA i
  have h:=congrArg Real.exp (SU2WilsonSmallField.log_productJacobian_freeze S
    (0:HistoryTangent n j) (by simp [Real.pi_pos]) A hA)
  rw [freezeCoordinates_zero,Real.exp_log (productJacobian_pos hfull),Real.exp_add,
    Real.exp_log (productJacobian_pos hS)] at h
  exact h

lemma chartLogMarginal_eq_smallHaar {α : ℝ} (hα : 0<α) (n j : ℕ) (β : ℝ)
    (S : Finset (NoiseIndex n j)) :
    chartLogMarginal n j β α S=fun t=>
      regionLogMarginal n j β α (smallHaar (responseRadius α j)) S t-
        (∑_i : {i : NoiseIndex n j // i∉S},Real.log (haarJacobian (0:Vector)))-
        Real.log (∫A in Metric.ball (0:S→Vector) (responseRadius α j),productJacobian A) := by
  let r:=responseRadius α j
  have hr : 0<r:=div_pos (jointRadius_pos hα j) (by norm_num)
  have hrπ : r≤Real.pi:=by
    have hR:=jointRadius_le α j
    dsimp only [r,responseRadius]
    linarith [Real.two_le_pi]
  have :=smallHaar_probability hr hrπ
  rw [chartLogMarginal_ball n j β α S hr]
  funext t
  let C:=∑_i : {i : NoiseIndex n j // i∉S},Real.log (haarJacobian (0:Vector))
  let J:=∫A in Metric.ball (0:S→Vector) r,productJacobian A
  let W:=regionPhaseWeight n j β α S t
  have hJ : 0<J:=integral_productJacobian_ball_pos hr hrπ
  have hW : 0<∫u,W u ∂Measure.pi (fun _ : S=>smallHaar r):=
    partition_pos _ W (regionPhaseWeight_pos n j β α S t)
  have hpart :=integral_smallHaar_chart hr hrπ W
  have hn : (∫A in Metric.ball (0:S→Vector) r,productJacobian A*W (fun i=>expChart (A i)))=
      J*(∫u,W u ∂Measure.pi (fun _ : S=>smallHaar r)) := by
    have h:=(eq_div_iff hJ.ne').mp hpart
    linarith only [h]
  have hexp : (∫A in Metric.ball (0:S→Vector) r,
      Real.exp (-jointLogHamiltonian n j β α (probeProfile n) (t,insertCoordinates S A)))=
      Real.exp C*J*(∫u,W u ∂Measure.pi (fun _ : S=>smallHaar r)) := by
    rw [mul_assoc (Real.exp C) J,←hn,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro A hA
    have ha : ∀i : S,‖A i‖<Real.pi:=by
      intro i
      have hnorm : ‖A‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hA
      exact ((norm_le_pi_norm A i).trans_lt hnorm).trans_le hrπ
    have hfull : insertCoordinates S A∈logDomain (NoiseIndex n j) := by
      intro i _
      rw [insertCoordinates_apply]
      split_ifs with hi
      · simpa only [Metric.mem_ball,dist_zero_right] using ha ⟨i,hi⟩
      · simpa using Real.pi_pos
    dsimp only
    rw [exp_neg_jointLogHamiltonian n j β α (probeProfile n) t _ hfull,
      productJacobian_insert n j S A ha,←regionHistory_exp n j S A,
      ←regionPhaseWeight_exp n j β α S t]
    change (productJacobian A*Real.exp C)*W (fun i=>expChart (A i))=
      Real.exp C*(productJacobian A*W (fun i=>expChart (A i)))
    ring
  rw [hexp,Real.log_mul (mul_pos (Real.exp_pos C) hJ).ne' hW.ne',
    Real.log_mul (Real.exp_pos C).ne' hJ.ne',Real.log_exp]
  change -(C+Real.log J+Real.log (∫u,W u ∂Measure.pi (fun _ : S=>smallHaar r)))=
    -Real.log (∫u,W u ∂Measure.pi (fun _ : S=>smallHaar r))-C-Real.log J
  ring

theorem smallHaar_region_second_lower {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : jointBeta α j≤β) (n : ℕ) (S : Finset (NoiseIndex n j))
    {t : ℝ} (ht : |t|≤responseRadius α j) :
    β*localHistoryCoercivity α/4≤
      deriv (deriv (regionLogMarginal n j β α (smallHaar (responseRadius α j)) S)) t := by
  have he : deriv (chartLogMarginal n j β α S)=
      deriv (regionLogMarginal n j β α (smallHaar (responseRadius α j)) S) := by
    funext x
    rw [chartLogMarginal_eq_smallHaar hα n j β S]
    simp only [deriv_sub_const]
  have hgap:=chartLogMarginal_second_lower hα j hβ n S ht
  rwa [he] at hgap

lemma phaseScore_probe (n j : ℕ) (t : ℝ) (h : History n j) :
    phaseScore n j (probeProfile n) t h=
      Real.sin t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).re-
      Real.cos t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).imI := by
  simp [phaseScore,probeProfile,Pi.single_apply]

lemma phaseContact_probe (n j : ℕ) (t : ℝ) (h : History n j) :
    phaseContact n j (probeProfile n) t h=
      Real.cos t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).re+
      Real.sin t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).imI := by
  simp [phaseContact,probeProfile,Pi.single_apply]

lemma phaseSource_probe (n j : ℕ) (β α t : ℝ) (h : History n j) :
    phaseSource n j β α (probeProfile n) t h=α*β*
      ((Real.cos t-1)*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).re+
        Real.sin t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).imI) := by
  unfold phaseSource
  dsimp only [ContinuousMap.coe_mk]
  apply congrArg (fun q : ℝ=>α*β*q)
  rw [sum_eq_single (linkAt (probePlaquette n) 0)]
  · simp [probeProfile]
  · intro l _ hl
    simp [probeProfile,hl]
  · simp

lemma quaternion_components_bound {q : ℍ} (hq : ‖q‖≤1) : |q.re|≤1 ∧ |q.imI|≤1 := by
  have he : q.re^2+q.imI^2+q.imJ^2+q.imK^2=‖q‖^2 := by
    rw [pow_two ‖q‖,←Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  have h2 : ‖q‖^2≤1:=by nlinarith only [(sq_le_sq₀ (norm_nonneg q) zero_le_one).mpr hq]
  constructor
  · nlinarith only [he,h2,sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK,sq_abs q.re,abs_nonneg q.re]
  · nlinarith only [he,h2,sq_nonneg q.re,sq_nonneg q.imJ,sq_nonneg q.imK,sq_abs q.imI,abs_nonneg q.imI]

lemma phaseScore_probe_bound (n j : ℕ) (t : ℝ) (h : History n j) :
    |phaseScore n j (probeProfile n) t h|≤2 := by
  rw [phaseScore_probe]
  have hb:=quaternion_components_bound (norm_mean_le (coarsestField n j h) (linkAt (probePlaquette n) 0))
  have h1:=mul_le_mul (Real.abs_sin_le_one t) hb.1 (abs_nonneg _) zero_le_one
  have h2:=mul_le_mul (Real.abs_cos_le_one t) hb.2 (abs_nonneg _) zero_le_one
  have hh:=abs_sub (Real.sin t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).re)
    (Real.cos t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).imI)
  simp only [abs_mul,mul_one] at h1 h2 hh
  linarith only [h1,h2,hh]

lemma phaseContact_probe_bound (n j : ℕ) (t : ℝ) (h : History n j) :
    |phaseContact n j (probeProfile n) t h|≤2 := by
  rw [phaseContact_probe]
  have hb:=quaternion_components_bound (norm_mean_le (coarsestField n j h) (linkAt (probePlaquette n) 0))
  have h1:=mul_le_mul (Real.abs_cos_le_one t) hb.1 (abs_nonneg _) zero_le_one
  have h2:=mul_le_mul (Real.abs_sin_le_one t) hb.2 (abs_nonneg _) zero_le_one
  have hh:=abs_add_le (Real.cos t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).re)
    (Real.sin t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).imI)
  simp only [abs_mul,mul_one] at h1 h2 hh
  linarith only [h1,h2,hh]

lemma phaseSource_probe_bound (n j : ℕ) {β α : ℝ} (hs : 0≤α*β) (t : ℝ) (h : History n j) :
    |phaseSource n j β α (probeProfile n) t h|≤2*(α*β)*|t| := by
  rw [phaseSource_probe,abs_mul,abs_of_nonneg hs]
  have hb:=quaternion_components_bound (norm_mean_le (coarsestField n j h) (linkAt (probePlaquette n) 0))
  have hcos : |Real.cos t-1|≤|t|:=by simpa using Real.abs_cos_sub_cos_le t 0
  have h1:=mul_le_mul hcos hb.1 (abs_nonneg _) (abs_nonneg t)
  have h2:=mul_le_mul (Real.abs_sin_le_abs (x:=t)) hb.2 (abs_nonneg _) (abs_nonneg t)
  have hh:=abs_add_le ((Real.cos t-1)*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).re)
    (Real.sin t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).imI)
  simp only [abs_mul,mul_one] at h1 h2 hh
  have hsum : |(Real.cos t-1)*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).re+
      Real.sin t*(mean (coarsestField n j h) (linkAt (probePlaquette n) 0)).imI|≤2*|t|:=by
    linarith only [h1,h2,hh]
  have hmul:=mul_le_mul_of_nonneg_left hsum hs
  nlinarith only [hmul]

namespace ConditionalResponse
open _root_.ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω]

lemma abs_integral_le_bound (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    {B : ℝ} (hB : 0≤B) (f : Ω→ℝ) (hf : ∀x,|f x|≤B) : |∫x,f x ∂μ|≤B := by
  have h:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=f) (C:=B)
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hf x))
  have hp : μ.real univ≤1:=measureReal_le_one
  have hn : |∫x,f x ∂μ|≤B*μ.real univ:=by simpa only [Real.norm_eq_abs] using h
  exact hn.trans
    ((mul_le_mul_of_nonneg_left hp hB).trans_eq (mul_one B))

lemma integral_cond_difference_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {B : ℝ} (hB : 0≤B)
    (f : Ω→ℝ) (hf : Measurable f) (hb : ∀x,|f x|≤B) :
    |(∫x,f x ∂μ)-(∫x,f x ∂cond μ A)|≤2*B*μ.real Aᶜ := by
  have hmem : MemLp f 2 μ:=MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hb x))
  have hpart:=integral_cond_partition hA (hmem.integrable (by norm_num))
  have hp : μ.real A+μ.real Aᶜ=1:=by simpa using measureReal_add_measureReal_compl (μ:=μ) hA
  have he : (∫x,f x ∂μ)-(∫x,f x ∂cond μ A)=
      μ.real Aᶜ*((∫x,f x ∂cond μ Aᶜ)-(∫x,f x ∂cond μ A)) := by
    rw [hpart]
    nlinarith only [congrArg (fun t : ℝ=>t*(∫x,f x ∂cond μ A)) hp]
  have h1:=abs_integral_le_bound (cond μ A) hB f hb
  have h2:=abs_integral_le_bound (cond μ Aᶜ) hB f hb
  rw [he,abs_mul,abs_of_nonneg (show 0≤μ.real Aᶜ from measureReal_nonneg)]
  have hs : |(∫x,f x ∂cond μ Aᶜ)-(∫x,f x ∂cond μ A)|≤2*B:=
    (abs_sub _ _).trans (by linarith only [h1,h2])
  have hh:=mul_le_mul_of_nonneg_left hs (show 0≤μ.real Aᶜ from measureReal_nonneg)
  nlinarith only [hh]

lemma covariance_cond_self_upper (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {B : ℝ} (hB : 0≤B)
    (f : Ω→ℝ) (hf : Measurable f) (hb : ∀x,|f x|≤B) :
    covariance f f μ-covariance f f (cond μ A)≤6*B^2*μ.real Aᶜ := by
  have hmem : MemLp f 2 μ:=MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hb x))
  have hb2 (x : Ω) : |(f x)^2|≤B^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith only [(sq_le_sq₀ (abs_nonneg _) hB).mpr (hb x),sq_abs (f x)]
  have hsq:=integral_cond_difference_le μ hA (sq_nonneg B) (fun x=>(f x)^2) (hf.pow_const 2) hb2
  have hm:=integral_cond_difference_le μ hA hB f hf hb
  have h1:=abs_integral_le_bound μ hB f hb
  have h2:=abs_integral_le_bound (cond μ A) hB f hb
  have hsum : |(∫x,f x ∂μ)+(∫x,f x ∂cond μ A)|≤2*B:=
    (abs_add_le _ _).trans (by linarith only [h1,h2])
  have hmeanSq : |(∫x,f x ∂μ)^2-(∫x,f x ∂cond μ A)^2|≤4*B^2*μ.real Aᶜ := by
    rw [sq_sub_sq,abs_mul]
    have hh:=mul_le_mul hm hsum (abs_nonneg _) (by positivity : 0≤2*B*μ.real Aᶜ)
    nlinarith only [hh]
  rw [covariance_eq_sub_zero_or_probability hmem hmem,
    covariance_eq_sub_zero_or_probability (memLp_cond hmem) (memLp_cond hmem)]
  change ((∫x,f x*f x ∂μ)-(∫x,f x ∂μ)*(∫x,f x ∂μ))-
    ((∫x,f x*f x ∂cond μ A)-(∫x,f x ∂cond μ A)*(∫x,f x ∂cond μ A))≤_
  simp_rw [←pow_two]
  have hlo:=(abs_le.mp hmeanSq).1
  have hhi:=(abs_le.mp hsq).2
  nlinarith only [hlo,hhi]

lemma score_curvature_conditioning_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {s B C : ℝ} (hs : 0≤s) (hB : 0≤B) (hC : 0≤C)
    (f g : Ω→ℝ) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀x,|f x|≤B) (hc : ∀x,|g x|≤C) :
    s*(∫x,g x ∂cond μ A)-s^2*covariance f f (cond μ A)-
      (2*s*C+6*s^2*B^2)*μ.real Aᶜ≤
    s*(∫x,g x ∂μ)-s^2*covariance f f μ := by
  have hmean:=(abs_le.mp (integral_cond_difference_le μ hA hC g hg hc)).1
  have hcov:=covariance_cond_self_upper μ hA hB f hf hb
  have h1:=mul_le_mul_of_nonneg_left hmean hs
  have h2:=mul_le_mul_of_nonneg_left hcov (sq_nonneg s)
  nlinarith only [h1,h2]

section PositiveWeights
open WilsonBlockElimination CompactTransferGap
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

lemma normalizedLaw_real_apply (μ : Measure X) [IsProbabilityMeasure μ]
    (W : C(X,ℝ)) (hW : ∀x,0<W x) (A : Set X) (hA : MeasurableSet A) :
    (normalizedLaw μ W).real A=(∫x in A,W x ∂μ)/(∫x,W x ∂μ) := by
  have hz:=partition_pos μ W hW
  rw [normalizedLaw_eq_tilted_log μ W hW,measureReal_def,tilted_apply_eq_ofReal_integral' _ hA]
  simp only [Real.exp_log (hW _)]
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x=>div_nonneg (hW x).le hz.le)),integral_div]

lemma normalizedLaw_real_ratio (μ : Measure X) [IsProbabilityMeasure μ]
    (W V : C(X,ℝ)) (hW : ∀x,0<W x) (hV : ∀x,0<V x) (R : ℝ)
    (hlo : ∀x,Real.exp (-R)*W x≤V x) (hhi : ∀x,V x≤Real.exp R*W x)
    (A : Set X) (hA : MeasurableSet A) :
    (normalizedLaw μ V).real A≤Real.exp (2*R)*(normalizedLaw μ W).real A := by
  have hIW:=IntegralKernel.integrable_continuous_fun μ W.continuous
  have hIV:=IntegralKernel.integrable_continuous_fun μ V.continuous
  have hnum:=integral_mono (μ:=μ.restrict A) hIV.integrableOn
    (hIW.integrableOn.const_mul (Real.exp R)) hhi
  rw [integral_const_mul] at hnum
  have hden:=integral_mono (hIW.const_mul (Real.exp (-R))) hIV hlo
  rw [integral_const_mul] at hden
  have hZW:=partition_pos μ W hW
  have hZV:=partition_pos μ V hV
  have hn : 0≤∫x in A,W x ∂μ:=integral_nonneg (fun x=>(hW x).le)
  rw [normalizedLaw_real_apply μ V hV A hA,normalizedLaw_real_apply μ W hW A hA]
  calc
    _≤(Real.exp R*(∫x in A,W x ∂μ))/(∫x,V x ∂μ):=div_le_div_of_nonneg_right hnum hZV.le
    _≤(Real.exp R*(∫x in A,W x ∂μ))/(Real.exp (-R)*(∫x,W x ∂μ)):=
      div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hn) (by positivity) hden
    _=Real.exp (2*R)*((∫x in A,W x ∂μ)/(∫x,W x ∂μ)) := by
      have he : Real.exp (2*R)=Real.exp R/Real.exp (-R) := by
        rw [←Real.exp_sub]
        congr 1
        ring
      rw [he]
      ring
end PositiveWeights

end ConditionalResponse

def regionPhaseLaw (n j : ℕ) (β α : ℝ) (ν : Measure SU2)
    (S : Finset (NoiseIndex n j)) (t : ℝ) : Measure (S→SU2):=
  normalizedLaw (Measure.pi (fun _ : S=>ν)) (regionPhaseWeight n j β α S t)

instance regionPhaseLaw_probability (n j : ℕ) (β α : ℝ) (ν : Measure SU2)
    [IsProbabilityMeasure ν] (S : Finset (NoiseIndex n j)) (t : ℝ) :
    IsProbabilityMeasure (regionPhaseLaw n j β α ν S t):=
  isProbabilityMeasure_normalizedLaw _ _ (regionPhaseWeight_pos n j β α S t)

@[simp] lemma regionPhaseLaw_zero (n j : ℕ) (β α : ℝ) (ν : Measure SU2)
    (S : Finset (NoiseIndex n j)) :
    regionPhaseLaw n j β α ν S 0=regionLaw n j β α ν 1 S 1 := by
  simp only [regionPhaseLaw,regionPhaseWeight_zero,regionLaw]

def regionGood (n j : ℕ) (S : Finset (NoiseIndex n j)) (r : ℝ) : Set (S→SU2):=
  univ.pi (fun _ : S=>chartBall r)

lemma regionGood_measurable (n j : ℕ) (S : Finset (NoiseIndex n j)) {r : ℝ} (hrπ : r≤Real.pi) :
    MeasurableSet (regionGood n j S r):=
  MeasurableSet.univ_pi (fun _=>measurableSet_chartBall hrπ)

lemma cond_regionPhaseLaw (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    {r : ℝ} (hrπ : r≤Real.pi) (t : ℝ) :
    _root_.ProbabilityTheory.cond (regionPhaseLaw n j β α volume S t) (regionGood n j S r)=
      regionPhaseLaw n j β α (smallHaar r) S t := by
  rw [regionPhaseLaw,cond_normalizedLaw _ _ (regionPhaseWeight_pos n j β α S t)
    (regionGood_measurable n j S hrπ),regionGood,cond_pi_rectangle]
  · rfl
  · exact fun _=>measurableSet_chartBall hrπ

lemma regionLogMarginal_second_actual (n j : ℕ) (β α : ℝ) (ν : Measure SU2)
    [IsProbabilityMeasure ν] (S : Finset (NoiseIndex n j)) (t : ℝ) :
    deriv (deriv (regionLogMarginal n j β α ν S)) t=
      (α*β)*(∫u,regionPhaseContact n j S t u ∂regionPhaseLaw n j β α ν S t)-
      (α*β)^2*_root_.ProbabilityTheory.covariance (regionPhaseScore n j S t)
        (regionPhaseScore n j S t) (regionPhaseLaw n j β α ν S t) := by
  rw [regionLogMarginal_second]
  simp only [regionPhaseLaw,integral_normalizedLaw _ _ (regionPhaseWeight_pos n j β α S t),
    covariance_normalizedLaw _ _ (regionPhaseWeight_pos n j β α S t)]

theorem regional_curvature_with_bad_mass (n j : ℕ) {β α : ℝ} (hs : 0≤α*β)
    (S : Finset (NoiseIndex n j)) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) (t : ℝ) :
    deriv (deriv (regionLogMarginal n j β α (smallHaar r) S)) t-
      (4*(α*β)+24*(α*β)^2)*(regionPhaseLaw n j β α volume S t).real (regionGood n j S r)ᶜ≤
      deriv (deriv (regionLogMarginal n j β α volume S)) t := by
  have :=smallHaar_probability hr hrπ
  have h:=ConditionalResponse.score_curvature_conditioning_error
    (regionPhaseLaw n j β α volume S t) (regionGood_measurable n j S hrπ) hs
    (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤2)
    (regionPhaseScore n j S t) (regionPhaseContact n j S t)
    (regionPhaseScore n j S t).continuous.measurable (regionPhaseContact n j S t).continuous.measurable
    (fun u=>phaseScore_probe_bound n j t (regionHistory n j S u))
    (fun u=>phaseContact_probe_bound n j t (regionHistory n j S u))
  rw [cond_regionPhaseLaw n j β α S hrπ t] at h
  rw [regionLogMarginal_second_actual,regionLogMarginal_second_actual]
  convert! h using 1
  ring

lemma potential_lower_outside_chart {r : ℝ} (hr : 0<r) (hr1 : r≤1) (u : SU2)
    (hu : u∉chartBall r) : r^2/8≤SU2WilsonBlockIntegration.potential u := by
  by_contra hn
  have hp : SU2WilsonBlockIntegration.potential u<r^2/8:=lt_of_not_ge hn
  have hr2 : r^2≤1:=by nlinarith only [(sq_le_sq₀ hr.le zero_le_one).mpr hr1]
  have hscalar : -1<SU2WilsonBlockIntegration.Thermal.scalar u := by
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq] at hp
    nlinarith only [hp,hr2]
  have hnorm : ‖logChart u‖<r := by
    have hn:=norm_logChart_sq_le_potential u
    exact (sq_lt_sq₀ (norm_nonneg (logChart u)) hr.le).mp (by nlinarith only [hp,hn])
  exact hu ⟨logChart u,by simpa only [Metric.mem_ball,dist_zero_right] using hnorm,
    expChart_logChart u hscalar⟩

lemma regionGood_compl_subset_potential (n j : ℕ) (S : Finset (NoiseIndex n j))
    {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    (regionGood n j S r)ᶜ⊆{u : S→SU2 | r^2/8≤SU2HaarLaplace.coordinatePotential u} := by
  intro u hu
  have hi : ∃i : S,u i∉chartBall r:=by
    simpa only [regionGood,Set.mem_compl_iff,mem_univ_pi,not_forall] using hu
  obtain ⟨i,hi⟩:=hi
  have h:=potential_lower_outside_chart hr hr1 (u i) hi
  have hs:=Finset.single_le_sum (fun k (_ : k∈(univ : Finset S))=>
    (SU2WilsonBlockIntegration.potential_bounds (u k)).1) (mem_univ i)
  exact h.trans hs

def regionalBadThreshold (α : ℝ) (j : ℕ) : ℝ:=
  activityThreshold α j ((responseRadius α j)^2/(8*34))

def regionalBadRate (α : ℝ) (j : ℕ) : ℝ:=
  fixedNoiseRate α j*(responseRadius α j)^2/(16*34)

lemma regionalBadRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<regionalBadRate α j := by
  have hc:=fixedNoiseRate_pos hα j
  have hr : 0<responseRadius α j:=div_pos (jointRadius_pos hα j) (by norm_num)
  unfold regionalBadRate
  positivity

theorem regional_identity_bad_tail {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalBadThreshold α j≤β)
    (n : ℕ) (S : Finset (NoiseIndex n j)) (hS : S.Nonempty) (hScard : S.card≤34) :
    (regionPhaseLaw n j β α volume S 0).real (regionGood n j S (responseRadius α j))ᶜ≤
      Real.exp (-β*regionalBadRate α j) := by
  let r:=responseRadius α j
  let δ:=r^2/(8*34)
  have hr : 0<r:=div_pos (jointRadius_pos hα j) (by norm_num)
  have hr1 : r≤1:=by
    have hR:=jointRadius_le α j
    dsimp only [r,responseRadius]
    linarith
  have hδ : 0<δ:=by dsimp only [δ];positivity
  have hβ0 : 0<β:=(activityThreshold_pos hα j δ).trans_le hβ
  have hV : SU2WilsonAssembly.ScaleTwo.totalAction n (1:Field n)=0:=by
    simpa only [profileField_zero,zero_mul,Real.cos_zero,sub_self,sum_const_zero] using
      totalAction_profile n (probeProfile n) 0
  have htail:=regional_noise_tail_le hα j hδ hβ n 1 hV S (1:NoiseConfig n j)
    (by intro i hi hnot;simpa only [Pi.one_apply,SU2WilsonAssembly.Periodic.potential_one]
      using (quietThreshold_pos hα j hδ).le)
  rw [regionPhaseLaw_zero]
  have :=regionLaw_probability n j β α volume 1 S (1:NoiseConfig n j)
  have hc34 : (S.card:ℝ)≤34:=by exact_mod_cast hScard
  have hc1 : (1:ℝ)≤S.card:=by exact_mod_cast hS.card_pos
  have hsub : (regionGood n j S r)ᶜ⊆{u : S→SU2 | δ*(S.card:ℝ)≤SU2HaarLaplace.coordinatePotential u} := by
    intro u hu
    have hh:=regionGood_compl_subset_potential n j S hr hr1 hu
    have hm:=mul_le_mul_of_nonneg_left hc34 hδ.le
    have he : δ*34=r^2/8:=by dsimp only [δ];ring
    exact (hm.trans_eq he).trans hh
  refine ((measureReal_mono hsub).trans htail).trans ?_
  apply Real.exp_le_exp.mpr
  have hc:=fixedNoiseRate_pos hα j
  have hh:=mul_le_mul_of_nonneg_left hc1 (show 0≤β*fixedNoiseRate α j*δ/2 by positivity)
  have he : β*fixedNoiseRate α j*δ/2=β*regionalBadRate α j:=by
    dsimp only [δ,r,regionalBadRate]
    ring
  rw [he] at hh
  calc
    -β*fixedNoiseRate α j*δ*(S.card:ℝ)/2=-(β*fixedNoiseRate α j*δ/2)*(S.card:ℝ) := by ring
    _=-(β*regionalBadRate α j)*(S.card:ℝ) := by rw [he]
    _≤-β*regionalBadRate α j := by nlinarith only [hh]

theorem regional_bad_tilt_bound (n j : ℕ) {β α : ℝ} (hs : 0≤α*β)
    (S : Finset (NoiseIndex n j)) {r : ℝ} (hrπ : r≤Real.pi) (t : ℝ) :
    (regionPhaseLaw n j β α volume S t).real (regionGood n j S r)ᶜ≤
      Real.exp (4*(α*β)*|t|)*(regionPhaseLaw n j β α volume S 0).real (regionGood n j S r)ᶜ := by
  have hlo (u : S→SU2) :
      Real.exp (-(2*(α*β)*|t|))*regionPhaseWeight n j β α S 0 u≤regionPhaseWeight n j β α S t u := by
    simp only [regionPhaseWeight,ContinuousMap.coe_mk,phaseSource_zero,ContinuousMap.coe_zero,
      Pi.zero_apply,Real.exp_zero,mul_one]
    have hb:=(abs_le.mp (phaseSource_probe_bound n j hs t (regionHistory n j S u))).1
    have he:=Real.exp_le_exp.mpr hb
    have hh:=mul_le_mul_of_nonneg_left he (regionWeight_pos n j β α 1 S 1 u).le
    nlinarith only [hh]
  have hhi (u : S→SU2) :
      regionPhaseWeight n j β α S t u≤Real.exp (2*(α*β)*|t|)*regionPhaseWeight n j β α S 0 u := by
    simp only [regionPhaseWeight,ContinuousMap.coe_mk,phaseSource_zero,ContinuousMap.coe_zero,
      Pi.zero_apply,Real.exp_zero,mul_one]
    have hb:=(abs_le.mp (phaseSource_probe_bound n j hs t (regionHistory n j S u))).2
    have he:=Real.exp_le_exp.mpr hb
    have hh:=mul_le_mul_of_nonneg_left he (regionWeight_pos n j β α 1 S 1 u).le
    nlinarith only [hh]
  have hh:=ConditionalResponse.normalizedLaw_real_ratio (Measure.pi (fun _ : S=>(volume:Measure SU2)))
    (regionPhaseWeight n j β α S 0) (regionPhaseWeight n j β α S t)
    (regionPhaseWeight_pos n j β α S 0) (regionPhaseWeight_pos n j β α S t)
    (2*(α*β)*|t|) hlo hhi (regionGood n j S r)ᶜ (regionGood_measurable n j S hrπ).compl
  have he : 2*(2*(α*β)*|t|)=4*(α*β)*|t|:=by ring
  rw [he] at hh
  exact hh

def regionalResponseRadius (α : ℝ) (j : ℕ) : ℝ:=
  min (responseRadius α j) (regionalBadRate α j/(8*α))

lemma regionalResponseRadius_pos {α : ℝ} (hα : 0<α) (j : ℕ) :
    0<regionalResponseRadius α j := by
  have hr : 0<responseRadius α j:=div_pos (jointRadius_pos hα j) (by norm_num)
  have ha:=regionalBadRate_pos hα j
  unfold regionalResponseRadius
  positivity

def regionalResponseBeta (α : ℝ) (j : ℕ) : ℝ:=max (jointBeta α j)
  (max (regionalBadThreshold α j)
    (max 1 (8*(8*α+48*α^2)/((regionalBadRate α j/2)^2*localHistoryCoercivity α))))

/-- The regional Haar-response threshold inherits the logarithmic depth range. -/
theorem depth_le_log_of_regionalResponseBeta_le {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : regionalResponseBeta α j≤β) : (j:ℝ)≤Real.log β/Real.log 17 :=
  depth_le_log_of_jointBeta_le hα j ((le_max_left _ _).trans hβ)

/-- No positive linear-in-beta depth range satisfies this regional threshold. -/
theorem not_regionalResponseBeta_le_of_linear_depth {α c β : ℝ}
    (hα : 0<α) (hc : 0<c) (j : ℕ) (hβ : 1/c^2<β) (hj : c*β≤(j:ℝ)) :
    ¬regionalResponseBeta α j≤β := by
  intro h
  exact not_jointBeta_le_of_linear_depth hα hc j hβ hj ((le_max_left _ _).trans h)

theorem regional_bad_tail {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalResponseBeta α j≤β) (n : ℕ)
    (S : Finset (NoiseIndex n j)) (hS : S.Nonempty) (hScard : S.card≤34)
    {t : ℝ} (ht : |t|≤regionalResponseRadius α j) :
    (regionPhaseLaw n j β α volume S t).real (regionGood n j S (responseRadius α j))ᶜ≤
      Real.exp (-β*(regionalBadRate α j/2)) := by
  have hβJ : jointBeta α j≤β:=(le_max_left _ _).trans hβ
  have hβbad : regionalBadThreshold α j≤β:=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ0 : 0≤β:=(jointBeta_pos hα j).le.trans hβJ
  have hrπ : responseRadius α j≤Real.pi:=by
    have hh:=jointRadius_le α j
    dsimp only [responseRadius]
    linarith [Real.two_le_pi]
  have h0:=regional_identity_bad_tail hα j hβbad n S hS hScard
  have htilt:=regional_bad_tilt_bound n j (mul_nonneg hα.le hβ0) S hrπ t
  have hm:=mul_le_mul_of_nonneg_left h0 (Real.exp_pos (4*(α*β)*|t|)).le
  refine htilt.trans (hm.trans ?_)
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht' : |t|≤regionalBadRate α j/(8*α):=
    ht.trans (min_le_right _ _)
  have hpay:=(le_div_iff₀ (by positivity : (0:ℝ)<8*α)).mp ht'
  have hh:=mul_le_mul_of_nonneg_left hpay hβ0
  nlinarith only [hh]

private lemma quadratic_tail_payment {a κ α β p : ℝ}
    (ha : 0<a) (hκ : 0<κ) (hα : 0≤α) (hβ : 1≤β) (hp : 0≤p)
    (hpbound : p≤Real.exp (-β*a))
    (hpay : 8*(8*α+48*α^2)/(a^2*κ)≤β) :
    (4*(α*β)+24*(α*β)^2)*p≤β*κ/8 := by
  have hβ0 : 0≤β:=by linarith only [hβ]
  have he:=Real.pow_div_factorial_le_exp (β*a) (mul_nonneg hβ0 ha.le) 2
  norm_num only [Nat.factorial_two,Nat.cast_ofNat] at he
  have hm:=mul_le_mul_of_nonneg_left he hp
  have hpExp:=mul_le_mul_of_nonneg_right hpbound (Real.exp_pos (β*a)).le
  have hexp : Real.exp (-β*a)*Real.exp (β*a)=1:=by
    rw [←Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hexp] at hpExp
  have hpb : p*β^2≤2/a^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    nlinarith only [hm,hpExp]
  have hβsq : β≤β^2:=by nlinarith only [hβ]
  have hpoly : 4*(α*β)+24*(α*β)^2≤β^2*(4*α+24*α^2) := by
    have h:=mul_le_mul_of_nonneg_left hβsq (show 0≤4*α by positivity)
    nlinarith only [h]
  have h1:=mul_le_mul_of_nonneg_right hpoly hp
  have h2:=mul_le_mul_of_nonneg_right hpb (show 0≤4*α+24*α^2 by positivity)
  have h3 : (2/a^2)*(4*α+24*α^2)≤β*κ/8 := by
    have hh:=(div_le_iff₀ (mul_pos (sq_pos_of_pos ha) hκ)).mp hpay
    have heq : (2/a^2)*(4*α+24*α^2)=(8*α+48*α^2)/a^2:=by ring
    rw [heq]
    apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
    nlinarith only [hh]
  nlinarith only [h1,h2,h3]

theorem regional_haar_second_lower {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalResponseBeta α j≤β) (n : ℕ)
    (S : Finset (NoiseIndex n j)) (hS : S.Nonempty) (hScard : S.card≤34)
    {t : ℝ} (ht : |t|≤regionalResponseRadius α j) :
    β*localHistoryCoercivity α/8≤deriv (deriv (regionLogMarginal n j β α volume S)) t := by
  have hβJ : jointBeta α j≤β:=(le_max_left _ _).trans hβ
  have hβ0 : 0≤β:=(jointBeta_pos hα j).le.trans hβJ
  have hβ1 : 1≤β:=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have hβpay : 8*(8*α+48*α^2)/((regionalBadRate α j/2)^2*localHistoryCoercivity α)≤β:=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
  have hr : 0<responseRadius α j:=div_pos (jointRadius_pos hα j) (by norm_num)
  have hrπ : responseRadius α j≤Real.pi:=by
    have hh:=jointRadius_le α j
    dsimp only [responseRadius]
    linarith [Real.two_le_pi]
  have hgood:=smallHaar_region_second_lower hα j hβJ n S (ht.trans (min_le_left _ _))
  have hcompare:=regional_curvature_with_bad_mass n j (mul_nonneg hα.le hβ0) S hr hrπ t
  have htail:=regional_bad_tail hα j hβ n S hS hScard ht
  have hpay:=quadratic_tail_payment (div_pos (regionalBadRate_pos hα j) (by norm_num))
    (localHistoryCoercivity_pos hα) hα.le hβ1
    (show 0≤(regionPhaseLaw n j β α volume S t).real (regionGood n j S (responseRadius α j))ᶜ
      from measureReal_nonneg) htail hβpay
  nlinarith only [hgood,hcompare,hpay]

theorem regional_haar_centered_lower {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalResponseBeta α j≤β) (n : ℕ)
    (S : Finset (NoiseIndex n j)) (hS : S.Nonempty) (hScard : S.card≤34)
    {t : ℝ} (ht : |t|≤regionalResponseRadius α j) :
    β*localHistoryCoercivity α/16*t^2≤regionLogMarginal n j β α volume S t-
      regionLogMarginal n j β α volume S 0-t*deriv (regionLogMarginal n j β α volume S) 0 := by
  have hh:=real_quadratic_lower _
    (fun x=>(hasDerivAt_regionLogMarginal n j β α volume S x).differentiableAt)
    (fun x=>(hasDerivAt_regionLogMarginal_deriv n j β α volume S x).differentiableAt)
    (regionalResponseRadius_pos hα j).le (β*localHistoryCoercivity α/8)
    (fun x hx=>regional_haar_second_lower hα j hβ n S hS hScard hx) ht
  convert! hh using 1
  ring

def coarsestMeanSupport (n : ℕ) : (j : ℕ)→Link 4 n→Finset (NoiseIndex n j)
  | 0,l=>meanSupport n l
  | j+1,l=>(coarsestMeanSupport n j l).disjSum (∅ : Finset (RootIndex (scaleIndex n (j+1))))

lemma card_coarsestMeanSupport_le (n : ℕ) : ∀j (l : Link 4 n),(coarsestMeanSupport n j l).card≤32 := by
  intro j
  induction j with
  | zero=>exact card_meanSupport_le n
  | succ j ih=>
    intro l
    change ((coarsestMeanSupport n j l).disjSum (∅ : Finset (RootIndex (scaleIndex n (j+1))))).card≤32
    rw [card_disjSum,Finset.card_empty,Nat.add_zero]
    exact ih l

lemma coarsestMean_depends (n : ℕ) : ∀j (l : Link 4 n) (u v : NoiseConfig n j),
    (∀i∈coarsestMeanSupport n j l,u i=v i)→
    mean (coarsestField n j (fixedRootMap n j 1 u)) l=
      mean (coarsestField n j (fixedRootMap n j 1 v)) l := by
  intro j
  induction j with
  | zero=>intro l u v h;exact mean_rootedSection_depends n 1 l u v h
  | succ j ih=>
    intro l u v h
    apply ih l (fun i=>u (.inl i)) (fun i=>v (.inl i))
    intro i hi
    exact h (.inl i) (Finset.inl_mem_disjSum.mpr hi)

def oldestCoordinate (n : ℕ) : (j : ℕ)→Link 4 n→NoiseIndex n j
  | 0,l=>.inl l
  | j+1,l=>.inl (oldestCoordinate n j l)

/-- A nonempty region containing every independent variable used by the source. -/
def sourceRegion (n j : ℕ) : Finset (NoiseIndex n j):=
  insert (oldestCoordinate n j (linkAt (probePlaquette n) 0))
    (coarsestMeanSupport n j (linkAt (probePlaquette n) 0))

lemma sourceRegion_nonempty (n j : ℕ) : (sourceRegion n j).Nonempty:=insert_nonempty _ _

lemma card_sourceRegion_le (n j : ℕ) : (sourceRegion n j).card≤33:=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_coarsestMeanSupport_le n j _) 1)

lemma sourceRegion_depends (n j : ℕ) (β α t : ℝ) (u v : NoiseConfig n j)
    (h : ∀i∈sourceRegion n j,u i=v i) :
    phaseSource n j β α (probeProfile n) t (fixedRootMap n j 1 u)=
      phaseSource n j β α (probeProfile n) t (fixedRootMap n j 1 v) := by
  rw [phaseSource_probe,phaseSource_probe]
  rw [coarsestMean_depends n j _ u v (fun i hi=>h i (mem_insert_of_mem hi))]

namespace Conjugation
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedPressure SU2WilsonAveragedLaplace
open SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedBlock SU2WilsonAveragedHessian
open SU2WilsonAveragedCartanJets WilsonBlockGauge SU2WilsonAveragedLinearization

lemma gaugeAct_constant_one (n : ℕ) (g : SU2) : WilsonDyadicGeometry.gaugeAct (fun _ : Site 4 n=>g) (1:Field n)=1 := by
  funext e
  simp [WilsonDyadicGeometry.gaugeAct]

lemma rootedSection_conjugate (n : ℕ) (g : SU2) (u : RootConfig n) :
    WilsonDyadicGeometry.gaugeAct (fun _ : Site 4 (doubleIndex n)=>g)
      (rootedSection n 1 (fun i=>g⁻¹*u i*g))=rootedSection n 1 u := by
  have h:=gauge_rootedSection_conjugate n (fun _=>g) 1 u
  have he : conjugateRootNoise n (fun _=>g) u=(fun i=>g⁻¹*u i*g):=rfl
  rw [he,referenceLift_one,gaugeAct_constant_one] at h
  conv_rhs=>rw [rootedSection_eq_extendNoise,referenceLift_one,mul_one]
  simpa only [Pi.one_apply,mul_one,Pi.mul_apply] using h

lemma fixedRootMap_conjugate (n : ℕ) (g : SU2) : ∀j (u : NoiseConfig n j),
    historyGaugeAct n (fun _k _=>g) j (fixedRootMap n j 1 (fun i=>g⁻¹*u i*g))=fixedRootMap n j 1 u := by
  intro j
  induction j with
  | zero=>intro u;exact rootedSection_conjugate n g u
  | succ j ih=>
    intro u
    change (WilsonDyadicGeometry.gaugeAct (fun _=>g)
      (rootedSection (scaleIndex n (j+1)) (referenceFamily n 1 (j+1)) (fun i=>g⁻¹*u (.inr i)*g)),
      historyGaugeAct n (fun _k _=>g) j (fixedRootMap n j 1 (fun i=>g⁻¹*u (.inl i)*g)))=
      (rootedSection (scaleIndex n (j+1)) (referenceFamily n 1 (j+1)) (fun i=>u (.inr i)),
      fixedRootMap n j 1 (fun i=>u (.inl i)))
    rw [referenceFamily_one,rootedSection_conjugate,ih]

lemma historyCost_conjugate (n j : ℕ) (β α : ℝ) (g : SU2) (V : Field n) (u : NoiseConfig n j) :
    historyCost n j β α (V,fixedRootMap n j 1 (fun i=>g⁻¹*u i*g))=
      historyCost n j β α (WilsonDyadicGeometry.gaugeAct (fun _=>g) V,fixedRootMap n j 1 u) := by
  have h:=historyCost_gauge n j (fun _k _=>g) (fun k x=>rfl) β α V
    (fixedRootMap n j 1 (fun i=>g⁻¹*u i*g))
  rw [fixedRootMap_conjugate] at h
  exact h.symm

private def quaternionJ : ℍ:=⟨0,0,1,0⟩
private lemma norm_quaternionJ : ‖quaternionJ‖=1 := by
  have h:=Quaternion.normSq_eq_norm_mul_self quaternionJ
  have hsq : Quaternion.normSq quaternionJ=1:=by norm_num [quaternionJ,Quaternion.normSq_def']
  rw [hsq] at h
  nlinarith [norm_nonneg quaternionJ]

def cartanFlipper : SU2:=⟨SU2WilsonCoordinates.matrix quaternionJ,matrix_mem quaternionJ norm_quaternionJ⟩

@[simp] lemma quaternion_cartanFlipper : quaternion cartanFlipper=(⟨0,0,1,0⟩ : ℍ) := by
  apply Quaternion.ext <;> simp [cartanFlipper,quaternion,SU2WilsonCoordinates.matrix,quaternionJ]

lemma cartanFlipper_profile (n : ℕ) (a : Link 4 n→ℝ) (t : ℝ) :
    WilsonDyadicGeometry.gaugeAct (fun _=>cartanFlipper) (profileField n a t)=profileField n a (-t) := by
  funext l
  apply quaternion_injective
  simp only [WilsonDyadicGeometry.gaugeAct,profileField,quaternion_mul,quaternion_inv_star,quaternion_cartanFlipper,
    quaternion_cartanHom,Circle.coe_exp]
  apply Quaternion.ext <;>
    simp [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      -Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  all_goals simp only [←neg_mul,←Complex.ofReal_neg,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  all_goals simp only [neg_mul,Real.cos_neg,Real.sin_neg]

end Conjugation

lemma updateFinset_conjugate (n j : ℕ) (S : Finset (NoiseIndex n j)) (g : SU2) (u : S→SU2) :
    Function.updateFinset (1:NoiseConfig n j) S (fun i=>g⁻¹*u i*g)=
      fun i=>g⁻¹*Function.updateFinset (1:NoiseConfig n j) S u i*g := by
  funext i
  by_cases hi : i∈S <;> simp [Function.updateFinset,hi]

lemma regionPhaseWeight_conjugate (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (t : ℝ) (u : S→SU2) :
    regionPhaseWeight n j β α S t (fun i=>Conjugation.cartanFlipper⁻¹*u i*Conjugation.cartanFlipper)=
      regionPhaseWeight n j β α S (-t) u := by
  rw [regionPhaseWeight_exp,regionPhaseWeight_exp]
  unfold regionHistory
  rw [updateFinset_conjugate,Conjugation.historyCost_conjugate,Conjugation.cartanFlipper_profile]

theorem regionLogMarginal_even (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (t : ℝ) :
    regionLogMarginal n j β α volume S (-t)=regionLogMarginal n j β α volume S t := by
  have h:=SU2WilsonAveragedHaarFrames.integral_conjugatePi
    (fun _ : S=>Conjugation.cartanFlipper) (regionPhaseWeight n j β α S t)
  simp_rw [regionPhaseWeight_conjugate] at h
  unfold regionLogMarginal logPartition
  rw [←MeasureTheory.volume_pi,h]

theorem regionLogMarginal_deriv_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) :
    deriv (regionLogMarginal n j β α volume S) 0=0 := by
  let g:=regionLogMarginal n j β α volume S
  have hd : HasDerivAt g (deriv g 0) 0:=
    (hasDerivAt_regionLogMarginal n j β α volume S 0).differentiableAt.hasDerivAt
  have hd' : HasDerivAt g (deriv g 0) (-(0:ℝ)):=by simpa using hd
  have hh:=hd'.comp (0:ℝ) (hasDerivAt_id (0:ℝ)).neg
  change HasDerivAt (fun t : ℝ=>g (-t)) ((deriv g 0)*(-1)) 0 at hh
  have he : (fun t : ℝ=>g (-t))=g:=funext (regionLogMarginal_even n j β α S)
  rw [he] at hh
  have h:=hh.unique hd
  linarith only [h]

/-- Identity-normalized partition ratio with full selected Haar integration. -/
def regionalFreeEnergy (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (t : ℝ) : ℝ:=
  -Real.log ((∫u,regionPhaseWeight n j β α S t u)/(∫u,regionPhaseWeight n j β α S 0 u))

lemma regionalFreeEnergy_eq (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (t : ℝ) :
    regionalFreeEnergy n j β α S t=
      regionLogMarginal n j β α volume S t-regionLogMarginal n j β α volume S 0 := by
  have h1:=partition_pos (volume:Measure (S→SU2)) _ (regionPhaseWeight_pos n j β α S t)
  have h0:=partition_pos (volume:Measure (S→SU2)) _ (regionPhaseWeight_pos n j β α S 0)
  unfold regionalFreeEnergy regionLogMarginal logPartition
  rw [Real.log_div h1.ne' h0.ne',←MeasureTheory.volume_pi]
  ring

theorem regionalFreeEnergy_lower {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalResponseBeta α j≤β) (n : ℕ)
    (S : Finset (NoiseIndex n j)) (hS : S.Nonempty) (hScard : S.card≤34)
    {t : ℝ} (ht : |t|≤regionalResponseRadius α j) :
    β*localHistoryCoercivity α/16*t^2≤regionalFreeEnergy n j β α S t := by
  have h:=regional_haar_centered_lower hα j hβ n S hS hScard ht
  rw [regionLogMarginal_deriv_zero,mul_zero,sub_zero,←regionalFreeEnergy_eq] at h
  exact h

theorem sourceRegion_freeEnergy_lower {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalResponseBeta α j≤β) (n : ℕ)
    {t : ℝ} (ht : |t|≤regionalResponseRadius α j) :
    β*localHistoryCoercivity α/16*t^2≤regionalFreeEnergy n j β α (sourceRegion n j) t :=
  regionalFreeEnergy_lower hα j hβ n _ (sourceRegion_nonempty n j)
    ((card_sourceRegion_le n j).trans (by norm_num)) ht

theorem regionalFreeEnergy_coercive {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalResponseBeta α j≤β) (n : ℕ)
    (S : Finset (NoiseIndex n j)) (hS : S.Nonempty) (hScard : S.card≤34)
    {t : ℝ} (ht : |t|≤regionalResponseRadius α j) :
    β*(localHistoryCoercivity α/192)*
      SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t)≤
        regionalFreeEnergy n j β α S t := by
  have hβJ : jointBeta α j≤β:=(le_max_left _ _).trans hβ
  have hβ0 : 0≤β:=(jointBeta_pos hα j).le.trans hβJ
  have hκ:=localHistoryCoercivity_pos hα
  have ha:=coarseAction_profile_upper n (probeProfile n) t
  rw [probeProfile_mass,mul_one] at ha
  have hm:=mul_le_mul_of_nonneg_left ha (show 0≤β*(localHistoryCoercivity α/192) by positivity)
  have hmain:=regionalFreeEnergy_lower hα j hβ n S hS hScard ht
  nlinarith only [hm,hmain]

theorem sourceRegion_stability {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalResponseBeta α j≤β) (n : ℕ)
    {t : ℝ} (ht : |t|≤regionalResponseRadius α j) :
    β*(localHistoryCoercivity α/192)*
      SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t)≤
        regionalFreeEnergy n j β α (sourceRegion n j) t :=
  regionalFreeEnergy_coercive hα j hβ n _ (sourceRegion_nonempty n j)
    ((card_sourceRegion_le n j).trans (by norm_num)) ht

lemma regionalResponseBeta_pos {α : ℝ} (hα : 0<α) (j : ℕ) :
    0<regionalResponseBeta α j:=
  (jointBeta_pos hα j).trans_le (le_max_left _ _)

theorem uniform_sourceRegion_stability {α : ℝ} (hα : 0<α) :
    ∃κ : ℝ,0<κ ∧ ∀j : ℕ,∃r : ℝ,0<r ∧ ∃B : ℝ,0<B ∧
      ∀β : ℝ,B≤β→∀n : ℕ,∀t : ℝ,|t|≤r→
        β*κ*SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t)≤
          regionalFreeEnergy n j β α (sourceRegion n j) t := by
  have hκ:=localHistoryCoercivity_pos hα
  refine ⟨localHistoryCoercivity α/192,by positivity,fun j=>?_⟩
  refine ⟨regionalResponseRadius α j,regionalResponseRadius_pos hα j,
    regionalResponseBeta α j,regionalResponseBeta_pos hα j,?_⟩
  intro β hβ n t ht
  exact sourceRegion_stability hα j hβ n ht

theorem exists_nonflat_probe {α : ℝ} (hα : 0<α) (j : ℕ) :
    ∃t : ℝ,0<t ∧ |t|≤regionalResponseRadius α j ∧
      ∀n : ℕ,0<SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t) := by
  let t:=regionalResponseRadius α j/2
  have hr:=regionalResponseRadius_pos hα j
  have ht : 0<t:=by dsimp only [t];positivity
  have htR : |t|≤regionalResponseRadius α j:=by rw [abs_of_pos ht];dsimp only [t];linarith
  have hR1 : regionalResponseRadius α j≤1:=by
    have h1:=min_le_left (responseRadius α j) (regionalBadRate α j/(8*α))
    have h2:=jointRadius_le α j
    dsimp only [responseRadius] at h1
    change regionalResponseRadius α j≤_ at h1
    linarith only [h1,h2]
  have htπ : t≤Real.pi:=by dsimp only [t];linarith [Real.two_le_pi]
  have hc : Real.cos t<1:=by
    simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (by norm_num : (0:ℝ)≤0) htπ ht
  refine ⟨t,ht,htR,fun n=>?_⟩
  exact (sub_pos.mpr hc).trans_le (coarseAction_probe_lower n t)

theorem exists_positive_sourceResponse {α : ℝ} (hα : 0<α) (j : ℕ) :
    ∃t : ℝ,0<t ∧ |t|≤regionalResponseRadius α j ∧
      ∀β : ℝ,regionalResponseBeta α j≤β→∀n : ℕ,
        0<SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t) ∧
          0<regionalFreeEnergy n j β α (sourceRegion n j) t := by
  obtain ⟨t,ht,htR,hS⟩:=exists_nonflat_probe hα j
  refine ⟨t,ht,htR,fun β hβ n=>⟨hS n,?_⟩⟩
  have hβ0 : 0<β:=(regionalResponseBeta_pos hα j).trans_le hβ
  have hκ:=localHistoryCoercivity_pos hα
  exact (by positivity : (0:ℝ)<β*localHistoryCoercivity α/16*t^2).trans_le
    (sourceRegion_freeEnergy_lower hα j hβ n htR)


/-- Full physical history with the independent exterior specified. -/
def frozenHistory (n j : ℕ) (S : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) : C(S→SU2,History n j):=
  ⟨fun u=>fixedRootMap n j 1 (Function.updateFinset ξ S u),
    (continuous_fixedRootMap n 1 j).comp (continuous_updateFinset ξ S)⟩

def frozenPhaseWeight (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (t : ℝ) : C(S→SU2,ℝ):=
  (historyWeight n j β α (profileField n (probeProfile n) t)).comp (frozenHistory n j S ξ)

def frozenSourceMark (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (t : ℝ) : C(S→SU2,ℝ):=
  ⟨fun u=>Real.exp (phaseSource n j β α (probeProfile n) t (frozenHistory n j S ξ u)),by fun_prop⟩

lemma frozenPhaseWeight_zero (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) : frozenPhaseWeight n j β α S ξ 0=regionWeight n j β α 1 S ξ := by
  ext u
  simp only [frozenPhaseWeight,ContinuousMap.comp_apply,profileField_zero]
  rfl

lemma frozenPhaseWeight_product (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (t : ℝ) : frozenPhaseWeight n j β α S ξ t=
      regionWeight n j β α 1 S ξ*frozenSourceMark n j β α S ξ t := by
  ext u
  have h:=historyWeight_source n j β α (profileField n (probeProfile n) t) 1 (frozenHistory n j S ξ u)
  rw [retainedSource_profile] at h
  exact h

def frozenFreeEnergy (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (t : ℝ) : ℝ:=
  -Real.log ((∫u,frozenPhaseWeight n j β α S ξ t u)/(∫u,frozenPhaseWeight n j β α S ξ 0 u))

lemma frozenFreeEnergy_eq_sourceMoment (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (t : ℝ) : frozenFreeEnergy n j β α S ξ t=
      -Real.log (∫u,frozenSourceMark n j β α S ξ t u ∂regionLaw n j β α volume 1 S ξ) := by
  unfold frozenFreeEnergy
  rw [frozenPhaseWeight_product,frozenPhaseWeight_zero,regionLaw,
    integral_normalizedLaw _ _ (regionWeight_pos n j β α 1 S ξ)]
  rfl

lemma frozenSourceMark_independent_exterior (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (hS : sourceRegion n j⊆S) (ξ ζ : NoiseConfig n j) (t : ℝ) :
    frozenSourceMark n j β α S ξ t=frozenSourceMark n j β α S ζ t := by
  ext u
  apply congrArg Real.exp
  apply sourceRegion_depends n j β α t
  intro i hi
  have his:=hS hi
  simp [Function.updateFinset,his]

theorem frozenFreeEnergy_collar (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (hS : sourceRegion n j⊆S) (ξ ζ : NoiseConfig n j)
    (hξζ : ∀i∈collar n j S,i∉S→ξ i=ζ i) (t : ℝ) :
    frozenFreeEnergy n j β α S ξ t=frozenFreeEnergy n j β α S ζ t := by
  rw [frozenFreeEnergy_eq_sourceMoment,frozenFreeEnergy_eq_sourceMoment,
    frozenSourceMark_independent_exterior n j β α S hS ξ ζ t,
    regionLaw_collar n j β α volume 1 S ξ ζ hξζ]

lemma frozenFreeEnergy_one (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j)) (t : ℝ) :
    frozenFreeEnergy n j β α S 1 t=regionalFreeEnergy n j β α S t := by
  have he (x : ℝ) : frozenPhaseWeight n j β α S 1 x=regionPhaseWeight n j β α S x := by
    ext u
    exact (regionPhaseWeight_exp n j β α S x u).symm
  unfold frozenFreeEnergy regionalFreeEnergy
  rw [he,he]

theorem frozenFreeEnergy_stability {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalResponseBeta α j≤β) (n : ℕ)
    (S : Finset (NoiseIndex n j)) (hsource : sourceRegion n j⊆S) (hScard : S.card≤34)
    (ξ : NoiseConfig n j) (hξ : ∀i∈collar n j S,i∉S→ξ i=1)
    {t : ℝ} (ht : |t|≤regionalResponseRadius α j) :
    β*(SU2WilsonAveragedStability.localHistoryCoercivity α/192)*
      SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t)≤
        frozenFreeEnergy n j β α S ξ t := by
  rw [frozenFreeEnergy_collar n j β α S hsource ξ 1 (by simpa only [Pi.one_apply] using hξ) t,
    frozenFreeEnergy_one]
  exact regionalFreeEnergy_coercive hα j hβ n S ((sourceRegion_nonempty n j).mono hsource) hScard ht


/-- The canonical source needs an identity collar of uniformly bounded size. -/
lemma card_sourceRegion_collar (n j : ℕ) : (collar n j (sourceRegion n j)).card≤72996 := by
  have h:=card_collar_le n j (sourceRegion n j)
  have hc:=card_sourceRegion_le n j
  omega

theorem sourceRegion_remote_stability {α : ℝ} (hα : 0<α) (j : ℕ)
    {β : ℝ} (hβ : regionalResponseBeta α j≤β) (n : ℕ)
    (ξ : NoiseConfig n j)
    (hξ : ∀i∈collar n j (sourceRegion n j),i∉sourceRegion n j→ξ i=1)
    {t : ℝ} (ht : |t|≤regionalResponseRadius α j) :
    β*(SU2WilsonAveragedStability.localHistoryCoercivity α/192)*
      SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t)≤
        frozenFreeEnergy n j β α (sourceRegion n j) ξ t :=
  frozenFreeEnergy_stability hα j hβ n _ (Finset.Subset.refl _)
    ((card_sourceRegion_le n j).trans (by norm_num)) ξ hξ ht

theorem uniform_sourceRegion_remote_stability {α : ℝ} (hα : 0<α) :
    ∃κ : ℝ,0<κ ∧ ∀j : ℕ,∃r : ℝ,0<r ∧ ∃B : ℝ,0<B ∧
      ∀β : ℝ,B≤β→∀n : ℕ,∀ξ : NoiseConfig n j,
      (∀i∈collar n j (sourceRegion n j),i∉sourceRegion n j→ξ i=1)→
      ∀t : ℝ,|t|≤r→
        β*κ*SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t)≤
          frozenFreeEnergy n j β α (sourceRegion n j) ξ t := by
  refine ⟨SU2WilsonAveragedStability.localHistoryCoercivity α/192,
    div_pos (SU2WilsonAveragedStability.localHistoryCoercivity_pos hα) (by norm_num),fun j=>?_⟩
  refine ⟨regionalResponseRadius α j,regionalResponseRadius_pos hα j,
    regionalResponseBeta α j,regionalResponseBeta_pos hα j,?_⟩
  intro β hβ n ξ hξ t ht
  exact sourceRegion_remote_stability hα j hβ n ξ hξ ht



theorem exists_positive_sourceResponse_remote {α : ℝ} (hα : 0<α) (j : ℕ) :
    ∃t : ℝ,0<t ∧ |t|≤regionalResponseRadius α j ∧
      ∀β : ℝ,regionalResponseBeta α j≤β→∀n : ℕ,∀ξ : NoiseConfig n j,
        (∀i∈collar n j (sourceRegion n j),i∉sourceRegion n j→ξ i=1)→
        0<SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (probeProfile n) t) ∧
          0<frozenFreeEnergy n j β α (sourceRegion n j) ξ t := by
  obtain ⟨t,ht,htR,hpos⟩:=exists_positive_sourceResponse hα j
  refine ⟨t,ht,htR,fun β hβ n ξ hξ=>⟨(hpos β hβ n).1,?_⟩⟩
  rw [frozenFreeEnergy_collar n j β α _ (Finset.Subset.refl _) ξ 1
    (by simpa only [Pi.one_apply] using hξ) t,frozenFreeEnergy_one]
  exact (hpos β hβ n).2



end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegionalResponse
