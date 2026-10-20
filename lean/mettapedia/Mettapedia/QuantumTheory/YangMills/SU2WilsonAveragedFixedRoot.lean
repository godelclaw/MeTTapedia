import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarQuadratic

/-!
# Independent-level Haar coordinates for the actual averaged Wilson history

Each eliminated field uses its own rooted free variables about a fixed
canonical reference field. The implementing full-cell kernel and every
actual parent-child coupling are unchanged. Exact transport uses the shared
`integral_chain_rooted_step`, with a constant rooting reference at each level.

For positive alpha, `fixed_noise_le_historyAction` pays the complete noise
potential by `2 (65536+32/alpha) 17^j (R_j(alpha)+1) H_alpha`, before volume
and all fields, including zero path means. Its depth dependence is explicit.

At each fixed finite volume and depth, and every flat retained field, the
true joint Hessian in these independent coordinates has the actual Haar
Laplace prefactor. `fixedTangentPartition_eq` identifies its integral exactly
with the parent-relative tangent partition by uniqueness of the two proved
limits of the same normalized Haar integral. No linear Jacobian is supplied
as a hypothesis. The one-half Hessian normalization is retained.

The independent tangent is computed from the actual finest plaquette jets
and every parent-child mismatch, with one half multiplying the full sum.
The canonical references need not be constant Cartan backgrounds. Their
constant-frame identification is supplied separately by
`SU2WilsonAveragedHaarFrames`; the Fourier/matrix dictionary, determinant
sign and volume-uniform relative finite-temperature error remain separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedEntropy SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedNormalizer
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace

lemma rootedDistance_triangle_reference {n : ℕ} (P R : Field n) (U : Field (doubleIndex n)) :
    rootedDistance R U≤2*rootedDistance P U+16*(∑l : Link 4 n,potential (P l*(R l)⁻¹)) := by
  have hi (e : Link 4 (doubleIndex n)):=potential_mul_le
    (gaugeFix U e*(referenceLift P e)⁻¹) (referenceLift P e*(referenceLift R e)⁻¹)
  simp only [mul_assoc,inv_mul_cancel_left] at hi
  have hs:=sum_le_sum (fun e (_ : e∈(univ : Finset (Link 4 (doubleIndex n))))=>hi e)
  simp only [mul_add,sum_add_distrib,←mul_sum] at hs
  have he : (fun e=>referenceLift P e*(referenceLift R e)⁻¹)=referenceLift (P*R⁻¹):=by
    rw [referenceLift_mul,referenceLift_inv]
    rfl
  have hr : (∑e : Link 4 (doubleIndex n),potential (referenceLift P e*(referenceLift R e)⁻¹))=
      8*∑l : Link 4 n,potential (P l*(R l)⁻¹) := by
    rw [show (fun e : Link 4 (doubleIndex n)=>potential (referenceLift P e*(referenceLift R e)⁻¹))=
      (fun e=>potential (referenceLift (P*R⁻¹) e)) by rw [←he],sum_referenceLift _ _ ((potential_zero_iff 1).mpr rfl)]
    rfl
  change rootedDistance R U≤2*rootedDistance P U+2*(∑e : Link 4 (doubleIndex n),potential (referenceLift P e*(referenceLift R e)⁻¹)) at hs
  rw [hr] at hs
  nlinarith only [hs]

def referenceFamily (n : ℕ) (V : Field n) : (j : ℕ) → Field (scaleIndex n j)
  | 0=>V
  | j+1=>referenceLift (referenceFamily n V j)

def fixedRootMap (n : ℕ) : (j : ℕ) → Field n → NoiseConfig n j → History n j
  | 0,V,u=>rootedSection n V u
  | j+1,V,u=>(rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>u (.inr i)),
      fixedRootMap n j V (fun i=>u (.inl i)))

@[fun_prop] lemma continuous_fixedRootMap (n : ℕ) (V : Field n) : ∀j,Continuous (fixedRootMap n j V) := by
  intro j
  induction j with
  | zero=>exact continuous_rootedSection n V
  | succ j ih=>
    have hn : Continuous (fun u : NoiseConfig n (j+1)=>(fun i : RootIndex (scaleIndex n (j+1))=>u (.inr i))):=by fun_prop
    have ho : Continuous (fun u : NoiseConfig n (j+1)=>(fun i : NoiseIndex n j=>u (.inl i))):=by fun_prop
    exact ((continuous_rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1))).comp hn).prodMk (ih.comp ho)

lemma fullDistance_rootedSection (n : ℕ) (R : Field n) (u : RootConfig n) :
    (∑e : Link 4 (doubleIndex n),potential (rootedSection n R u e*(referenceLift R e)⁻¹))=
      ∑i : RootIndex n,potential (u i) := by
  have h:=rootedDistance_rootedSection n R u
  simpa only [rootedDistance,rootedSection,SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField] using h

lemma noisePotential_nonneg (n j : ℕ) (u : NoiseConfig n j) : 0≤noisePotential n j u :=
  sum_nonneg (fun _ _=>(potential_bounds _).1)

lemma fixed_finest_distance_le_noise (n : ℕ) : ∀j (V : Field n) (u : NoiseConfig n j),
    (∑e : Link 4 (scaleIndex n (j+1)),potential
      (finestField n j (fixedRootMap n j V u) e*(referenceFamily n V (j+1) e)⁻¹))≤noisePotential n j u := by
  intro j
  cases j with
  | zero=>intro V u;exact le_of_eq (fullDistance_rootedSection n V u)
  | succ j=>
    intro V u
    change (∑e : Link 4 (doubleIndex (scaleIndex n (j+1))),potential
      (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>u (.inr i)) e*
        (referenceLift (referenceFamily n V (j+1)) e)⁻¹))≤_
    rw [fullDistance_rootedSection,noisePotential_succ]
    exact le_add_of_nonneg_left (noisePotential_nonneg n j _)

def fixedNoiseFactor (α : ℝ) (j : ℕ) : ℝ:=2*(65536+32/α)*17^j

lemma fixedNoiseFactor_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<fixedNoiseFactor α j := by
  unfold fixedNoiseFactor
  positivity

lemma fixedNoiseFactor_succ (α : ℝ) (j : ℕ) : fixedNoiseFactor α (j+1)=17*fixedNoiseFactor α j := by
  unfold fixedNoiseFactor
  rw [pow_succ]
  ring

lemma fixedNoiseFactor_lower {α : ℝ} (hα : 0<α) (j : ℕ) : 2*(65536+32/α)≤fixedNoiseFactor α j := by
  have hp : (1:ℝ)≤17^j:=one_le_pow₀ (by norm_num)
  have h:=mul_le_mul_of_nonneg_left hp (show 0≤2*(65536+32/α) by positivity)
  simpa only [fixedNoiseFactor,mul_one] using h

/-- Only the coordinate reference changes; every actual intermediate action and soft mismatch remains. -/
theorem fixed_noise_le_steps {α : ℝ} (hα : 0<α) (n : ℕ) : ∀j (V : Field n) (u : NoiseConfig n j),
    noisePotential n j u≤fixedNoiseFactor α j*
      (historyCurvatureSum n j (fixedRootMap n j V u)+α*historyPenalty n j (V,fixedRootMap n j V u)) := by
  intro j
  induction j with
  | zero=>
    intro V u
    have h:=rootedDistance_le_action hα V (rootedSection n V u)
    rw [rootedDistance_rootedSection] at h
    have hH:=historyAction_nonneg n 0 hα.le (V,rootedSection n V u)
    change 0≤classicalAction α V (rootedSection n V u) at hH
    have hm:=mul_le_mul_of_nonneg_right (fixedNoiseFactor_lower hα 0) hH
    have hC : 0≤(65536+32/α)*classicalAction α V (rootedSection n V u):=by
      exact mul_nonneg (by positivity) hH
    change (∑i : RootIndex n,potential (u i))≤fixedNoiseFactor α 0*classicalAction α V (rootedSection n V u)
    nlinarith only [h,hm,hC]
  | succ j ih=>
    intro V u
    let h:=fixedRootMap n j V (fun i=>u (.inl i))
    let P:=finestField n j h
    let R:=referenceFamily n V (j+1)
    let U:=rootedSection (scaleIndex n (j+1)) R (fun i=>u (.inr i))
    have ht:=rootedDistance_triangle_reference P R U
    rw [rootedDistance_rootedSection] at ht
    have hd:=rootedDistance_le_action hα P U
    have hp:=fixed_finest_distance_le_noise n j V (fun i=>u (.inl i))
    have hi:=ih V (fun i=>u (.inl i))
    have hz : (∑i : RootIndex (scaleIndex n (j+1)),potential (u (.inr i)))≤
        2*(65536+32/α)*classicalAction α P U+16*noisePotential n j (fun i=>u (.inl i)):=by
      change (∑e : Link 4 (scaleIndex n (j+1)),potential (P e*(R e)⁻¹))≤_ at hp
      nlinarith only [ht,hd,hp]
    have hHa : 0≤classicalAction α P U:=by
      exact add_nonneg (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _) (mul_nonneg hα.le (softPenalty_nonneg _ _))
    have hk:=mul_le_mul_of_nonneg_right (fixedNoiseFactor_lower hα (j+1)) hHa
    have hi17:=mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤17)
    rw [noisePotential_succ]
    change _≤fixedNoiseFactor α (j+1)*
      ((SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) U+historyCurvatureSum n j h)+
        α*(softPenalty P U+historyPenalty n j (V,h)))
    change _≤fixedNoiseFactor α j*(historyCurvatureSum n j h+α*historyPenalty n j (V,h)) at hi
    change 17*noisePotential n j (fun i=>u (.inl i))≤
      17*(fixedNoiseFactor α j*(historyCurvatureSum n j h+α*historyPenalty n j (V,h))) at hi17
    have hi17' : 17*noisePotential n j (fun i=>u (.inl i))≤
        fixedNoiseFactor α (j+1)*(historyCurvatureSum n j h+α*historyPenalty n j (V,h)):=by
      calc
        _≤17*(fixedNoiseFactor α j*(historyCurvatureSum n j h+α*historyPenalty n j (V,h))) := hi17
        _=_ := by rw [fixedNoiseFactor_succ];ring
    have he : classicalAction α P U=SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) U+α*softPenalty P U:=rfl
    rw [he] at hz hk
    nlinarith only [hz,hi17',hk]


/-- The same complete chain in independent levelwise coordinates about a fixed reference history. -/
theorem chain_density_eq_fixedNoise (n : ℕ) (s : ℝ) : ∀j
    (W : C(Field (scaleIndex n (j+1)),ℝ))
    (_hW : ∀ (g : Site 4 (scaleIndex n (j+1)) → SU2) U,W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (V : Field n),
    SU2WilsonAveragedChain.density n s (j+1) W V=
      ∫u : NoiseConfig n j,W (finestField n j (fixedRootMap n j V u))*
        historyKernel n s j (V,fixedRootMap n j V u) := by
  intro j
  induction j with
  | zero=>
    intro W hW V
    exact coarseDensity_eq_noise_reference n s W hW V V
  | succ j ih=>
    intro W hW V
    let H : C(NoiseConfig n j,History n j):=⟨fixedRootMap n j V,continuous_fixedRootMap n V j⟩
    let R : C(NoiseConfig n j,Field (scaleIndex n (j+1))):=
      ContinuousMap.const _ (referenceFamily n V (j+1))
    change SU2WilsonAveragedChain.density n s (j+1) (coarseDensity (scaleIndex n (j+1)) s W) V=_
    rw [ih _ (SU2WilsonAveragedGauge.coarseDensity_gauge _ _ W hW)]
    exact integral_chain_rooted_step n j s W hW V H R

def fixedCost (n j : ℕ) (β α : ℝ) (V : Field n) : C(NoiseConfig n j,ℝ):=
  (historyCost n j β α).comp ⟨fun u=>(V,fixedRootMap n j V u),
    continuous_const.prodMk (continuous_fixedRootMap n V j)⟩

def fixedWeight (n j : ℕ) (β α : ℝ) (V : Field n) : C(NoiseConfig n j,ℝ):=
  ⟨fun u=>Real.exp (-fixedCost n j β α V u),by fun_prop⟩

lemma relativeDensity_eq_fixedIntegral (n j : ℕ) (β α : ℝ) (V : Field n) :
    relativeDensity n j β α V=∫u : NoiseConfig n j,fixedWeight n j β α V u := by
  unfold relativeDensity
  simp only [ContinuousMap.coe_mk]
  rw [chain_density_eq_fixedNoise n (α*β) j (wilsonDensity (scaleIndex n j) β)
    (fun g U=>SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g U)]
  rw [←integral_div]
  apply integral_congr_ae
  filter_upwards [] with u
  exact (exp_neg_historyCost n j β α V (fixedRootMap n j V u)).symm

/-- Explicit depth dependence; the entire true action and every actual center are included. -/
theorem fixed_noise_le_historyAction {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n) (u : NoiseConfig n j) :
    noisePotential n j u≤(fixedNoiseFactor α j*(curvatureAmplification α j+1))*
      historyAction n j α (V,fixedRootMap n j V u) := by
  let h:=fixedRootMap n j V u
  have hc:=historyCurvatureSum_le_historyAction hα n j (V,h)
  have hp : α*historyPenalty n j (V,h)≤historyAction n j α (V,h):=by
    unfold historyAction
    exact le_add_of_nonneg_left (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _)
  have hs:=fixed_noise_le_steps hα n j V u
  change _≤fixedNoiseFactor α j*(historyCurvatureSum n j h+α*historyPenalty n j (V,h)) at hs
  have hm:=mul_le_mul_of_nonneg_left (add_le_add hc hp) (fixedNoiseFactor_pos hα j).le
  nlinarith only [hs,hm]

def fixedNoiseRate (α : ℝ) (j : ℕ) : ℝ:=(fixedNoiseFactor α j*(curvatureAmplification α j+1))⁻¹
lemma fixedNoiseRate_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<fixedNoiseRate α j := by
  have hF:=fixedNoiseFactor_pos hα j
  have hR:=curvatureAmplification_pos hα j
  unfold fixedNoiseRate
  positivity

theorem fixedWeight_potential_bound {α β : ℝ} (hα : 0<α) (hβ : 0<β)
    (n j : ℕ) (V : Field n) (u : NoiseConfig n j) :
    ‖fixedWeight n j β α V u‖≤Real.exp (-β*fixedNoiseRate α j*SU2HaarLaplace.coordinatePotential u) := by
  have hC : 0<fixedNoiseFactor α j*(curvatureAmplification α j+1):=by
    have hF:=fixedNoiseFactor_pos hα j
    have hR:=curvatureAmplification_pos hα j
    positivity
  have hd : noisePotential n j u/(fixedNoiseFactor α j*(curvatureAmplification α j+1))≤
      historyAction n j α (V,fixedRootMap n j V u):=
    (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using fixed_noise_le_historyAction hα n j V u)
  have hp:=mul_le_mul_of_nonneg_left hd hβ.le
  have hj:=(historyCost_bounds n hβ.le hα.le j V (fixedRootMap n j V u)).1
  simp only [fixedWeight,fixedCost,ContinuousMap.coe_mk,ContinuousMap.comp_apply,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  change -historyCost n j β α (V,fixedRootMap n j V u)≤_
  have he : β*(noisePotential n j u/(fixedNoiseFactor α j*(curvatureAmplification α j+1)))=
      β*fixedNoiseRate α j*SU2HaarLaplace.coordinatePotential u := by
    unfold fixedNoiseRate noisePotential SU2HaarLaplace.coordinatePotential
    ring
  rw [he] at hp
  nlinarith only [hp,hj]


lemma referenceFamily_eq_finest_one (n : ℕ) : ∀j (V : Field n),
    referenceFamily n V (j+1)=finestField n j (historyRootMap n j V 1) := by
  intro j
  induction j with
  | zero=>intro V;exact (rootedSection_one n V).symm
  | succ j ih=>
    intro V
    change referenceLift (referenceFamily n V (j+1))=
      rootedSection (scaleIndex n (j+1)) (finestField n j (historyRootMap n j V 1)) 1
    rw [rootedSection_one,ih]

lemma fixedRootMap_one (n : ℕ) : ∀j (V : Field n),fixedRootMap n j V 1=historyRootMap n j V 1 := by
  intro j
  induction j with
  | zero=>intro V;rfl
  | succ j ih=>
    intro V
    change (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1)) 1,fixedRootMap n j V 1)=
      (rootedSection (scaleIndex n (j+1)) (finestField n j (historyRootMap n j V 1)) 1,historyRootMap n j V 1)
    rw [referenceFamily_eq_finest_one,ih]

def fixedChart (n j : ℕ) (V : Field n) (A : HistoryTangent n j) : History n j:=
  fixedRootMap n j V (fun i=>expChart (A i))

lemma fixedChart_zero (n j : ℕ) (V : Field n) : fixedChart n j V 0=historyRootMap n j V 1 := by
  unfold fixedChart
  have h : (fun i=>expChart ((0:HistoryTangent n j) i))=(1:NoiseConfig n j):=by
    funext i
    simp only [Pi.zero_apply,expChart_zero,Pi.one_apply]
  rw [h,fixedRootMap_one]

@[fun_prop] lemma continuous_fixedChart (n j : ℕ) (V : Field n) : Continuous (fixedChart n j V) := by
  exact (continuous_fixedRootMap n V j).comp
    (continuous_pi (fun i=>continuous_expChart.comp (continuous_apply i)))

lemma contDiff_finest_fixedChart (n : ℕ) : ∀j (V : Field n) (e : Link 4 (scaleIndex n (j+1))),
    ContDiff ℝ ω (fun A : HistoryTangent n j=>quaternion (finestField n j (fixedChart n j V A) e)) := by
  intro j
  cases j with
  | zero=>intro V e;exact contDiff_quaternion_rootedChart n V e
  | succ j=>
    intro V e
    have hp : ContDiff ℝ ω (fun A : HistoryTangent n (j+1)=>(fun i : RootIndex (scaleIndex n (j+1))=>A (.inr i))):=by fun_prop
    change ContDiff ℝ ω (fun A : HistoryTangent n (j+1)=>
      quaternion (rootedChart (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>A (.inr i)) e))
    have h:=(contDiff_quaternion_rootedChart (scaleIndex n (j+1)) (referenceFamily n V (j+1)) e).comp hp
    simpa only [Function.comp_def] using h

lemma contDiff_mean_fixedChart (n : ℕ) : ∀j (V : Field n) (l : Link 4 (scaleIndex n j)),
    ContDiff ℝ ω (fun A : HistoryTangent n j=>mean (finestField n j (fixedChart n j V A)) l) := by
  intro j
  cases j with
  | zero=>intro V l;exact contDiff_mean_rootedChart n V l
  | succ j=>
    intro V l
    have hp : ContDiff ℝ ω (fun A : HistoryTangent n (j+1)=>(fun i : RootIndex (scaleIndex n (j+1))=>A (.inr i))):=by fun_prop
    change ContDiff ℝ ω (fun A : HistoryTangent n (j+1)=>
      mean (rootedChart (scaleIndex n (j+1)) (referenceFamily n V (j+1)) (fun i=>A (.inr i))) l)
    have h:=(contDiff_mean_rootedChart (scaleIndex n (j+1)) (referenceFamily n V (j+1)) l).comp hp
    simpa only [Function.comp_def] using h

lemma norm_mean_fixedChart_zero (n j : ℕ) (V : Field n) (l : Link 4 (scaleIndex n j)) :
    ‖mean (finestField n j (fixedChart n j V 0)) l‖=1 := by
  rw [fixedChart_zero,←referenceFamily_eq_finest_one]
  change ‖mean (referenceLift (referenceFamily n V j)) l‖=1
  rw [mean_referenceLift,norm_quaternion]

lemma contDiffAt_historyPenalty_fixedChart (n : ℕ) : ∀j (V : Field n),
    ContDiffAt ℝ ω (fun A : HistoryTangent n j=>historyPenalty n j (V,fixedChart n j V A)) 0 := by
  intro j
  induction j with
  | zero=>intro V;exact contDiffAt_historyPenalty_chart n 0 V
  | succ j ih=>
    intro V
    let P (A : HistoryTangent n (j+1)):=finestField n j (fixedChart n j V (fun i=>A (.inl i)))
    let U (A : HistoryTangent n (j+1)):=finestField n (j+1) (fixedChart n (j+1) V A)
    have hp : ContDiff ℝ ω (fun A : HistoryTangent n (j+1)=>(fun i : NoiseIndex n j=>A (.inl i))):=by fun_prop
    have hP (l : Link 4 (scaleIndex n (j+1))) : ContDiff ℝ ω (fun A=>quaternion (P A l)):=
      (contDiff_finest_fixedChart n j V l).comp hp
    have hM (l : Link 4 (scaleIndex n (j+1))) : ContDiff ℝ ω (fun A=>mean (U A) l):=contDiff_mean_fixedChart n (j+1) V l
    have hz (l : Link 4 (scaleIndex n (j+1))) : mean (U 0) l≠0:=by
      exact norm_ne_zero_iff.mp (by rw [show ‖mean (U 0) l‖=1 from norm_mean_fixedChart_zero n (j+1) V l];norm_num)
    have hnew : ContDiffAt ℝ ω (fun A=>softPenalty (P A) (U A)) 0:=by
      unfold softPenalty pairing
      apply ContDiffAt.sum
      intro l _
      exact ((hM l).contDiffAt.norm ℝ (hz l)).sub (((hP l).inner ℝ (hM l)).contDiffAt)
    have hprev:=(ih V).comp (0:HistoryTangent n (j+1)) hp.contDiffAt
    exact hnew.add hprev

def fixedChartAction (n j : ℕ) (α : ℝ) (V : Field n) (A : HistoryTangent n j) : ℝ:=
  historyAction n j α (V,fixedChart n j V A)

lemma contDiffAt_fixedChartAction (n j : ℕ) (α : ℝ) (V : Field n) :
    ContDiffAt ℝ ω (fixedChartAction n j α V) 0 := by
  exact (contDiff_action_components (fun A=>finestField n j (fixedChart n j V A))
    (contDiff_finest_fixedChart n j V)).contDiffAt.add
      (contDiffAt_const.mul (contDiffAt_historyPenalty_fixedChart n j V))

lemma fixedChartAction_zero (n j : ℕ) (α : ℝ) (V : Field n) :
    fixedChartAction n j α V 0=(4:ℝ)^(j+1)*SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  unfold fixedChartAction
  rw [fixedChart_zero,historyAction_one]


def fixedTangentAction (n j : ℕ) (α : ℝ) (V : Field n) (A : HistoryTangent n j) : ℝ:=
  deriv (deriv (fun t : ℝ=>fixedChartAction n j α V (t • A))) 0/2

lemma fixedTangentAction_eq_hessian (n j : ℕ) (α : ℝ) (V : Field n) (A : HistoryTangent n j) :
    fixedTangentAction n j α V A=(1/2:ℝ)*(iteratedFDeriv ℝ 2 (fixedChartAction n j α V) 0) (fun _ : Fin 2=>A) := by
  unfold fixedTangentAction
  rw [SU2HaarLaplace.deriv2_ray_eq_hessian
    ((contDiffAt_fixedChartAction n j α V).of_le (by simp)) A]
  ring

lemma tendsto_fixedClassical_tangent {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    Tendsto (fun t : ℝ=>(t^2)⁻¹*fixedChartAction n j α V (t • A)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (fixedTangentAction n j α V A)) := by
  have hf : ContDiffAt ℝ 2 (fixedChartAction n j α V) (0:HistoryTangent n j):=
    (contDiffAt_fixedChartAction n j α V).of_le (by simp)
  have hg : ContDiffAt ℝ 2 (fun t : ℝ=>t • A) 0:=by fun_prop
  have hf' : ContDiffAt ℝ 2 (fixedChartAction n j α V) ((fun t : ℝ=>t • A) 0):=by
    simpa only [zero_smul] using hf
  have hc:=hf'.comp 0 hg
  have h0 : fixedChartAction n j α V 0=0:=by rw [fixedChartAction_zero,hV,mul_zero]
  have hmin : IsLocalMin (fun t : ℝ=>fixedChartAction n j α V (t • A)) 0 := by
    change ∀ᶠt : ℝ in 𝓝 (0:ℝ),fixedChartAction n j α V ((0:ℝ) • A)≤fixedChartAction n j α V (t • A)
    filter_upwards [] with t
    rw [zero_smul,h0]
    exact historyAction_nonneg n j hα.le _
  exact SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hc
    (by simpa only [zero_smul] using h0) hmin.deriv_eq_zero

lemma tendsto_fixedNormalizer_tangent {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    Tendsto (fun t : ℝ=>fixedCost n j ((t^2)⁻¹) α V (fun i=>expChart (t • A i))-
      (t^2)⁻¹*fixedChartAction n j α V (t • A)) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (0:ℝ)) := by
  have hs : Tendsto (fun t : ℝ=>t • A) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (0:HistoryTangent n j)):=by
    simpa only [zero_smul,id_eq] using
      ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0:ℝ)) (𝓝 0)).smul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ=>A) (𝓝 0) (𝓝 A))).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ=>historyCurvatureSum n j (fixedChart n j V (t • A)))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (0:ℝ)) := by
    have h:=((continuous_historyCurvatureSum n j).comp (continuous_fixedChart n j V)).continuousAt.tendsto.comp hs
    simpa only [fixedChart_zero,historyCurvatureSum_one_zero n j V hV,Function.comp_def] using h
  have he : ∀ᶠt : ℝ in 𝓝[Ioi (0:ℝ)] 0,
      0≤fixedCost n j ((t^2)⁻¹) α V (fun i=>expChart (t • A i))-
        (t^2)⁻¹*fixedChartAction n j α V (t • A) ∧
      fixedCost n j ((t^2)⁻¹) α V (fun i=>expChart (t • A i))-
        (t^2)⁻¹*fixedChartAction n j α V (t • A)≤16384*historyCurvatureSum n j (fixedChart n j V (t • A)) := by
    filter_upwards [hc.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2048))] with t ht
    exact historyCost_error n (mul_nonneg hα (inv_nonneg.mpr (sq_nonneg t))) j V
      (fixedChart n j V (t • A)) (wellCentered_of_historyCurvatureSum_le n j _ ht.le)
  exact squeeze_zero' (he.mono (fun _ h=>h.1)) (he.mono (fun _ h=>h.2))
    (by simpa only [mul_zero] using hc.const_mul 16384)

lemma tendsto_fixedCost_tangent {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    Tendsto (fun t : ℝ=>fixedCost n j ((t^2)⁻¹) α V (fun i=>expChart (t • A i)))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (fixedTangentAction n j α V A)) := by
  have h:=(tendsto_fixedClassical_tangent hα n j V hV A).add (tendsto_fixedNormalizer_tangent hα.le n j V hV A)
  simpa only [add_zero,add_sub_cancel] using h

def fixedTangentPartition (n j : ℕ) (α : ℝ) (V : Field n) : ℝ:=
  ∫A : HistoryTangent n j,Real.exp (-fixedTangentAction n j α V A)

/-- The independent-level coordinates integrate the exact same normalized kernels. -/
theorem tendsto_relativeDensity_fixed_flat_scaled {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    Tendsto (fun t : ℝ=>(t^Module.finrank ℝ (HistoryTangent n j))⁻¹*relativeDensity n j ((t^2)⁻¹) α V)
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (productJacobian (0:HistoryTangent n j)*fixedTangentPartition n j α V)) := by
  have h:=SU2HaarLaplace.tendsto_scaled_integral (fun β=>fixedWeight n j β α V)
    (fixedNoiseRate_pos hα j) (fun β hβ u=>fixedWeight_potential_bound hα hβ n j V u)
    (fixedTangentAction n j α V) (fun A=>(tendsto_fixedCost_tangent hα n j V hV A).neg.rexp)
  simpa only [relativeDensity_eq_fixedIntegral,fixedTangentPartition] using h

/-- Exact Gaussian partition identification via two proved Haar limits, without a supplied Jacobian. -/
theorem fixedTangentPartition_eq {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    fixedTangentPartition n j α V=historyTangentPartition n j α V := by
  have hJ : 0<productJacobian (0:HistoryTangent n j):=productJacobian_pos (by
    intro i _
    simpa only [Pi.zero_apply,Metric.mem_ball,dist_self] using Real.pi_pos)
  have he:=tendsto_nhds_unique (tendsto_relativeDensity_fixed_flat_scaled hα n j V hV)
    (tendsto_relativeDensity_history_flat_scaled hα n j V hV)
  exact mul_left_cancel₀ hJ.ne' he

lemma fixedTangentPartition_pos {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    0<fixedTangentPartition n j α V := by
  rw [fixedTangentPartition_eq hα n j V hV]
  exact historyTangentPartition_pos hα n j V hV

/-- The independent-level quadratic form has exactly the actual flat entropy ratio. -/
theorem tendsto_generatedFreeEnergy_fixed_flat {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    Tendsto (fun t : ℝ=>generatedFreeEnergy n j ((t^2)⁻¹) α V)
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (-Real.log (fixedTangentPartition n j α V/fixedTangentPartition n j α 1))) := by
  rw [fixedTangentPartition_eq hα n j V hV,
    fixedTangentPartition_eq hα n j (1:Field n) (SU2WilsonAveragedLimit.action_one n)]
  exact tendsto_generatedFreeEnergy_history_flat hα n j V hV

def fixedRay (n j : ℕ) (V : Field n) (A : HistoryTangent n j) (t : ℝ) : History n j:=
  fixedChart n j V (t • A)

lemma contDiff_finest_fixedRay (n j : ℕ) (V : Field n) (A : HistoryTangent n j)
    (e : Link 4 (scaleIndex n (j+1))) :
    ContDiff ℝ 2 (fun t=>quaternion (finestField n j (fixedRay n j V A t) e)) := by
  exact ((contDiff_finest_fixedChart n j V e).comp (show ContDiff ℝ ω (fun t : ℝ=>t • A) by fun_prop)).of_le (by simp)

lemma aligned_fixedRay (n : ℕ) : ∀j (V : Field n) (A : HistoryTangent n j),
    AlignedHistoryCurve n j (fun _=>V) (fixedRay n j V A) := by
  intro j
  induction j with
  | zero=>
    intro V A
    refine ⟨contDiff_finest_fixedRay n 0 V A,?_⟩
    intro l ε
    change path (rootedChart n V ((0:ℝ) • A)) l ε=V l
    rw [zero_smul,rootedChart_zero,path_referenceLift]
  | succ j ih=>
    intro V A
    let Ao : HistoryTangent n j:=fun i=>A (.inl i)
    refine ⟨contDiff_finest_fixedRay n (j+1) V A,?_,ih V Ao⟩
    intro l ε
    change path (finestField n (j+1) (fixedChart n (j+1) V ((0:ℝ) • A))) l ε=
      finestField n j (fixedChart n j V ((0:ℝ) • Ao)) l
    rw [zero_smul,zero_smul,fixedChart_zero,fixedChart_zero,
      ←referenceFamily_eq_finest_one,←referenceFamily_eq_finest_one]
    exact path_referenceLift (referenceFamily n V (j+1)) l ε

/-- The independent-level tangent is computed from actual ordered-path jets, with the entire factor one half. -/
theorem fixedTangentAction_eq_firstJets {n j : ℕ} (α : ℝ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    fixedTangentAction n j α V A=(1/2:ℝ)*
      (historyWilsonJet n j (fixedRay n j V A)+α*historyPenaltyJet n j (fun _=>V) (fixedRay n j V A)) := by
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
      (finestField n j (fixedRay n j V A 0))=0:=by
    simp only [fixedRay,zero_smul,fixedChart_zero,finest_action_one,hV,mul_zero]
  have h:=historyAction_hessian_of_alignedCurve α (fun _=>V) (fixedRay n j V A)
    (fun _=>contDiff_const) (aligned_fixedRay n j V A) hflat
  unfold fixedTangentAction
  change deriv (deriv (fun t=>historyAction n j α (V,fixedRay n j V A t))) 0/2=_
  rw [h.deriv]
  ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFixedRoot
