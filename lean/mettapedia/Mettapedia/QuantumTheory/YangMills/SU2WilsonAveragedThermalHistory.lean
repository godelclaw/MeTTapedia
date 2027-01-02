import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegional
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Full-Haar thermal bounds for actual averaged Wilson histories

For alpha>0 and finite depth j+1, choose
 C_alpha=512+9alpha/2, c_j=fixedNoiseRate(alpha,j)>0,
 B_j=normalizerThreshold(alpha,1,j).
These precede beta>=B_j, every volume and every flat retained field V.
The posterior is the unchanged actual normalized SU(2) Haar history law.
All path connectors, kernel denominators and generated interactions remain.

The complete classical history action H has
 beta E(H) <=16 N log(4 C_alpha/c_j)
in the exact independent rooted coordinates, where N counts all eliminated
group variables. A coupling-ratio estimate for the genuine one-link Haar
partition, already proved from its Ward identity, bounds the full
exponential moment. No chart or exterior smallness condition is imposed.

Every gauge-invariant continuous finest-field mark transports exactly
between this rooted posterior and the original physical-history posterior.
Thus the original finest Wilson action S has the same thermal mean bound
and a full-Haar extensive exponential tail. Since N <=(49/15) times the
number of finest sites, its expected action density is O(1/beta), with
explicit constants before volume and all flat retained backgrounds.
The displayed constant is bounded by an affine function of depth j.

The bound is an extensive thermal estimate, not a local covariance decay
or a depth-independent bound. It does not control arbitrary selected bad
sets, nonquiet interfaces, the signed comparison between retained fields,
curvature-relative free energy, weak-to-strong entrance or a continuum limit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset MeasureTheory Set
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalHistory
attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedClassical SU2WilsonAveragedBlock SU2WilsonAveragedLaplace
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedFixedRoot SU2WilsonAveragedEntropy
open SU2WilsonAveragedPressure SU2WilsonAveragedRegional SU2WilsonAveragedFiniteEnergy
open WilsonBlockElimination
open SU2WilsonAveragedRelativeEntropy

def fixedAction (n j : ℕ) (α : ℝ) (V : Field n) : C(NoiseConfig n j,ℝ):=
  (historyAction n j α).comp ⟨fun u=>(V,fixedRootMap n j V u),
    continuous_const.prodMk (continuous_fixedRootMap n V j)⟩

lemma fixedAction_nonneg {α : ℝ} (hα : 0≤α) (n j : ℕ) (V : Field n) (u : NoiseConfig n j) :
    0≤fixedAction n j α V u:=historyAction_nonneg n j hα _

lemma fixedAction_potential_lower {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n) (u : NoiseConfig n j) :
    fixedNoiseRate α j*noisePotential n j u≤fixedAction n j α V u := by
  have h:=fixed_noise_le_historyAction hα n j V u
  have hp : 0<fixedNoiseFactor α j*(curvatureAmplification α j+1):=by
    have hF:=fixedNoiseFactor_pos hα j
    have hR:=curvatureAmplification_pos hα j
    positivity
  change _≤fixedNoiseFactor α j*(curvatureAmplification α j+1)*fixedAction n j α V u at h
  unfold fixedNoiseRate
  exact (inv_mul_le_iff₀ hp).mpr h

lemma flat_partition_lower {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    oneLinkPartition (2*β*vacuumCoefficient α)^Fintype.card (NoiseIndex n j)≤
      ∫u : NoiseConfig n j,fixedWeight n j β α V u := by
  rw [←integral_noisePotential n j (2*β*vacuumCoefficient α)]
  apply integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by unfold noisePotential;fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by fun_prop))
  intro u
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul] using neg_le_neg (fixedCost_flat_potential_upper hα j hβ n V hV u)

def energyExp (n j : ℕ) (β α : ℝ) (V : Field n) : C(NoiseConfig n j,ℝ):=
  ⟨fun u=>Real.exp (β*fixedAction n j α V u/2),by fun_prop⟩

theorem energy_exponential_moment_le {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    (∫u,energyExp n j β α V u ∂fixedLaw n j β α V)≤
      ((4*vacuumCoefficient α/fixedNoiseRate α j)^8)^Fintype.card (NoiseIndex n j) := by
  obtain ⟨hb,hcost⟩:=historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ
  have hc:=fixedNoiseRate_pos hα j
  have hC : 0<vacuumCoefficient α:=by unfold vacuumCoefficient;positivity
  let a:=β*fixedNoiseRate α j/2
  let b:=2*β*vacuumCoefficient α
  have ha : 0<a:=by dsimp [a];positivity
  have hab : a≤b:=by
    have hc1:=fixedNoiseRate_le_one hα j
    have hC512 : 512≤vacuumCoefficient α:=by unfold vacuumCoefficient;linarith only [hα]
    dsimp [a,b]
    nlinarith
  have hn : (∫u : NoiseConfig n j,fixedWeight n j β α V u*energyExp n j β α V u)≤
      oneLinkPartition a^Fintype.card (NoiseIndex n j) := by
    rw [←integral_noisePotential n j a]
    apply integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by fun_prop))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by unfold noisePotential;fun_prop))
    intro u
    change Real.exp (-fixedCost n j β α V u)*Real.exp (β*fixedAction n j α V u/2)≤_
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlow:=(hcost n V (fixedRootMap n j V u)).1
    change β*fixedAction n j α V u≤fixedCost n j β α V u at hlow
    have hP:=mul_le_mul_of_nonneg_left (fixedAction_potential_lower hα n j V u) hb.le
    dsimp only [a]
    nlinarith only [hlow,hP]
  change (∫u,energyExp n j β α V u ∂normalizedLaw volume (fixedWeight n j β α V))≤_
  rw [integral_normalizedLaw volume _ (fixedWeight_pos n j β α V),expectation]
  have hz:=partition_pos volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V)
  have hd:=flat_partition_lower hα j hβ n V hV
  have hp:=Thermal.laplace_le_ratio_pow_mul ha hab
  have hpow:=pow_le_pow_left₀ (oneLinkPartition_pos a).le hp (Fintype.card (NoiseIndex n j))
  have hratio : b/a=4*vacuumCoefficient α/fixedNoiseRate α j := by
    dsimp only [a,b]
    field_simp [hb.ne',hc.ne'];ring
  calc
    _ ≤ oneLinkPartition a^Fintype.card (NoiseIndex n j)/(∫u : NoiseConfig n j,fixedWeight n j β α V u):=
      div_le_div_of_nonneg_right hn hz.le
    _ ≤ oneLinkPartition a^Fintype.card (NoiseIndex n j)/oneLinkPartition b^Fintype.card (NoiseIndex n j):=
      div_le_div_of_nonneg_left (pow_pos (oneLinkPartition_pos a) _).le
        (pow_pos (oneLinkPartition_pos b) _) hd
    _ ≤ ((b/a)^8)^Fintype.card (NoiseIndex n j):=by
      apply (div_le_iff₀ (pow_pos (oneLinkPartition_pos b) _)).mpr
      simpa only [mul_pow] using hpow
    _ = _:=by rw [hratio]

theorem fixedAction_mean_bound {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    β*(∫u,fixedAction n j α V u ∂fixedLaw n j β α V)≤
      16*(Fintype.card (NoiseIndex n j):ℝ)*Real.log (4*vacuumCoefficient α/fixedNoiseRate α j) := by
  have hi : Integrable (fun u=>β*fixedAction n j α V u/2) (fixedLaw n j β α V):=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hex : Integrable (fun u=>Real.exp (β*fixedAction n j α V u/2)) (fixedLaw n j β α V):=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hJ:=convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _=>Set.mem_univ _)) hi hex
  have hm:=hJ.trans (energy_exponential_moment_le hα j hβ n V hV)
  have hlog:=Real.log_le_log (Real.exp_pos _) hm
  rw [Real.log_exp,Real.log_pow,Real.log_pow,integral_div,integral_const_mul] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog]

/-- Gauge-invariant finest marks transport exactly from the rooted posterior
to the unchanged physical-history Haar posterior. -/
lemma integral_finest_mark (n j : ℕ) (β α : ℝ) (V : Field n)
    (F : C(Field (scaleIndex n (j+1)),ℝ))
    (hF : ∀ (g : Site 4 (scaleIndex n (j+1))→SU2) U,F (gaugeAct g U)=F U) :
    (∫u,F (finestField n j (fixedRootMap n j V u)) ∂fixedLaw n j β α V)=
      ∫h,F (finestField n j h) ∂historyLaw n j β α V := by
  let Fr : C(NoiseConfig n j,ℝ):=
    F.comp ⟨fun u=>finestField n j (fixedRootMap n j V u),
      (continuous_finestField n j).comp (continuous_fixedRootMap n V j)⟩
  let Fh : C(History n j,ℝ):=F.comp ⟨finestField n j,continuous_finestField n j⟩
  change (∫u,Fr u ∂normalizedLaw volume (fixedWeight n j β α V))=
    ∫h,Fh h ∂normalizedLaw (historyMeasure n j) (historyWeight n j β α V)
  rw [integral_normalizedLaw volume _ (fixedWeight_pos n j β α V),
    integral_normalizedLaw (historyMeasure n j) _ (historyWeight_pos n j β α V),expectation,expectation]
  rw [←relativeDensity_eq_fixedIntegral,integral_historyWeight]
  congr 1
  let W : C(Field (scaleIndex n (j+1)),ℝ):=
    ⟨fun U=>SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β U*F U,by fun_prop⟩
  have hW (g : Site 4 (scaleIndex n (j+1))→SU2) (U : Field (scaleIndex n (j+1))) :
      W (gaugeAct g U)=W U := by
    change SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β (gaugeAct g U)*F (gaugeAct g U)=_
    rw [hF]
    rw [show SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β (gaugeAct g U)=SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β U from
      SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g U]
    rfl
  have hr (u : NoiseConfig n j) : fixedWeight n j β α V u*Fr u=
      W (finestField n j (fixedRootMap n j V u))*
        historyKernel n (α*β) j (V,fixedRootMap n j V u)/
          (SU2WilsonAveragedKernel.rho (α*β) (1:ℍ) 1)^linkCount n j := by
    change Real.exp (-historyCost n j β α (V,fixedRootMap n j V u))*F _=_
    rw [exp_neg_historyCost]
    dsimp only [W,Fr,Fh,ContinuousMap.mul_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
    ring
  have hh (h : History n j) : historyWeight n j β α V h*Fh h=
      W (finestField n j h)*historyKernel n (α*β) j (V,h)/
        (SU2WilsonAveragedKernel.rho (α*β) (1:ℍ) 1)^linkCount n j := by
    change Real.exp (-historyCost n j β α (V,h))*F _=_
    rw [exp_neg_historyCost]
    dsimp only [W,Fr,Fh,ContinuousMap.mul_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
    ring
  simp_rw [hr,hh]
  rw [integral_div,integral_div,←chain_density_eq_fixedNoise n (α*β) j W hW,
    integral_historyKernel]

theorem finestAction_mean_bound {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    β*(∫h,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)
      ∂historyLaw n j β α V)≤
      16*(Fintype.card (NoiseIndex n j):ℝ)*Real.log (4*vacuumCoefficient α/fixedNoiseRate α j) := by
  rw [←integral_finest_mark n j β α V (SU2WilsonAssembly.ScaleTwo.totalAction _)
    (SU2WilsonAssembly.ScaleTwo.totalAction_gauge _)]
  have hb : 0<β:=(historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  apply le_trans (mul_le_mul_of_nonneg_left (integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (fixedAction n j α V).continuous)
    (fun u=>?_)) hb.le) (fixedAction_mean_bound hα j hβ n V hV)
  exact le_add_of_nonneg_right (mul_nonneg hα.le (historyPenalty_nonneg n j _))

lemma curvatureAmplification_exponential_bound {α : ℝ} (hα : 0<α) (j : ℕ) :
    curvatureAmplification α j≤(2+1/SU2WilsonAveragedStability.localHistoryCoercivity α)^j := by
  have hk:=SU2WilsonAveragedStability.localHistoryCoercivity_pos hα
  have hb : (1:ℝ)≤2+1/SU2WilsonAveragedStability.localHistoryCoercivity α:=by
    have hp:=one_div_pos.mpr hk
    linarith
  induction j with
  | zero=>simp [curvatureAmplification]
  | succ j ih=>
    have hp : (1:ℝ)≤(2+1/SU2WilsonAveragedStability.localHistoryCoercivity α)^j:=one_le_pow₀ hb
    have hm:=mul_le_mul_of_nonneg_left ih
      (show 0≤1+1/SU2WilsonAveragedStability.localHistoryCoercivity α by positivity)
    rw [curvatureAmplification,pow_succ]
    nlinarith only [hp,hm]

lemma thermal_log_ratio_depth_bound {α : ℝ} (hα : 0<α) (j : ℕ) :
    Real.log (4*vacuumCoefficient α/fixedNoiseRate α j)≤
      Real.log (16*vacuumCoefficient α*(65536+32/α))+
        (j:ℝ)*Real.log (17*(2+1/SU2WilsonAveragedStability.localHistoryCoercivity α)) := by
  have hc:=fixedNoiseRate_pos hα j
  have hC : 0<vacuumCoefficient α:=by unfold vacuumCoefficient;positivity
  have hk:=SU2WilsonAveragedStability.localHistoryCoercivity_pos hα
  let b:=2+1/SU2WilsonAveragedStability.localHistoryCoercivity α
  have hb : 1≤b:=by
    dsimp [b]
    have hp:=one_div_pos.mpr hk
    linarith
  have hpow : (1:ℝ)≤b^j:=one_le_pow₀ hb
  have hcurv:=curvatureAmplification_exponential_bound hα j
  have hsum : curvatureAmplification α j+1≤2*b^j:=by dsimp [b];nlinarith only [hpow,hcurv]
  have hmul:=mul_le_mul_of_nonneg_left hsum (fixedNoiseFactor_pos hα j).le
  have hden : fixedNoiseFactor α j*(curvatureAmplification α j+1)≤
      4*(65536+32/α)*(17*b)^j := by
    rw [fixedNoiseFactor] at hmul
    rw [fixedNoiseFactor,mul_pow]
    nlinarith only [hmul]
  have hratio : 4*vacuumCoefficient α/fixedNoiseRate α j≤
      (16*vacuumCoefficient α*(65536+32/α))*(17*b)^j := by
    calc
      _ = 4*vacuumCoefficient α*(fixedNoiseFactor α j*(curvatureAmplification α j+1)):=by
        simp only [fixedNoiseRate,div_eq_mul_inv,inv_inv]
      _ ≤ 4*vacuumCoefficient α*(4*(65536+32/α)*(17*b)^j):=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = _:=by ring
  have hlog:=Real.log_le_log (show 0<4*vacuumCoefficient α/fixedNoiseRate α j by positivity) hratio
  rw [Real.log_mul (by positivity : 16*vacuumCoefficient α*(65536+32/α)≠0)
    (by positivity : (17*b)^j≠0),Real.log_pow] at hlog
  exact hlog

theorem finestAction_exponential_moment_le {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    (∫h,Real.exp (β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)/2)
      ∂historyLaw n j β α V)≤
      ((4*vacuumCoefficient α/fixedNoiseRate α j)^8)^Fintype.card (NoiseIndex n j) := by
  let F : C(Field (scaleIndex n (j+1)),ℝ):=
    ⟨fun U=>Real.exp (β*SU2WilsonAssembly.ScaleTwo.totalAction _ U/2),by fun_prop⟩
  change (∫h,F (finestField n j h) ∂historyLaw n j β α V)≤_
  rw [←integral_finest_mark n j β α V F (by
    intro g U
    simp only [F,ContinuousMap.coe_mk,SU2WilsonAssembly.ScaleTwo.totalAction_gauge])]
  have hb : 0<β:=(historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ).1
  apply le_trans (integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by dsimp [F];fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (energyExp n j β α V).continuous)
    (fun u=>?_)) (energy_exponential_moment_le hα j hβ n V hV)
  apply Real.exp_le_exp.mpr
  have hs : SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
      (finestField n j (fixedRootMap n j V u))≤fixedAction n j α V u:=
    le_add_of_nonneg_right (mul_nonneg hα.le (historyPenalty_nonneg n j _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hb.le) (by norm_num)

/-- The full physical Haar law has an extensive thermal tail without an
exterior-field or global chart condition. -/
theorem finestAction_thermal_tail {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (r : ℝ) :
    (historyLaw n j β α V).real {h |
      16*(Fintype.card (NoiseIndex n j):ℝ)*Real.log (4*vacuumCoefficient α/fixedNoiseRate α j)+2*r≤
        β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)}≤Real.exp (-r) := by
  let K:=8*(Fintype.card (NoiseIndex n j):ℝ)*Real.log (4*vacuumCoefficient α/fixedNoiseRate α j)
  let F : History n j→ℝ:=fun h=>Real.exp
    (β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)/2)
  have hc:=fixedNoiseRate_pos hα j
  have hC : 0<vacuumCoefficient α:=by unfold vacuumCoefficient;positivity
  have hpow : ((4*vacuumCoefficient α/fixedNoiseRate α j)^8)^Fintype.card (NoiseIndex n j)=Real.exp K := by
    rw [←Real.exp_log (by positivity : 0<((4*vacuumCoefficient α/fixedNoiseRate α j)^8)^Fintype.card (NoiseIndex n j)),
      Real.log_pow,Real.log_pow]
    dsimp only [K]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hm:=finestAction_exponential_moment_le hα j hβ n V hV
  rw [hpow] at hm
  have hMarkov:=mul_meas_ge_le_integral_of_nonneg
    (μ:=historyLaw n j β α V) (f:=F)
    (Filter.Eventually.of_forall (fun _=>(Real.exp_pos _).le))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by dsimp [F];fun_prop)) (Real.exp (K+r))
  have he : {h | Real.exp (K+r)≤F h}={h |
      16*(Fintype.card (NoiseIndex n j):ℝ)*Real.log (4*vacuumCoefficient α/fixedNoiseRate α j)+2*r≤
        β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)} := by
    ext h
    simp only [Set.mem_ofPred_eq,F,Real.exp_le_exp]
    dsimp only [K]
    constructor <;> intro hh <;> linarith only [hh]
  rw [he] at hMarkov
  apply le_trans ((le_div_iff₀ (Real.exp_pos (K+r))).mpr (by
    simpa only [mul_comm] using hMarkov.trans hm))
  rw [←Real.exp_sub]
  have heq : K-(K+r)=-r:=by ring
  rw [heq]

lemma thermal_log_ratio_nonneg {α : ℝ} (hα : 0<α) (j : ℕ) :
    0≤Real.log (4*vacuumCoefficient α/fixedNoiseRate α j) := by
  have hc:=fixedNoiseRate_pos hα j
  have hc1:=fixedNoiseRate_le_one hα j
  have hC : 512≤vacuumCoefficient α:=by unfold vacuumCoefficient;linarith only [hα]
  apply Real.log_nonneg
  apply (le_div_iff₀ hc).mpr
  nlinarith only [hc1,hC]

lemma card_noise_le_finest_sites (n j : ℕ) :
    (Fintype.card (NoiseIndex n j):ℝ)≤
      (49/15:ℝ)*Fintype.card (Site 4 (scaleIndex n (j+1))) := by
  rw [card_noise,card_sites_scale,Nat.cast_mul,noiseMultiplicity_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hn : (0:ℝ)≤Fintype.card (Site 4 n):=by positivity
  nlinarith only [hn]

/-- The original Wilson-action density has a full-Haar thermal bound whose
constant precedes volume and every flat retained background. -/
theorem finestAction_density_bound {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    β*(∫h,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)
      ∂historyLaw n j β α V)≤
      (784/15:ℝ)*Fintype.card (Site 4 (scaleIndex n (j+1)))*
        Real.log (4*vacuumCoefficient α/fixedNoiseRate α j) := by
  have hm:=mul_le_mul_of_nonneg_right (card_noise_le_finest_sites n j) (thermal_log_ratio_nonneg hα j)
  have hh:=finestAction_mean_bound hα j hβ n V hV
  nlinarith only [hm,hh]

theorem finestAction_density_linear_depth {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    β*(∫h,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)
      ∂historyLaw n j β α V)≤
      (784/15:ℝ)*Fintype.card (Site 4 (scaleIndex n (j+1)))*
        (Real.log (16*vacuumCoefficient α*(65536+32/α))+
          (j:ℝ)*Real.log (17*(2+1/SU2WilsonAveragedStability.localHistoryCoercivity α))) := by
  exact (finestAction_density_bound hα j hβ n V hV).trans
    (mul_le_mul_of_nonneg_left (thermal_log_ratio_depth_bound hα j) (by positivity))

#print axioms energy_exponential_moment_le
#print axioms fixedAction_mean_bound
#print axioms integral_finest_mark
#print axioms finestAction_mean_bound
#print axioms thermal_log_ratio_depth_bound
#print axioms finestAction_exponential_moment_le
#print axioms finestAction_thermal_tail
#print axioms finestAction_density_linear_depth
end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalHistory
