import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCartanJets
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStein
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse
import Mathlib.Analysis.Calculus.DerivativeTest
/-!
# Relative source moments and susceptibility of averaged Wilson histories

The posterior is the normalized actual history weight on its original
product Haar space. At the same physical history, the older factors cancel
between retained fields. The bottom kernel normalizers also cancel from
the source difference. Every actual normalizer and generated interaction
stays in the posterior.
The exact exponential moment is the generated-density ratio. Free-energy
lower bounds are therefore equivalent to upper bounds on this moment.

For a real link profile a, the retained curve is exp(i t a) in a fixed
Cartan subgroup, while all integrated fields remain unrestricted SU(2).
The complete finite-temperature second derivative is the direct contact
minus the score covariance. Pure gauge profiles have exact Ward
cancellation. Adding a gradient preserves the complete response, so the
susceptibility descends to the gauge quotient.

The Wilson action along this curve has second derivative sum(curl(a)^2),
with the usual one-half coefficient in its quadratic Taylor term. Any
local curvature-relative free-energy lower bound must therefore dominate
this Maxwell form by the actual signed susceptibility. A negative
susceptibility would produce negative free energies arbitrarily near the
identity. No negative example, positive susceptibility bound, uniform
coupling threshold or nonlinear stability barrier is proved here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedKernel SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedCartanJets
open WilsonBlockElimination WilsonBoundaryResponse SU2WilsonAveragedStein
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory
attribute [local fun_prop] Quaternion.continuous_re Quaternion.continuous_imI
local instance history_nonempty (n j : ℕ) : Nonempty (History n j):=
  nonempty_of_isProbabilityMeasure (historyMeasure n j)

/-- The coarsest eliminated field, adjacent to the retained lattice. -/
def coarsestField (n : ℕ) : (j : ℕ) → History n j → Field (doubleIndex n)
  | 0,h => h
  | j+1,h => coarsestField n j h.2

@[fun_prop] lemma continuous_coarsestField (n : ℕ) : ∀ j,Continuous (coarsestField n j) := by
  intro j
  induction j with
  | zero => exact continuous_id
  | succ j ih => exact ih.comp continuous_snd

/-- The actual complete history density, with its existing aligned scalar normalization. -/
def historyWeight (n j : ℕ) (β α : ℝ) (V : Field n) : C(History n j,ℝ):=
  ⟨fun h => Real.exp (-historyCost n j β α (V,h)),by fun_prop⟩

lemma historyWeight_pos (n j : ℕ) (β α : ℝ) (V : Field n) (h : History n j) :
    0<historyWeight n j β α V h:=Real.exp_pos _

lemma integral_historyWeight (n j : ℕ) (β α : ℝ) (V : Field n) :
    (∫h,historyWeight n j β α V h ∂historyMeasure n j)=relativeDensity n j β α V:=
  integral_exp_neg_historyCost n j β α V

/-- The retained-field source difference at a fixed physical history. -/
def retainedSource (n j : ℕ) (β α : ℝ) (V W : Field n) : C(History n j,ℝ):=
  ⟨fun h => α*β*∑l : Link 4 n,
    (pairing (V l) (mean (coarsestField n j h) l)-pairing (W l) (mean (coarsestField n j h) l)),by fun_prop⟩

lemma log_rho_difference (s : ℝ) (q : ℍ) (v w : SU2) :
    Real.log (rho s q v)-Real.log (rho s q w)=s*(pairing v q-pairing w q) := by
  rw [rho,rho,Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne',
    Real.log_div (weight_pos s q w).ne' (Z_pos s q).ne']
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp]
  ring

lemma jointCost_difference (n : ℕ) (β α : ℝ) (V W : Field n) (U : Field (doubleIndex n)) :
    jointCost β α V U-jointCost β α W U=
      -(α*β*∑l : Link 4 n,(pairing (V l) (mean U l)-pairing (W l) (mean U l))) := by
  unfold jointCost
  rw [add_sub_add_left_eq_sub,←sum_sub_distrib]
  simp only [relativeKernelCost]
  have he (l : Link 4 n) :
      (-Real.log (rho (α*β) (mean U l) (V l))+Real.log (rho (α*β) 1 1))-
        (-Real.log (rho (α*β) (mean U l) (W l))+Real.log (rho (α*β) 1 1))=
      -(α*β*(pairing (V l) (mean U l)-pairing (W l) (mean U l))) := by
    have h:=log_rho_difference (α*β) (mean U l) (V l) (W l)
    linarith only [h]
  simp_rw [he]
  rw [sum_neg_distrib,←mul_sum]

/-- All older kernels and the bottom normalizers cancel from this difference,
without being removed from either original history weight. -/
lemma historyCost_difference (n : ℕ) (β α : ℝ) : ∀j (V W : Field n) (h : History n j),
    historyCost n j β α (V,h)-historyCost n j β α (W,h)=-retainedSource n j β α V W h := by
  intro j
  induction j with
  | zero =>
    intro V W h
    rw [historyCost_zero,historyCost_zero]
    exact jointCost_difference n β α V W h
  | succ j ih =>
    intro V W h
    rw [historyCost_succ,historyCost_succ]
    have hi:=ih V W h.2
    change _=-(retainedSource n j β α V W h.2)
    linarith only [hi]

lemma historyWeight_source (n j : ℕ) (β α : ℝ) (V W : Field n) (h : History n j) :
    historyWeight n j β α V h=historyWeight n j β α W h*Real.exp (retainedSource n j β α V W h) := by
  change Real.exp (-historyCost n j β α (V,h))=
    Real.exp (-historyCost n j β α (W,h))*Real.exp (retainedSource n j β α V W h)
  rw [←Real.exp_add]
  congr 1
  have h:=historyCost_difference n β α j V W h
  linarith only [h]

def sourceMark (n j : ℕ) (β α : ℝ) (V W : Field n) : C(History n j,ℝ):=
  ⟨fun h=>Real.exp (retainedSource n j β α V W h),by fun_prop⟩

lemma expectation_source (n j : ℕ) (β α : ℝ) (V W : Field n) :
    expectation (historyMeasure n j) (historyWeight n j β α W) (sourceMark n j β α V W)=
      relativeDensity n j β α V/relativeDensity n j β α W := by
  unfold expectation
  rw [integral_historyWeight]
  congr 1
  rw [←integral_historyWeight n j β α V]
  apply integral_congr_ae
  filter_upwards [] with h
  exact (historyWeight_source n j β α V W h).symm

/-- The unchanged complete Haar coordinate law carries the original retained source. -/
lemma coordinate_source_integral (n j : ℕ) (β α : ℝ) (V R : Field n) :
    (∫A in logDomain (NoiseIndex n j),historyCoordinateWeight n j β α R A*
      Real.exp (retainedSource n j β α V R (historyChart n j R A)))=relativeDensity n j β α V := by
  rw [relativeDensity_eq_referenceCoordinateIntegral n j β α V R]
  apply integral_congr_ae
  filter_upwards [] with A
  have h:=historyWeight_source n j β α V R (historyChart n j R A)
  change Real.exp (-historyCost n j β α (V,historyChart n j R A))=
    Real.exp (-historyCost n j β α (R,historyChart n j R A))*Real.exp (retainedSource n j β α V R (historyChart n j R A)) at h
  dsimp only [historyCoordinateWeight]
  rw [h]
  ring

lemma coordinate_source_moment (n j : ℕ) (β α : ℝ) (V R : Field n) :
    (∫A in logDomain (NoiseIndex n j),historyCoordinateWeight n j β α R A*
      Real.exp (retainedSource n j β α V R (historyChart n j R A)))/relativeDensity n j β α R=
      relativeDensity n j β α V/relativeDensity n j β α R := by
  rw [coordinate_source_integral]


lemma expectation_source_eq_coordinate (n j : ℕ) (β α : ℝ) (V R : Field n) :
    WilsonBlockElimination.expectation (historyMeasure n j) (historyWeight n j β α R)
      (sourceMark n j β α V R)=
        (∫A in logDomain (NoiseIndex n j),historyCoordinateWeight n j β α R A*
          Real.exp (retainedSource n j β α V R (historyChart n j R A)))/relativeDensity n j β α R := by
  rw [expectation_source,coordinate_source_moment]

/-- The actual identity-relative free energy is minus the log source moment. -/
lemma generatedFreeEnergy_source (n j : ℕ) (β α : ℝ) (V : Field n) :
    generatedFreeEnergy n j β α V=
      -Real.log (expectation (historyMeasure n j) (historyWeight n j β α 1)
        (sourceMark n j β α V 1)) := by
  rw [expectation_source]
  rfl

lemma source_expectation_pos (n j : ℕ) (β α : ℝ) (V W : Field n) :
    0<expectation (historyMeasure n j) (historyWeight n j β α W) (sourceMark n j β α V W) := by
  rw [expectation_source]
  exact div_pos (relativeDensity_pos n j β α V) (relativeDensity_pos n j β α W)

lemma freeEnergy_lower_iff_source (n j : ℕ) (β α c : ℝ) (V : Field n) :
    c≤generatedFreeEnergy n j β α V ↔
      expectation (historyMeasure n j) (historyWeight n j β α 1) (sourceMark n j β α V 1)≤Real.exp (-c) := by
  rw [generatedFreeEnergy_source]
  have hp:=source_expectation_pos n j β α V 1
  rw [←Real.log_le_iff_le_exp hp]
  constructor <;> intro h <;> linarith only [h]

/-- The actual nonlinear free-energy obligation in full rooted Haar coordinates. -/
lemma freeEnergy_lower_iff_coordinate (n j : ℕ) (β α c : ℝ) (V : Field n) :
    c≤generatedFreeEnergy n j β α V ↔
      (∫A in logDomain (NoiseIndex n j),historyCoordinateWeight n j β α 1 A*
        Real.exp (retainedSource n j β α V 1 (historyChart n j 1 A)))/relativeDensity n j β α 1≤Real.exp (-c) := by
  rw [freeEnergy_lower_iff_source,expectation_source_eq_coordinate]

/-- A retained Cartan rotation profile; the fine Haar fields are not restricted. -/
def profileField (n : ℕ) (a : Link 4 n → ℝ) (t : ℝ) : Field n:=
  fun l=>cartanHom (Circle.exp (t*a l))

lemma pairing_cartan_exp (t : ℝ) (q : ℍ) :
    pairing (cartanHom (Circle.exp t)) q=Real.cos t*q.re+Real.sin t*q.imI := by
  rw [pairing_eq_re,quaternion_cartanHom,Circle.coe_exp]
  simp [Quaternion.re_mul,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

def phaseSource (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (t : ℝ) : C(History n j,ℝ):=
  ⟨fun h=>α*β*∑l : Link 4 n,
    ((Real.cos (t*a l)-1)*(mean (coarsestField n j h) l).re+
      Real.sin (t*a l)*(mean (coarsestField n j h) l).imI),by fun_prop⟩

lemma retainedSource_profile (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (t : ℝ) :
    retainedSource n j β α (profileField n a t) 1=phaseSource n j β α a t := by
  ext h
  simp only [retainedSource,phaseSource,profileField,ContinuousMap.coe_mk,Pi.one_apply,pairing_cartan_exp]
  apply congrArg (fun x : ℝ=>α*β*x)
  apply sum_congr rfl
  intro l _
  have hone : pairing (1:SU2) (mean (coarsestField n j h) l)=(mean (coarsestField n j h) l).re := by
    rw [pairing_eq_re,quaternion_one,one_mul,Quaternion.re_star]
  rw [hone]
  ring

/-- The coefficient of s=alpha*beta in the action score, retaining every averaged path. -/
def phaseScore (n j : ℕ) (a : Link 4 n → ℝ) (t : ℝ) : C(History n j,ℝ):=
  ⟨fun h=>∑l : Link 4 n,a l*(Real.sin (t*a l)*(mean (coarsestField n j h) l).re-
    Real.cos (t*a l)*(mean (coarsestField n j h) l).imI),by fun_prop⟩

/-- The coefficient of s=alpha*beta in the direct second action contact. -/
def phaseContact (n j : ℕ) (a : Link 4 n → ℝ) (t : ℝ) : C(History n j,ℝ):=
  ⟨fun h=>∑l : Link 4 n,(a l)^2*(Real.cos (t*a l)*(mean (coarsestField n j h) l).re+
    Real.sin (t*a l)*(mean (coarsestField n j h) l).imI),by fun_prop⟩

def phaseWeight (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (t : ℝ) : C(History n j,ℝ):=
  ⟨fun h=>historyWeight n j β α 1 h*Real.exp (phaseSource n j β α a t h),by fun_prop⟩

lemma phaseWeight_eq_historyWeight (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (t : ℝ) :
    phaseWeight n j β α a t=historyWeight n j β α (profileField n a t) := by
  ext h
  rw [historyWeight_source n j β α (profileField n a t) 1,retainedSource_profile]
  rfl

lemma continuous_phaseSource (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) :
    Continuous (fun p : ℝ × History n j=>phaseSource n j β α a p.1 p.2) := by
  unfold phaseSource
  dsimp only [ContinuousMap.coe_mk]
  fun_prop

lemma continuous_phaseScore (n j : ℕ) (a : Link 4 n → ℝ) :
    Continuous (fun p : ℝ × History n j=>phaseScore n j a p.1 p.2) := by
  unfold phaseScore
  dsimp only [ContinuousMap.coe_mk]
  fun_prop

lemma continuous_phaseContact (n j : ℕ) (a : Link 4 n → ℝ) :
    Continuous (fun p : ℝ × History n j=>phaseContact n j a p.1 p.2) := by
  unfold phaseContact
  dsimp only [ContinuousMap.coe_mk]
  fun_prop

lemma continuous_phaseWeight (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) :
    Continuous (fun p : ℝ × History n j=>phaseWeight n j β α a p.1 p.2) := by
  exact ((historyWeight n j β α 1).continuous.comp continuous_snd).mul
    (Real.continuous_exp.comp (continuous_phaseSource n j β α a))

lemma phaseWeight_pos (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (t : ℝ) (h : History n j) :
    0<phaseWeight n j β α a t h:=mul_pos (historyWeight_pos n j β α 1 h) (Real.exp_pos _)

lemma hasDerivAt_phaseSource (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (h : History n j) (t : ℝ) :
    HasDerivAt (fun r=>phaseSource n j β α a r h) (-(α*β)*phaseScore n j a t h) t := by
  have hd (l : Link 4 n) : HasDerivAt (fun r : ℝ=>
      (Real.cos (r*a l)-1)*(mean (coarsestField n j h) l).re+
        Real.sin (r*a l)*(mean (coarsestField n j h) l).imI)
      (-a l*(Real.sin (t*a l)*(mean (coarsestField n j h) l).re-
        Real.cos (t*a l)*(mean (coarsestField n j h) l).imI)) t := by
    have ha:=((hasDerivAt_id t).mul_const (a l))
    convert! ((ha.cos.sub_const 1).mul_const _).add (ha.sin.mul_const _) using 1
    simp only [id_eq]
    ring
  have hs:=(HasDerivAt.fun_sum (u:=univ) (fun l _=>hd l)).const_mul (α*β)
  apply hs.congr_deriv
  simp only [phaseScore,ContinuousMap.coe_mk,neg_mul,sum_neg_distrib]
  ring

lemma hasDerivAt_phaseScore (n j : ℕ) (a : Link 4 n → ℝ) (h : History n j) (t : ℝ) :
    HasDerivAt (fun r=>phaseScore n j a r h) (phaseContact n j a t h) t := by
  have hd (l : Link 4 n) : HasDerivAt (fun r : ℝ=>a l*
      (Real.sin (r*a l)*(mean (coarsestField n j h) l).re-
        Real.cos (r*a l)*(mean (coarsestField n j h) l).imI))
      ((a l)^2*(Real.cos (t*a l)*(mean (coarsestField n j h) l).re+
        Real.sin (t*a l)*(mean (coarsestField n j h) l).imI)) t := by
    have ha:=((hasDerivAt_id t).mul_const (a l))
    convert! ((ha.sin.mul_const _).sub (ha.cos.mul_const _)).const_mul (a l) using 1
    simp only [id_eq]
    ring
  exact HasDerivAt.fun_sum (u:=univ) (fun l _=>hd l)

lemma hasDerivAt_phaseWeight (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (h : History n j) (t : ℝ) :
    HasDerivAt (fun r=>phaseWeight n j β α a r h)
      (-(α*β)*(phaseWeight n j β α a t h*phaseScore n j a t h)) t := by
  convert! ((hasDerivAt_phaseSource n j β α a h t).exp).const_mul (historyWeight n j β α 1 h) using 1
  dsimp only [phaseWeight,ContinuousMap.coe_mk]
  ring

lemma generatedFreeEnergy_profile_logPartition (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (t : ℝ) :
    generatedFreeEnergy n j β α (profileField n a t)=
      -logPartition (historyMeasure n j) (phaseWeight n j β α a t)+
        logPartition (historyMeasure n j) (historyWeight n j β α 1) := by
  rw [phaseWeight_eq_historyWeight]
  unfold logPartition
  rw [integral_historyWeight,integral_historyWeight]
  unfold generatedFreeEnergy
  rw [Real.log_div (relativeDensity_pos n j β α _).ne' (relativeDensity_pos n j β α _).ne']
  ring

lemma hasDerivAt_generatedFreeEnergy_profile (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (t : ℝ) :
    HasDerivAt (fun r=>generatedFreeEnergy n j β α (profileField n a r))
      ((α*β)*expectation (historyMeasure n j) (phaseWeight n j β α a t) (phaseScore n j a t)) t := by
  simp_rw [generatedFreeEnergy_profile_logPartition]
  have h:=hasDerivAt_logPartition (historyMeasure n j) (α*β)
    (phaseWeight n j β α a) (phaseScore n j a) (continuous_phaseWeight n j β α a)
    (continuous_phaseScore n j a) (fun r h=>hasDerivAt_phaseWeight n j β α a h r) t
    (phaseWeight_pos n j β α a t)
  convert! h.neg.add_const (logPartition (historyMeasure n j) (historyWeight n j β α 1)) using 1
  ring

/-- The genuine ordered second derivative of the actual free energy,
including the negative score covariance correction. -/
lemma hasDerivAt_generatedFreeEnergy_profile_deriv (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (t : ℝ) :
    HasDerivAt (fun r=>deriv (fun q=>generatedFreeEnergy n j β α (profileField n a q)) r)
      ((α*β)*expectation (historyMeasure n j) (phaseWeight n j β α a t) (phaseContact n j a t)-
        (α*β)^2*covariance (historyMeasure n j) (phaseWeight n j β α a t)
          (phaseScore n j a t) (phaseScore n j a t)) t := by
  have he : (fun r=>deriv (fun q=>generatedFreeEnergy n j β α (profileField n a q)) r)=
      (fun r=>(α*β)*expectation (historyMeasure n j) (phaseWeight n j β α a r) (phaseScore n j a r)):=
    funext (fun r=>(hasDerivAt_generatedFreeEnergy_profile n j β α a r).deriv)
  rw [he]
  have h:=hasDerivAt_logPartitionScore (historyMeasure n j) (α*β)
    (phaseWeight n j β α a) (phaseScore n j a) (phaseScore n j a) (phaseContact n j a)
    (continuous_phaseWeight n j β α a) (continuous_phaseScore n j a)
    (continuous_phaseScore n j a) (continuous_phaseContact n j a)
    (fun r h=>hasDerivAt_phaseWeight n j β α a h r)
    (fun r h=>hasDerivAt_phaseScore n j a h r) t (phaseWeight_pos n j β α a t)
  convert! h.neg using 1
  · funext r
    simp only [Pi.neg_apply]
    ring
  · ring

lemma profileField_gradient (n : ℕ) (φ : Site 4 n → ℝ) (t : ℝ) :
    profileField n (WilsonMaxwellBlock.gradient φ) t=
      WilsonDyadicGeometry.gaugeAct (fun x=>cartanHom (Circle.exp (-t*φ x))) (1:Field n) := by
  funext l
  simp only [profileField,WilsonMaxwellBlock.gradient,WilsonDyadicGeometry.gaugeAct,Pi.one_apply,mul_one]
  rw [←map_inv,←map_mul,←Circle.exp_neg,←Circle.exp_add]
  congr 2
  ring

lemma generatedFreeEnergy_profile_gradient (n j : ℕ) (β α : ℝ) (φ : Site 4 n → ℝ) (t : ℝ) :
    generatedFreeEnergy n j β α (profileField n (WilsonMaxwellBlock.gradient φ) t)=0 := by
  rw [profileField_gradient,SU2WilsonAveragedLimit.generatedFreeEnergy_gauge]
  simp only [generatedFreeEnergy,div_self (relativeDensity_pos n j β α 1).ne',Real.log_one,neg_zero]

/-- Pure gauge changes have exact contact--covariance cancellation
at every real coupling, volume, depth and parameter value. -/
lemma gauge_profile_ward (n j : ℕ) (β α : ℝ) (φ : Site 4 n → ℝ) (t : ℝ) :
    (α*β)^2*covariance (historyMeasure n j)
      (phaseWeight n j β α (WilsonMaxwellBlock.gradient φ) t)
      (phaseScore n j (WilsonMaxwellBlock.gradient φ) t)
      (phaseScore n j (WilsonMaxwellBlock.gradient φ) t)=
    (α*β)*expectation (historyMeasure n j)
      (phaseWeight n j β α (WilsonMaxwellBlock.gradient φ) t)
      (phaseContact n j (WilsonMaxwellBlock.gradient φ) t) := by
  have h:=hasDerivAt_generatedFreeEnergy_profile_deriv n j β α (WilsonMaxwellBlock.gradient φ) t
  have he : (fun r=>deriv (fun q=>generatedFreeEnergy n j β α
      (profileField n (WilsonMaxwellBlock.gradient φ) q)) r)=(fun _ : ℝ=>0) := by
    simp only [generatedFreeEnergy_profile_gradient,deriv_const]
  rw [he] at h
  have hu:=h.unique (hasDerivAt_const t (0:ℝ))
  linarith only [hu]

/-- The posterior on the unchanged full physical-history Haar space. -/
def historyLaw (n j : ℕ) (β α : ℝ) (V : Field n) : Measure (History n j):=
  normalizedLaw (historyMeasure n j) (historyWeight n j β α V)

instance historyLaw_probability (n j : ℕ) (β α : ℝ) (V : Field n) :
    IsProbabilityMeasure (historyLaw n j β α V):=
  isProbabilityMeasure_normalizedLaw _ _ (historyWeight_pos n j β α V)

lemma integral_source_actual (n j : ℕ) (β α : ℝ) (V W : Field n) :
    (∫h,Real.exp (retainedSource n j β α V W h) ∂historyLaw n j β α W)=
      relativeDensity n j β α V/relativeDensity n j β α W := by
  rw [show (fun h=>Real.exp (retainedSource n j β α V W h))=sourceMark n j β α V W from rfl]
  exact (integral_normalizedLaw (historyMeasure n j) _ (historyWeight_pos n j β α W) _).trans
    (expectation_source n j β α V W)

/-- The exact moment upper bound required by any claimed free-energy lower bound. -/
lemma freeEnergy_lower_iff_actual_moment (n j : ℕ) (β α c : ℝ) (V : Field n) :
    c≤generatedFreeEnergy n j β α V ↔
      (∫h,Real.exp (retainedSource n j β α V 1 h) ∂historyLaw n j β α 1)≤Real.exp (-c) := by
  rw [integral_source_actual,←expectation_source n j β α V 1]
  exact freeEnergy_lower_iff_source n j β α c V

@[simp] lemma profileField_zero (n : ℕ) (a : Link 4 n → ℝ) : profileField n a 0=1 := by
  funext l
  simp [profileField]

@[simp] lemma phaseSource_zero (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) :
    phaseSource n j β α a 0=0 := by
  ext h
  simp [phaseSource]

@[simp] lemma phaseWeight_zero (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) :
    phaseWeight n j β α a 0=historyWeight n j β α 1 := by
  ext h
  simp [phaseWeight]

/-- The actual free-energy Hessian at identity, as a signed response difference. -/
def susceptibilityDifference (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) : ℝ:=
  (α*β)*expectation (historyMeasure n j) (historyWeight n j β α 1) (phaseContact n j a 0)-
    (α*β)^2*covariance (historyMeasure n j) (historyWeight n j β α 1)
      (phaseScore n j a 0) (phaseScore n j a 0)

lemma deriv2_profile (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) :
    deriv (deriv (fun t=>generatedFreeEnergy n j β α (profileField n a t))) 0=
      susceptibilityDifference n j β α a := by
  simpa only [phaseWeight_zero,susceptibilityDifference] using
    (hasDerivAt_generatedFreeEnergy_profile_deriv n j β α a 0).deriv

lemma susceptibilityDifference_gauge (n j : ℕ) (β α : ℝ) (φ : Site 4 n → ℝ) :
    susceptibilityDifference n j β α (WilsonMaxwellBlock.gradient φ)=0 := by
  have h:=gauge_profile_ward n j β α φ 0
  simpa only [phaseWeight_zero,susceptibilityDifference,sub_eq_zero] using h.symm

private lemma secondDeriv_nonneg_of_localMin {f : ℝ → ℝ}
    (hc : ContinuousAt f 0) (hmin : IsLocalMin f 0) : 0≤deriv (deriv f) 0 := by
  by_contra hn
  have hneg : deriv (deriv f) 0<0:=lt_of_not_ge hn
  have hmax:=isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] (fun _=>f 0) := by
    change (∀ᶠt : ℝ in 𝓝 0,f 0≤f t) at hmin
    change (∀ᶠt : ℝ in 𝓝 0,f t≤f 0) at hmax
    filter_upwards [hmin,hmax] with t hlow hhigh
    exact le_antisymm hhigh hlow
  have hz:=he.deriv.deriv_eq
  have hz0 : deriv (deriv f) 0=0:=by simpa using hz
  exact (ne_of_lt hneg) hz0

lemma susceptibilityDifference_nonneg_of_local_lower (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ)
    (hlower : ∀ᶠt : ℝ in 𝓝 0,0≤generatedFreeEnergy n j β α (profileField n a t)) :
    0≤susceptibilityDifference n j β α a := by
  rw [←deriv2_profile]
  apply secondDeriv_nonneg_of_localMin (hasDerivAt_generatedFreeEnergy_profile n j β α a 0).continuousAt
  have hf0 : generatedFreeEnergy n j β α (profileField n a 0)=0:=by
    simp [generatedFreeEnergy,div_self (relativeDensity_pos n j β α 1).ne']
  change ∀ᶠt : ℝ in 𝓝 0,
    generatedFreeEnergy n j β α (profileField n a 0)≤generatedFreeEnergy n j β α (profileField n a t)
  simpa only [hf0] using hlower

/-- A strictly negative susceptibility would refute even local nonnegativity.
The sign is an explicit hypothesis, not a numerical or analytic conclusion. -/
lemma frequently_negative_of_susceptibilityDifference_neg (n j : ℕ) (β α : ℝ)
    (a : Link 4 n → ℝ) (hneg : susceptibilityDifference n j β α a<0) :
    ∃ᶠt : ℝ in 𝓝 0,generatedFreeEnergy n j β α (profileField n a t)<0 := by
  by_contra hn
  have hp : ∀ᶠt : ℝ in 𝓝 0,0≤generatedFreeEnergy n j β α (profileField n a t) := by
    simpa only [Filter.not_frequently,not_lt] using hn
  exact (not_le_of_gt hneg) (susceptibilityDifference_nonneg_of_local_lower n j β α a hp)

lemma profileField_add_gradient (n : ℕ) (a : Link 4 n → ℝ) (φ : Site 4 n → ℝ) (t : ℝ) :
    profileField n (a+WilsonMaxwellBlock.gradient φ) t=
      WilsonDyadicGeometry.gaugeAct (fun x=>cartanHom (Circle.exp (-t*φ x))) (profileField n a t) := by
  funext l
  simp only [profileField,WilsonMaxwellBlock.gradient,WilsonDyadicGeometry.gaugeAct,Pi.add_apply]
  rw [←map_mul,←map_inv,←map_mul,←Circle.exp_neg,←Circle.exp_add,←Circle.exp_add]
  congr 2
  ring

lemma generatedFreeEnergy_profile_add_gradient (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ)
    (φ : Site 4 n → ℝ) (t : ℝ) :
    generatedFreeEnergy n j β α (profileField n (a+WilsonMaxwellBlock.gradient φ) t)=
      generatedFreeEnergy n j β α (profileField n a t) := by
  rw [profileField_add_gradient,SU2WilsonAveragedLimit.generatedFreeEnergy_gauge]

/-- The actual susceptibility depends only on the link profile modulo gradients. -/
lemma susceptibilityDifference_add_gradient (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ)
    (φ : Site 4 n → ℝ) :
    susceptibilityDifference n j β α (a+WilsonMaxwellBlock.gradient φ)=
      susceptibilityDifference n j β α a := by
  rw [←deriv2_profile,←deriv2_profile]
  simp only [generatedFreeEnergy_profile_add_gradient]

lemma holonomy_profile (n : ℕ) (a : Link 4 n → ℝ) (t : ℝ) (p : Plaquette 4 n) :
    holonomy (fun i=>profileField n a t (linkAt p i))=
      cartanHom (Circle.exp (t*WilsonMaxwellBlock.curl a p)) := by
  change holonomy (fun i=>cartanHom (Circle.exp (t*a (linkAt p i))))=_
  rw [holonomy_map cartanHom]
  simp only [holonomy,←Circle.exp_neg,←Circle.exp_add]
  congr 2
  simp [WilsonMaxwellBlock.curl,WilsonMaxwellBlock.curlAt,linkAt]
  ring

lemma totalAction_profile (n : ℕ) (a : Link 4 n → ℝ) (t : ℝ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a t)=
      ∑p : Plaquette 4 n,(1-Real.cos (t*WilsonMaxwellBlock.curl a p)) := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  apply sum_congr rfl
  intro p _
  rw [holonomy_profile]
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
    quaternion_cartanHom,Circle.coe_exp,Quaternion.re_coeComplex,Complex.exp_ofReal_mul_I_re]

lemma hasDerivAt_totalAction_profile (n : ℕ) (a : Link 4 n → ℝ) (t : ℝ) :
    HasDerivAt (fun r=>SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a r))
      (∑p : Plaquette 4 n,WilsonMaxwellBlock.curl a p*Real.sin (t*WilsonMaxwellBlock.curl a p)) t := by
  simp_rw [totalAction_profile]
  apply HasDerivAt.fun_sum
  intro p _
  have h:=(((hasDerivAt_id t).mul_const (WilsonMaxwellBlock.curl a p)).cos).const_sub 1
  convert! h using 1
  simp only [id_eq]
  ring

lemma hasDerivAt_totalAction_profile_score (n : ℕ) (a : Link 4 n → ℝ) (t : ℝ) :
    HasDerivAt (fun r=>∑p : Plaquette 4 n,WilsonMaxwellBlock.curl a p*Real.sin (r*WilsonMaxwellBlock.curl a p))
      (∑p : Plaquette 4 n,(WilsonMaxwellBlock.curl a p)^2*Real.cos (t*WilsonMaxwellBlock.curl a p)) t := by
  apply HasDerivAt.fun_sum
  intro p _
  have h:=(((hasDerivAt_id t).mul_const (WilsonMaxwellBlock.curl a p)).sin).const_mul (WilsonMaxwellBlock.curl a p)
  convert! h using 1
  simp only [id_eq]
  ring

/-- Constant Cartan link profiles remain flat, including their winding holonomies. -/
lemma constant_profile_flat (n : ℕ) (a : Fin 4 → ℝ) (t : ℝ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n (fun l=>a l.2) t)=0 := by
  rw [totalAction_profile]
  have h (p : Plaquette 4 n) : WilsonMaxwellBlock.curl (fun l : Link 4 n=>a l.2) p=0:=by
    simp only [WilsonMaxwellBlock.curl,WilsonMaxwellBlock.curlAt]
    ring
  simp only [h,mul_zero,Real.cos_zero,sub_self,sum_const_zero]

/-- A curvature-relative lower bound near identity requires this precise
signed susceptibility bound. The Wilson quadratic normalization is retained. -/
lemma curvature_coercivity_requires_susceptibility (n j : ℕ) (β α κ : ℝ) (a : Link 4 n → ℝ)
    (hlower : ∀ᶠt : ℝ in 𝓝 0,
      κ*β*SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a t)≤
        generatedFreeEnergy n j β α (profileField n a t)) :
    κ*β*(∑p : Plaquette 4 n,(WilsonMaxwellBlock.curl a p)^2)≤
      susceptibilityDifference n j β α a := by
  let f : ℝ → ℝ:=fun t=>generatedFreeEnergy n j β α (profileField n a t)-
    κ*β*SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a t)
  have hd (t : ℝ) :=(hasDerivAt_generatedFreeEnergy_profile n j β α a t).sub
    ((hasDerivAt_totalAction_profile n a t).const_mul (κ*β))
  have hf0 : f 0=0:=by
    simp [f,generatedFreeEnergy,div_self (relativeDensity_pos n j β α 1).ne',totalAction_profile]
  have hmin : IsLocalMin f 0:=by
    change ∀ᶠt : ℝ in 𝓝 0,f 0≤f t
    filter_upwards [hlower] with t ht
    rw [hf0]
    exact sub_nonneg.mpr ht
  have hnonneg:=secondDeriv_nonneg_of_localMin (f:=f) (hd 0).continuousAt hmin
  have he : deriv f=(fun t=>deriv (fun r=>generatedFreeEnergy n j β α (profileField n a r)) t-
      κ*β*(∑p : Plaquette 4 n,WilsonMaxwellBlock.curl a p*Real.sin (t*WilsonMaxwellBlock.curl a p))) := by
    funext t
    exact (show deriv f t=_ from (hd t).deriv).trans (by
      rw [(hasDerivAt_generatedFreeEnergy_profile n j β α a t).deriv])
  have hs:=(hasDerivAt_generatedFreeEnergy_profile_deriv n j β α a 0).sub
    ((hasDerivAt_totalAction_profile_score n a 0).const_mul (κ*β))
  change HasDerivAt (fun t=>deriv (fun r=>generatedFreeEnergy n j β α (profileField n a r)) t-
    κ*β*(∑p : Plaquette 4 n,WilsonMaxwellBlock.curl a p*Real.sin (t*WilsonMaxwellBlock.curl a p))) _ 0 at hs
  have hv : deriv (deriv f) 0=susceptibilityDifference n j β α a-
      κ*β*(∑p : Plaquette 4 n,(WilsonMaxwellBlock.curl a p)^2) := by
    rw [he]
    simpa only [Pi.sub_apply,phaseWeight_zero,zero_mul,Real.cos_zero,mul_one,susceptibilityDifference] using hs.deriv
  rw [hv] at hnonneg
  exact sub_nonneg.mp hnonneg

#print axioms freeEnergy_lower_iff_coordinate
#print axioms freeEnergy_lower_iff_source
#print axioms hasDerivAt_generatedFreeEnergy_profile_deriv
#print axioms gauge_profile_ward
#print axioms frequently_negative_of_susceptibilityDifference_neg
#print axioms curvature_coercivity_requires_susceptibility

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
