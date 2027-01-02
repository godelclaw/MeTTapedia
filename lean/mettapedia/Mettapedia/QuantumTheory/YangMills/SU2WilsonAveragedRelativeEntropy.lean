import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCartanJets
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStein
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse
import Mathlib.Analysis.Calculus.DerivativeTest
import Mettapedia.ProbabilityTheory.LogConcave
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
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

Independent compatible flat-reference coordinates are also available at
every actual retained field. Arbitrary finite selected-coordinate marginals
integrate every complementary field with full Haar measure, keep the
original partition, and satisfy the exact expected-contact minus
score-covariance Hessian identity. First-order integration by parts gives
affine-source moment comparisons through fourth order, retaining actual
means, retained shifts and the Haar Jacobian contact. Their residuals are
formed after complementary integration. Explicit residual scales imply a
normalized inverse-coupling error; those nonlinear scales remain hypotheses.
The independent chart differs from the parent-relative history chart, and
raw affine coordinate marks are not identified with original physical
observables here. A separate physical-plaquette comparison retains the
actual original finest Wilson mark and its signed ordered cubic under the
unchanged history law. Its squared normalized remainder is bounded by
5184/beta^2 times actual normalized relative eighth moments, with an
explicit possibly history-dependent flat reference. Uniform moment bounds
and the signed cubic expectation remain separate analytic obligations.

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
  have hc : Continuous (fun p : ℝ × History n j => coarsestField n j p.2) :=
    (continuous_coarsestField n j).comp continuous_snd
  have hL (l : Link 4 n) : Continuous (fun p : ℝ × History n j =>
      (Real.cos (p.1 * a l) - 1) * (mean (coarsestField n j p.2) l).re +
      Real.sin (p.1 * a l) * (mean (coarsestField n j p.2) l).imI) := by
    have ht : Continuous (fun p : ℝ × History n j => p.1 * a l) :=
      continuous_fst.mul continuous_const
    have hm := (SU2WilsonAveragedPaths.continuous_mean l).comp hc
    have hr := Quaternion.continuous_re.comp hm
    have hi := Quaternion.continuous_imI.comp hm
    exact (((Real.continuous_cos.comp ht).sub continuous_const).mul hr).add ((Real.continuous_sin.comp ht).mul hi)
  have hsum := continuous_finsetSum Finset.univ (fun l _ => hL l)
  exact continuous_const.mul hsum

lemma continuous_phaseScore (n j : ℕ) (a : Link 4 n → ℝ) :
    Continuous (fun p : ℝ × History n j=>phaseScore n j a p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × History n j => coarsestField n j p.2) :=
    (continuous_coarsestField n j).comp continuous_snd
  have hL (l : Link 4 n) : Continuous (fun p : ℝ × History n j =>
      a l * (Real.sin (p.1 * a l) * (mean (coarsestField n j p.2) l).re -
      Real.cos (p.1 * a l) * (mean (coarsestField n j p.2) l).imI)) := by
    have ht : Continuous (fun p : ℝ × History n j => p.1 * a l) :=
      continuous_fst.mul continuous_const
    have hm := (SU2WilsonAveragedPaths.continuous_mean l).comp hc
    have hr := Quaternion.continuous_re.comp hm
    have hi := Quaternion.continuous_imI.comp hm
    exact continuous_const.mul (((Real.continuous_sin.comp ht).mul hr).sub ((Real.continuous_cos.comp ht).mul hi))
  have hsum := continuous_finsetSum Finset.univ (fun l _ => hL l)
  exact hsum

lemma continuous_phaseContact (n j : ℕ) (a : Link 4 n → ℝ) :
    Continuous (fun p : ℝ × History n j=>phaseContact n j a p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × History n j => coarsestField n j p.2) :=
    (continuous_coarsestField n j).comp continuous_snd
  have hL (l : Link 4 n) : Continuous (fun p : ℝ × History n j =>
      (a l) ^ 2 * (Real.cos (p.1 * a l) * (mean (coarsestField n j p.2) l).re +
      Real.sin (p.1 * a l) * (mean (coarsestField n j p.2) l).imI)) := by
    have ht : Continuous (fun p : ℝ × History n j => p.1 * a l) :=
      continuous_fst.mul continuous_const
    have hm := (SU2WilsonAveragedPaths.continuous_mean l).comp hc
    have hr := Quaternion.continuous_re.comp hm
    have hi := Quaternion.continuous_imI.comp hm
    exact continuous_const.mul (((Real.continuous_cos.comp ht).mul hr).add ((Real.continuous_sin.comp ht).mul hi))
  have hsum := continuous_finsetSum Finset.univ (fun l _ => hL l)
  exact hsum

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


/-! ## Actual marginals in independent reference coordinates -/

section IndependentReference
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped ContDiff InnerProductSpace
open SU2WilsonAveragedRooted SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarFrames

/-- Independent reference coordinates do not force the retained field to equal the reference. -/
theorem chain_density_eq_fixedReference (n : ℕ) (s : ℝ) : ∀j
    (W : C(Field (scaleIndex n (j+1)),ℝ))
    (_hW : ∀ (g : Site 4 (scaleIndex n (j+1)) → SU2) U,W (gaugeAct g U)=W U)
    (V R : Field n),
    SU2WilsonAveragedChain.density n s (j+1) W V=
      ∫u : NoiseConfig n j,W (finestField n j (fixedRootMap n j R u))*
        historyKernel n s j (V,fixedRootMap n j R u) := by
  intro j
  induction j with
  | zero=>
    intro W hW V R
    exact coarseDensity_eq_noise_reference n s W hW V R
  | succ j ih=>
    intro W hW V R
    let H : C(NoiseConfig n j,History n j):=⟨fixedRootMap n j R,continuous_fixedRootMap n R j⟩
    let P : C(NoiseConfig n j,Field (scaleIndex n (j+1))):=
      ContinuousMap.const _ (referenceFamily n R (j+1))
    change SU2WilsonAveragedChain.density n s (j+1) (coarseDensity (scaleIndex n (j+1)) s W) V=_
    rw [ih _ (SU2WilsonAveragedGauge.coarseDensity_gauge _ _ W hW) V R]
    exact integral_chain_rooted_step n j s W hW V H P

lemma relativeDensity_eq_fixedReferenceIntegral (n j : ℕ) (β α : ℝ) (V R : Field n) :
    relativeDensity n j β α V=
      ∫u : NoiseConfig n j,Real.exp (-historyCost n j β α (V,fixedRootMap n j R u)) := by
  unfold relativeDensity
  simp only [ContinuousMap.coe_mk]
  rw [chain_density_eq_fixedReference n (α*β) j (wilsonDensity (scaleIndex n j) β)
    (fun g U=>SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g U) V R]
  rw [←integral_div]
  apply integral_congr_ae
  filter_upwards [] with u
  exact (exp_neg_historyCost n j β α V (fixedRootMap n j R u)).symm

/-- The coarse frame is the identity, so the actual retained field remains arbitrary. -/
lemma freeCost_eq_fixedReferenceCost (n j : ℕ) (B : ∀k,Field (scaleIndex n k))
    (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hG : ∀k x,G (k+1) (doubleSite x)=G k x) (hG0 : G 0=1)
    (hframe : ∀k,gaugeAct (G k) (referenceFamily n (B 0) k)=B k)
    (β α : ℝ) (V : Field n) (u : NoiseConfig n j) :
    historyCost n j β α (V,freeHistory n B j u)=
      historyCost n j β α (V,fixedRootMap n j (B 0) (conjugateNoises n G j u)) := by
  have hc:=SU2WilsonAveragedHaarFrames.historyCost_gauge n j G hG β α V
    (fixedRootMap n j (B 0) (conjugateNoises n G j u))
  rw [gauge_fixedRootMap_conjugate n B G hframe,hG0,gaugeAct_one] at hc
  exact hc

/-- The exact implementing density in a fixed compatible flat chart, at every retained field. -/
theorem relativeDensity_eq_freeReferenceIntegral (n j : ℕ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (β α : ℝ) (V : Field n) :
    relativeDensity n j β α V=
      ∫u : NoiseConfig n j,Real.exp (-historyCost n j β α (V,freeHistory n B j u)) := by
  rw [relativeDensity_eq_fixedReferenceIntegral n j β α V (B 0)]
  have hc (u : NoiseConfig n j):=freeCost_eq_fixedReferenceCost n j B (matchingFrames n B)
    (matchingFrames_double n B) rfl (matchingFrames_reference n B hflat hblock) β α V u
  simp_rw [hc]
  exact (integral_conjugatePi (noiseFrames n (matchingFrames n B) j)
    (fun u=>Real.exp (-historyCost n j β α (V,fixedRootMap n j (B 0) u)))).symm

section SmoothReference
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
lemma contDiff_jointCost_reference {n : ℕ} (β α : ℝ)
    (V R : X → Field n) (u : X → RootConfig n)
    (hV : ∀e,ContDiff ℝ ω (fun t=>quaternion (V t e)))
    (hR : ∀e,ContDiff ℝ ω (fun t=>quaternion (R t e)))
    (hu : ∀i,ContDiff ℝ ω (fun t=>quaternion (u t i))) :
    ContDiff ℝ 2 (fun t=>jointCost β α (V t) (rootedSection n (R t) (u t))) := by
  apply ContDiff.add
  · exact contDiff_const.mul ((contDiff_action_components _ (contDiff_quaternion_section R u hR hu)).of_le (by simp))
  · apply ContDiff.sum
    intro l _
    exact contDiff_relativeKernelCost (α*β) _ _
      ((contDiff_mean_section R u hR hu l).of_le (by simp)) ((hV l).of_le (by simp))

lemma contDiff_finest_fixedReference (n : ℕ) (R : Field n) : ∀j (u : X → NoiseConfig n j)
    (_hu : ∀i,ContDiff ℝ ω (fun t=>quaternion (u t i))) (e : Link 4 (scaleIndex n (j+1))),
    ContDiff ℝ ω (fun t=>quaternion (finestField n j (fixedRootMap n j R (u t)) e)) := by
  intro j
  cases j with
  | zero=>intro u hu e;exact contDiff_quaternion_section (fun _ : X=>R) u (fun _=>contDiff_const) hu e
  | succ j=>
    intro u hu e
    exact contDiff_quaternion_section (fun _ : X=>referenceFamily n R (j+1))
      (fun t i=>u t (.inr i)) (fun _=>contDiff_const) (fun i=>hu (.inr i)) e

lemma contDiff_fixedReferenceCost (n : ℕ) (β α : ℝ) (R : Field n) : ∀j
    (V : X → Field n) (u : X → NoiseConfig n j)
    (_hV : ∀e,ContDiff ℝ ω (fun t=>quaternion (V t e)))
    (_hu : ∀i,ContDiff ℝ ω (fun t=>quaternion (u t i))),
    ContDiff ℝ 2 (fun t=>historyCost n j β α (V t,fixedRootMap n j R (u t))) := by
  intro j
  induction j with
  | zero=>
    intro V u hV hu
    simpa only [historyCost_zero,fixedRootMap] using
      contDiff_jointCost_reference β α V (fun _=>R) u hV (fun _=>contDiff_const) hu
  | succ j ih=>
    intro V u hV hu
    let P (t : X):=finestField n j (fixedRootMap n j R (fun i=>u t (.inl i)))
    let w (t : X) (i : RootIndex (scaleIndex n (j+1))):=u t (.inr i)
    have hP : ∀e,ContDiff ℝ ω (fun t=>quaternion (P t e)):=
      contDiff_finest_fixedReference n R j (fun t i=>u t (.inl i)) (fun i=>hu (.inl i))
    have hp:=ih V (fun t i=>u t (.inl i)) hV (fun i=>hu (.inl i))
    have hj:=contDiff_jointCost_reference β α P (fun _=>referenceFamily n R (j+1)) w hP
      (fun _=>contDiff_const) (fun i=>hu (.inr i))
    have hbare : ContDiff ℝ 2 (fun t=>β*SU2WilsonAssembly.ScaleTwo.totalAction _ (P t)):=
      contDiff_const.mul ((contDiff_action_components P hP).of_le (by simp))
    convert! (hj.add hp).sub hbare using 1
    funext t
    exact historyCost_succ n j β α (V t) _
end SmoothReference

def freeCoordinateCost (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (A : HistoryTangent n j) : ℝ:=
  historyCost n j β α (V,freeHistory n B j (fun i=>expChart (A i)))

/-- The smooth factor of the actual density in independent background coordinates. -/
def freeCoordinateFactor (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (A : HistoryTangent n j) : ℝ:=
  Real.exp (-historyCost n j β α (V,freeHistory n B j (fun i=>expChart (A i))))

def freeCoordinateWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (A : HistoryTangent n j) : ℝ:=
  freeCoordinateFactor n j β α V B A*productJacobian A

lemma contDiff_freeCoordinateCost (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) :
    ContDiff ℝ 2 (freeCoordinateCost n j β α V B) := by
  have he (A : HistoryTangent n j):=freeCost_eq_fixedReferenceCost n j B (matchingFrames n B)
    (matchingFrames_double n B) rfl (matchingFrames_reference n B hflat hblock) β α V
      (fun i=>expChart (A i))
  have hrot (A : HistoryTangent n j) :
      conjugateNoises n (matchingFrames n B) j (fun i=>expChart (A i))=
        fun i=>expChart (rotateTangent n (matchingFrames n B) j A i) :=by
    simpa only [one_smul] using conjugateNoises_exp n (matchingFrames n B) j A 1
  simp_rw [hrot] at he
  unfold freeCoordinateCost
  simp_rw [he]
  apply contDiff_fixedReferenceCost n β α (B 0) j (fun _=>V) _ (fun _=>contDiff_const)
  intro i
  have hr : ContDiff ℝ ω (fun A : HistoryTangent n j=>rotateTangent n (matchingFrames n B) j A i):=
    ((adjointEquiv ((noiseFrames n (matchingFrames n B) j i)⁻¹)).toContinuousLinearEquiv.contDiff).comp
      (contDiff_apply ℝ (fun _ => Vector) i)
  simpa only [quaternion_expChart,Function.comp_def,imaginaryL_apply] using (contDiff_quaternion_exp.comp imaginaryL.contDiff).comp hr


lemma contDiff_freeCoordinateFactor (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) :
    ContDiff ℝ 2 (freeCoordinateFactor n j β α V B) :=
  Real.contDiff_exp.comp (contDiff_freeCoordinateCost n j β α V B hflat hblock).neg


lemma continuous_extendNoise (n : ℕ) : Continuous (extendNoise n) := by
  apply continuous_pi
  intro e
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|k
  · simp only [extendNoise_index];exact continuous_const
  · simp only [extendNoise_index];exact continuous_apply _
  · simp only [extendNoise_index]
    split_ifs <;> fun_prop

lemma continuous_freeHistory (n : ℕ) (B : ∀k,Field (scaleIndex n k)) : ∀j,Continuous (freeHistory n B j) := by
  intro j
  induction j with
  | zero=>exact (continuous_extendNoise n).mul continuous_const
  | succ j ih=>
    have ho : Continuous (fun u : NoiseConfig n (j+1)=>fun i : NoiseIndex n j=>u (.inl i)):=by fun_prop
    have hn : Continuous (fun u : NoiseConfig n (j+1)=>fun i : RootIndex (scaleIndex n (j+1))=>u (.inr i)):=by fun_prop
    exact (((continuous_extendNoise (scaleIndex n (j+1))).comp hn).mul continuous_const).prodMk (ih.comp ho)

theorem integral_freeCoordinateWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) :
    (∫A in logDomain (NoiseIndex n j),freeCoordinateWeight n j β α V B A)=relativeDensity n j β α V := by
  have hF : Continuous (fun u : NoiseConfig n j=>Real.exp (-historyCost n j β α (V,freeHistory n B j u))):=by
    exact Real.continuous_exp.comp (((historyCost n j β α).continuous.comp
      (continuous_const.prodMk (continuous_freeHistory n B j))).neg)
  rw [relativeDensity_eq_freeReferenceIntegral n j B hflat hblock β α V,
    SU2HaarLaplace.integral_chart _ hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with A
  exact mul_comm _ _


lemma contDiff_productJacobian {ι : Type*} [Fintype ι] :
    ContDiff ℝ ω (productJacobian (ι:=ι)) := by
  apply contDiff_prod
  intro i _
  exact ((contDiff_sinc_norm.pow 2).div_const _).comp (contDiff_apply ℝ (fun _ => Vector) i)

lemma contDiff_freeCoordinateWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) :
    ContDiff ℝ 2 (freeCoordinateWeight n j β α V B) := by
  apply (contDiff_freeCoordinateFactor n j β α V B hflat hblock).mul
  exact contDiff_productJacobian.of_le (by simp : (2:ℕ∞ω)≤ω)

/-- Full-Haar Stein identity in the same independent background coordinates as the actual Gram reference. -/
theorem free_coordinate_ibp (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k)
    (g : HistoryTangent n j → ℝ) (hg : ContDiff ℝ 1 g) (b : HistoryTangent n j) :
    (∫A in logDomain (NoiseIndex n j),freeCoordinateWeight n j β α V B A*fderiv ℝ g A b)=
      -(∫A in logDomain (NoiseIndex n j),fderiv ℝ (freeCoordinateWeight n j β α V B) A b*g A) :=
  productHaar_ibp (freeCoordinateFactor n j β α V B) g
    ((contDiff_freeCoordinateFactor n j β α V B hflat hblock).of_le (by norm_num)) hg b


section SplitCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The existing selected/complementary coordinate equivalence as a continuous linear map. -/
def joinSelectedLinear (S : Finset ι) :
    ((S → Vector) × ({i // i∉S} → Vector)) →L[ℝ] (ι → Vector) where
  toFun:=(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι=>Vector) (fun i=>i∈S)).symm
  map_add':=by
    intro p q
    funext i
    change (if h : i∈S then (p.1+q.1) ⟨i,h⟩ else (p.2+q.2) ⟨i,h⟩)=_
    by_cases h : i∈S <;> simp [h,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd_symm_apply]
  map_smul':=by
    intro r p
    funext i
    change (if h : i∈S then (r • p.1) ⟨i,h⟩ else (r • p.2) ⟨i,h⟩)=_
    by_cases h : i∈S <;> simp [h,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd_symm_apply]
  cont:=(Homeomorph.piEquivPiSubtypeProd (fun i=>i∈S) (fun _ : ι=>Vector)).symm.continuous

omit [DecidableEq ι] in
lemma productJacobian_eq_zero_of_norm_eq_pi (A : ι → Vector) (hA : ‖A‖=Real.pi) :
    productJacobian A=0 := by
  have hex : ∃i,‖A i‖=Real.pi :=by
    by_contra! hi
    have ht : ‖A‖<Real.pi:=(pi_norm_lt_iff Real.pi_pos).mpr (fun i=>by
      have hl : ‖A i‖≤Real.pi:=(norm_le_pi_norm A i).trans_eq hA
      rcases lt_or_eq_of_le hl with h|h
      · exact h
      · exact False.elim (hi i h))
    linarith only [hA,ht]
  simpa only [one_mul] using (productHaar_boundary (fun _ : ι → Vector=>(1:ℝ)) contDiff_const A hex).1

omit [DecidableEq ι] in
/-- The vanishing Haar Jacobian makes the open and closed full-chart integrals equal. -/
lemma integral_closedBall_mul_productJacobian (F : (ι → Vector) → ℝ) :
    (∫A in Metric.closedBall (0 : ι → Vector) Real.pi,F A*productJacobian A)=
      ∫A in logDomain ι,F A*productJacobian A := by
  rw [←integral_indicator measurableSet_closedBall,←integral_indicator (show MeasurableSet (logDomain ι) by rw [logDomain_eq_ball];exact measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards [] with A
  by_cases ho : A∈logDomain ι
  · have hc : A∈Metric.closedBall (0 : ι → Vector) Real.pi:=Metric.ball_subset_closedBall (by simpa only [logDomain_eq_ball] using ho)
    simp only [indicator_of_mem ho,indicator_of_mem hc]
  · by_cases hc : A∈Metric.closedBall (0 : ι → Vector) Real.pi
    · have hn : ‖A‖=Real.pi:=by
        have hl : ‖A‖≤Real.pi:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hc
        have hu : ¬‖A‖<Real.pi:=by simpa only [logDomain_eq_ball,Metric.mem_ball,dist_zero_right] using ho
        exact le_antisymm hl (le_of_not_gt hu)
      simp [ho,hc,productJacobian_eq_zero_of_norm_eq_pi A hn]
    · simp [ho,hc]
end SplitCoordinates

/-- Actual full-history weight after splitting selected and complementary group variables. -/
def freeSplitGroupWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) :
    C((S → SU2) × ({i // i∉S} → SU2),ℝ):=
  ⟨fun p=>Real.exp (-historyCost n j β α
    (V,freeHistory n B j ((MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : NoiseIndex n j=>SU2) (fun i=>i∈S)).symm p))),by
    exact Real.continuous_exp.comp (((historyCost n j β α).continuous.comp
      (continuous_const.prodMk ((continuous_freeHistory n B j).comp
        (Homeomorph.piEquivPiSubtypeProd (fun i=>i∈S) (fun _ : NoiseIndex n j=>SU2)).symm.continuous))).neg)⟩

def freeMarginalGroupWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) : C(S → SU2,ℝ):=
  WilsonBlockElimination.marginal volume (freeSplitGroupWeight n j β α V B S)

lemma freeMarginalGroupWeight_pos (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (u : S → SU2) :
    0<freeMarginalGroupWeight n j β α V B S u:=
  WilsonBlockElimination.marginal_pos volume _ (fun _=>Real.exp_pos _) u

/-- Every complementary coordinate is integrated with full Haar measure. -/
def freeMarginalFactor (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (a : S → Vector) : ℝ:=
  ∫b in Metric.closedBall (0 : {i // i∉S} → Vector) Real.pi,
    freeCoordinateFactor n j β α V B (joinSelectedLinear S (a,b))*productJacobian b

lemma freeMarginalFactor_eq_group (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (a : S → Vector) :
    freeMarginalFactor n j β α V B S a=freeMarginalGroupWeight n j β α V B S (fun i=>expChart (a i)) := by
  unfold freeMarginalFactor
  rw [integral_closedBall_mul_productJacobian]
  change _=∫u : {i // i∉S} → SU2,freeSplitGroupWeight n j β α V B S ((fun i=>expChart (a i)),u)
  have hc:=SU2HaarLaplace.integral_chart _
    ((freeSplitGroupWeight n j β α V B S).curry (fun i=>expChart (a i))).continuous.aestronglyMeasurable
  change (∫u : {i // i∉S} → SU2,freeSplitGroupWeight n j β α V B S ((fun i=>expChart (a i)),u))=_ at hc
  rw [hc]
  apply integral_congr_ae
  filter_upwards [] with b
  rw [mul_comm]
  refine congrArg (fun z : ℝ => productJacobian b * z) ?_
  unfold freeCoordinateFactor freeSplitGroupWeight
  refine congrArg (fun u : NoiseConfig n j =>
    Real.exp (-historyCost n j β α (V, freeHistory n B j u))) ?_
  funext i
  change expChart (if h : i∈S then a ⟨i,h⟩ else b ⟨i,h⟩)=
    (if h : i∈S then expChart (a ⟨i,h⟩) else expChart (b ⟨i,h⟩))
  split_ifs <;> rfl

lemma freeMarginalFactor_pos (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (a : S → Vector) :
    0<freeMarginalFactor n j β α V B S a := by
  rw [freeMarginalFactor_eq_group]
  exact freeMarginalGroupWeight_pos _ _ _ _ _ _ _ _

lemma contDiff_freeMarginalFactor (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) :
    ContDiff ℝ 2 (freeMarginalFactor n j β α V B S) := by
  have hJ : ContDiff ℝ 2 (productJacobian (ι:={i : NoiseIndex n j // i∉S})):=
    contDiff_productJacobian.of_le (by simp : (2:ℕ∞ω)≤ω)
  have hf : ContDiff ℝ 2 (fun p : (S → Vector) × ({i // i∉S} → Vector)=>
      freeCoordinateFactor n j β α V B (joinSelectedLinear S p)*productJacobian p.2) :=
    ((contDiff_freeCoordinateFactor n j β α V B hflat hblock).comp (joinSelectedLinear S).contDiff).mul
      (hJ.comp contDiff_snd)
  exact Mettapedia.ProbabilityTheory.LogConcave.contDiff_two_integral_compact
    (E:=S → Vector) (T:={i : NoiseIndex n j // i∉S} → Vector)
    (fun p=>freeCoordinateFactor n j β α V B (joinSelectedLinear S p)*productJacobian p.2)
    hf (isCompact_closedBall (0 : {i : NoiseIndex n j // i∉S} → Vector) Real.pi)


private theorem volume_preserving_join {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)] (S : Finset ι) :
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (fun i => i ∈ S)).symm
      ((volume : Measure (S → X)).prod (volume : Measure ({i : ι // i ∉ S} → X)))
      (volume : Measure (ι → X)) := by
  have h := (volume_preserving_piEquivPiSubtypeProd
    (fun _ : ι => X) (fun i => i ∈ S)).symm
  rw [Measure.volume_eq_prod] at h
  rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ S)) (Finset.Subtype.fintype S)] at h
  with_reducible_and_instances exact h

/-- The selected marginal keeps the exact original generated partition. -/
theorem integral_freeMarginalGroupWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) :
    (∫u : S → SU2,freeMarginalGroupWeight n j β α V B S u)=relativeDensity n j β α V := by
  unfold freeMarginalGroupWeight
  rw [WilsonBlockElimination.integral_marginal]
  have hm : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NoiseIndex n j=>SU2) (fun i=>i∈S)).symm
      ((volume : Measure (S → SU2)).prod (volume : Measure ({i : NoiseIndex n j // i∉S} → SU2)))
      (volume : Measure (NoiseConfig n j)) :=by
    exact volume_preserving_join (X := SU2) S
  have hi:=hm.integral_comp' (fun u : NoiseConfig n j=>Real.exp (-historyCost n j β α (V,freeHistory n B j u)))
  exact hi.trans (relativeDensity_eq_freeReferenceIntegral n j B hflat hblock β α V).symm

/-- Actual selected log-coordinate density after all complementary fields are integrated. -/
def freeMarginalWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (a : S → Vector) : ℝ:=
  freeMarginalFactor n j β α V B S a*productJacobian a

theorem integral_freeMarginalWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) :
    (∫a in logDomain S,freeMarginalWeight n j β α V B S a)=relativeDensity n j β α V := by
  have hc:=SU2HaarLaplace.integral_chart _ (freeMarginalGroupWeight n j β α V B S).continuous.aestronglyMeasurable
  rw [integral_freeMarginalGroupWeight n j β α V B hflat hblock S] at hc
  rw [hc]
  unfold freeMarginalWeight
  simp_rw [freeMarginalFactor_eq_group]
  apply integral_congr_ae
  filter_upwards [] with a
  exact mul_comm _ _

/-- All discarded coordinates have already been integrated in this Stein identity. -/
theorem free_marginal_ibp (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j))
    (g : (S → Vector) → ℝ) (hg : ContDiff ℝ 1 g) (b : S → Vector) :
    (∫a in logDomain S,freeMarginalWeight n j β α V B S a*fderiv ℝ g a b)=
      -(∫a in logDomain S,fderiv ℝ (freeMarginalWeight n j β α V B S) a b*g a) :=
  productHaar_ibp (freeMarginalFactor n j β α V B S) g
    ((contDiff_freeMarginalFactor n j β α V B hflat hblock S).of_le (by norm_num)) hg b

/-- The current generated action keeps the complementary Haar integral explicitly. -/
def freeMarginalCost (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (a : S → Vector) : ℝ:=
  -Real.log (freeMarginalFactor n j β α V B S a)

lemma contDiff_freeMarginalCost (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) :
    ContDiff ℝ 2 (freeMarginalCost n j β α V B S) :=
  ((contDiff_freeMarginalFactor n j β α V B hflat hblock S).log
    (fun a=>(freeMarginalFactor_pos n j β α V B S a).ne')).neg


lemma continuous_freeMarginalWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) :
    Continuous (freeMarginalWeight n j β α V B S) := by
  unfold freeMarginalWeight
  simp_rw [freeMarginalFactor_eq_group]
  exact ((freeMarginalGroupWeight n j β α V B S).continuous.comp
    (continuous_pi (fun i=>continuous_expChart.comp (continuous_apply i)))).mul (by unfold productJacobian;fun_prop)

lemma freeMarginalWeight_nonneg (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (a : S → Vector) :
    0≤freeMarginalWeight n j β α V B S a :=
  mul_nonneg (freeMarginalFactor_pos n j β α V B S a).le (prod_nonneg (fun _ _=>haarJacobian_nonneg _))

/-- The actual normalized current coordinate law, with its generated partition unchanged. -/
def freeMarginalCoordinateLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) : Measure (S → Vector):=
  (volume.restrict (logDomain S)).withDensity
    (fun a=>ENNReal.ofReal (freeMarginalWeight n j β α V B S a/relativeDensity n j β α V))

lemma freeMarginalCoordinate_probability (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) :
    IsProbabilityMeasure (freeMarginalCoordinateLaw n j β α V B S) := by
  constructor
  rw [freeMarginalCoordinateLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_logDomain_of_continuous _ (continuous_freeMarginalWeight n j β α V B S)).div_const _)
      (Eventually.of_forall (fun a=>div_nonneg (freeMarginalWeight_nonneg n j β α V B S a)
        (relativeDensity_pos n j β α V).le)),
    integral_div,integral_freeMarginalWeight n j β α V B hflat hblock S,
    div_self (relativeDensity_pos n j β α V).ne',ENNReal.ofReal_one]

lemma integral_freeMarginalCoordinateLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (F : (S → Vector) → ℝ) :
    (∫a,F a ∂freeMarginalCoordinateLaw n j β α V B S)=
      (∫a in logDomain S,freeMarginalWeight n j β α V B S a*F a)/relativeDensity n j β α V := by
  rw [freeMarginalCoordinateLaw,integral_withDensity_eq_integral_toReal_smul
    ((continuous_freeMarginalWeight n j β α V B S).measurable.div_const _).ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (div_nonneg (freeMarginalWeight_nonneg n j β α V B S _)
    (relativeDensity_pos n j β α V).le),smul_eq_mul]
  simp_rw [div_mul_eq_mul_div]
  exact integral_div _ _

lemma freeMarginalCoordinate_memLp (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j))
    (F : (S → Vector) → ℝ) (hF : Continuous F) :
    MemLp F 2 (freeMarginalCoordinateLaw n j β α V B S) := by
  let :=freeMarginalCoordinate_probability n j β α V B hflat hblock S
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0 : S → Vector) Real.pi).exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  have hac : freeMarginalCoordinateLaw n j β α V B S≪volume.restrict (logDomain S) :=by
    unfold freeMarginalCoordinateLaw
    exact withDensity_absolutelyContinuous _ _
  have hdom : ∀ᵐa ∂freeMarginalCoordinateLaw n j β α V B S,a∈logDomain S :=
    hac.ae_le (ae_restrict_mem (by rw [logDomain_eq_ball];exact measurableSet_ball))
  filter_upwards [hdom] with a ha
  exact hC a (Metric.ball_subset_closedBall (by simpa only [logDomain_eq_ball] using ha))


lemma contDiff_freeMarginalWeight (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) :
    ContDiff ℝ 2 (freeMarginalWeight n j β α V B S) := by
  apply (contDiff_freeMarginalFactor n j β α V B hflat hblock S).mul
  exact contDiff_productJacobian.of_le (by simp : (2:ℕ∞ω)≤ω)


section LogHaarIntegration
variable {ι : Type*} [Fintype ι]
lemma integral_pi_logHaar (F : (ι → Vector) → ℝ) :
    (∫a,F a ∂Measure.pi (fun _ : ι=>logHaar))=
      ∫a in logDomain ι,productJacobian a*F a := by
  rw [pi_logHaar_eq,integral_withDensity_eq_integral_toReal_smul
    (by unfold productJacobian;fun_prop) (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [ENNReal.toReal_ofReal (show 0≤productJacobian a from prod_nonneg (fun _ _=>haarJacobian_nonneg _)),smul_eq_mul]

lemma pi_logHaar_ae_closedBall : ∀ᵐa ∂Measure.pi (fun _ : ι=>logHaar),
    a∈Metric.closedBall (0 : ι → Vector) Real.pi := by
  have hac : Measure.pi (fun _ : ι=>logHaar)≪volume.restrict (logDomain ι) :=by
    rw [pi_logHaar_eq]
    exact withDensity_absolutelyContinuous _ _
  have h:=hac.ae_le (ae_restrict_mem (SU2HaarLaplace.measurableSet_logDomain (ι:=ι)))
  filter_upwards [h] with a ha
  exact Metric.ball_subset_closedBall (by simpa only [logDomain_eq_ball] using ha)
end LogHaarIntegration

lemma freeMarginalFactor_eq_logHaar (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (a : S → Vector) :
    freeMarginalFactor n j β α V B S a=
      ∫b,Real.exp (-freeCoordinateCost n j β α V B (joinSelectedLinear S (a,b)))
        ∂Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar) := by
  rw [freeMarginalFactor,integral_closedBall_mul_productJacobian,integral_pi_logHaar]
  apply integral_congr_ae
  filter_upwards [] with b
  exact mul_comm _ _


/-- Full complementary action in the independent reference coordinates. -/
def freeMarginalFiberCost (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j))
    (p : (S → Vector) × ({i : NoiseIndex n j // i∉S} → Vector)) : ℝ:=
  freeCoordinateCost n j β α V B (joinSelectedLinear S p)

lemma contDiff_freeMarginalFiberCost (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) :
    ContDiff ℝ 2 (freeMarginalFiberCost n j β α V B S) :=
  (contDiff_freeCoordinateCost n j β α V B hflat hblock).comp (joinSelectedLinear S).contDiff

/-- Conditional complementary law. Every complementary field has its full Haar law. -/
def freeMarginalFiberLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (a : S → Vector) :
    Measure ({i : NoiseIndex n j // i∉S} → Vector):=
  (Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar)).tilted
    (fun b=>-freeMarginalFiberCost n j β α V B S (a,b))

lemma freeMarginalFiber_probability (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) (a : S → Vector) :
    IsProbabilityMeasure (freeMarginalFiberLaw n j β α V B S a) := by
  apply isProbabilityMeasure_tilted
  have hc := (contDiff_freeMarginalFiberCost n j β α V B hflat hblock S).continuous
  have hs := Measure.restrict_eq_self_of_ae_mem
    (pi_logHaar_ae_closedBall (ι:={i : NoiseIndex n j // i∉S}))
  rw [←hs]
  exact ((Real.continuous_exp.comp ((hc.comp (continuous_const.prodMk continuous_id)).neg)).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : {i : NoiseIndex n j // i∉S} → Vector) Real.pi))

lemma integral_freeMarginalFiberLaw (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) (S : Finset (NoiseIndex n j)) (a : S → Vector)
    (F : ({i : NoiseIndex n j // i∉S} → Vector) → ℝ) :
    (∫b,F b ∂freeMarginalFiberLaw n j β α V B S a)=
      (∫b,Real.exp (-freeMarginalFiberCost n j β α V B S (a,b))*F b
        ∂Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar))/
          freeMarginalFactor n j β α V B S a := by
  rw [freeMarginalFiberLaw,integral_tilted,freeMarginalFactor_eq_logHaar]
  simp only [smul_eq_mul,div_mul_eq_mul_div]
  exact integral_div _ _

lemma freeMarginalFiber_memLp (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) (a : S → Vector)
    (F : ({i : NoiseIndex n j // i∉S} → Vector) → ℝ) (hF : Continuous F) :
    MemLp F 2 (freeMarginalFiberLaw n j β α V B S a) := by
  let :=freeMarginalFiber_probability n j β α V B hflat hblock S a
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : {i : NoiseIndex n j // i∉S} → Vector) Real.pi).exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  have hac:=tilted_absolutelyContinuous
    (Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar))
    (fun b=>-freeMarginalFiberCost n j β α V B S (a,b))
  have hs:=hac.ae_le (pi_logHaar_ae_closedBall (ι:={i : NoiseIndex n j // i∉S}))
  filter_upwards [hs] with b hb
  exact hC b hb

private theorem hessian_log_integral_supported {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasurableSpace T] [BorelSpace T]
    [SecondCountableTopology T] (ν : Measure T) [IsFiniteMeasure ν]
    (H : E × T → ℝ) (hH : ContDiff ℝ 2 H) {s : Set T}
    (hs : IsCompact s) (hre : ν.restrict s = ν) (Z : E → ℝ)
    (hZ : ∀ x, Z x = ∫ t, Real.exp (-H (x,t)) ∂ν) (hp : ∀ x, 0 < Z x) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => -Real.log (Z y))) x u v =
      (∫ t, fderiv ℝ H (x,t) (u,0) * Real.exp (-H (x,t)) ∂ν) *
        (∫ t, fderiv ℝ H (x,t) (v,0) * Real.exp (-H (x,t)) ∂ν) / (Z x)^2 -
        (∫ t, (fderiv ℝ H (x,t) (u,0) * fderiv ℝ H (x,t) (v,0) -
          fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (v,0)) * Real.exp (-H (x,t)) ∂ν) / Z x := by
  letI : MeasureSpace T := {toMeasurableSpace := inferInstance, volume := ν}
  letI : IsFiniteMeasure (volume : Measure T) := (inferInstance : IsFiniteMeasure ν)
  have he : (volume : Measure T) = ν := rfl
  have hpos (y : E) : 0 < ∫ t in s, Real.exp (-H (y,t)) := by
    rw [he, hre, ← hZ]
    exact hp y
  have ht := Mettapedia.ProbabilityTheory.LogConcave.hessian_log_integral_compact
    H hH hs hpos x u v
  simpa only [he, hre, ← hZ] using ht

/-- Exact Hessian of the generated current action. Complementary fields are
integrated before its signed covariance is formed. The selected Haar Jacobian
stays in `freeMarginalWeight`, separately from this action. -/
theorem freeMarginalCost_hessian (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (S : Finset (NoiseIndex n j)) (a u v : S → Vector) :
    fderiv ℝ (fderiv ℝ (freeMarginalCost n j β α V B S)) a u v=
      (∫b,fderiv ℝ (fderiv ℝ (freeMarginalFiberCost n j β α V B S)) (a,b) (u,0) (v,0)
        ∂freeMarginalFiberLaw n j β α V B S a)-
      _root_.ProbabilityTheory.covariance
        (fun b=>fderiv ℝ (freeMarginalFiberCost n j β α V B S) (a,b) (u,0))
        (fun b=>fderiv ℝ (freeMarginalFiberCost n j β α V B S) (a,b) (v,0))
        (freeMarginalFiberLaw n j β α V B S a) := by
  let H:=freeMarginalFiberCost n j β α V B S
  let ν0:=Measure.pi (fun _ : {i : NoiseIndex n j // i∉S}=>logHaar)
  let μ:=freeMarginalFiberLaw n j β α V B S a
  have hH : ContDiff ℝ 2 H:=contDiff_freeMarginalFiberCost n j β α V B hflat hblock S
  have hc1 : Continuous (fun b=>fderiv ℝ H (a,b) (u,0)):=
    ((hH.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hc2 : Continuous (fun b=>fderiv ℝ H (a,b) (v,0)):=
    ((hH.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hHD : ContDiff ℝ 1 (fderiv ℝ H):=hH.fderiv_right (by norm_num)
  have hc3 : Continuous (fun b=>fderiv ℝ (fderiv ℝ H) (a,b) (u,0) (v,0)):=
    (((hHD.continuous_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const).clm_apply continuous_const
  have hp:=freeMarginalFiber_probability n j β α V B hflat hblock S a
  let : IsProbabilityMeasure μ:=hp
  have hre : ν0.restrict (Metric.closedBall (0 : {i : NoiseIndex n j // i∉S} → Vector) Real.pi)=ν0 :=
    Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  have hratio (x : S → Vector) : freeMarginalFactor n j β α V B S x=
      ∫b,Real.exp (-H (x,b)) ∂ν0:=freeMarginalFactor_eq_logHaar n j β α V B S x
  have hh : fderiv ℝ (fderiv ℝ (freeMarginalCost n j β α V B S)) a u v=
      (∫b,fderiv ℝ H (a,b) (u,0)*Real.exp (-H (a,b)) ∂ν0)*
      (∫b,fderiv ℝ H (a,b) (v,0)*Real.exp (-H (a,b)) ∂ν0)/
        (freeMarginalFactor n j β α V B S a)^2-
      (∫b,(fderiv ℝ H (a,b) (u,0)*fderiv ℝ H (a,b) (v,0)-
        fderiv ℝ (fderiv ℝ H) (a,b) (u,0) (v,0))*Real.exp (-H (a,b)) ∂ν0)/
        freeMarginalFactor n j β α V B S a :=by
    exact hessian_log_integral_supported ν0 H hH
      (isCompact_closedBall (0 : {i : NoiseIndex n j // i ∉ S} → Vector) Real.pi) hre
      (freeMarginalFactor n j β α V B S) hratio
      (freeMarginalFactor_pos n j β α V B S) a u v
  rw [hh,_root_.ProbabilityTheory.covariance_eq_sub
    (freeMarginalFiber_memLp n j β α V B hflat hblock S a _ hc1)
    (freeMarginalFiber_memLp n j β α V B hflat hblock S a _ hc2)]
  simp only [Pi.mul_apply,integral_freeMarginalFiberLaw]
  have he (F : ({i : NoiseIndex n j // i∉S} → Vector) → ℝ) :
      (∫b,Real.exp (-H (a,b))*F b ∂ν0)=(∫b,F b*Real.exp (-H (a,b)) ∂ν0):=by
    apply integral_congr_ae
    filter_upwards [] with b
    exact mul_comm _ _
  have hi1 : Integrable (fun b=>(fderiv ℝ H (a,b) (u,0)*fderiv ℝ H (a,b) (v,0))*Real.exp (-H (a,b))) ν0:=by
    rw [←hre]
    exact (((hc1.mul hc2).mul ((hH.continuous.comp (continuous_const.prodMk continuous_id)).neg.rexp)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : {i : NoiseIndex n j // i∉S} → Vector) Real.pi))
  have hi2 : Integrable (fun b=>fderiv ℝ (fderiv ℝ H) (a,b) (u,0) (v,0)*Real.exp (-H (a,b))) ν0:=by
    rw [←hre]
    exact ((hc3.mul ((hH.continuous.comp (continuous_const.prodMk continuous_id)).neg.rexp)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : {i : NoiseIndex n j // i∉S} → Vector) Real.pi))
  change _= (_-(_-_*_))
  dsimp only [H,ν0] at he
  simp_rw [he]
  simp_rw [sub_mul]
  rw [integral_sub hi1 hi2]
  ring


section MarginalSteinMoments
open _root_.ProbabilityTheory
variable (n j : ℕ) (β α : ℝ) (V : Field n) (B : ∀k,Field (scaleIndex n k))
    (S : Finset (NoiseIndex n j))
local notation "μ"=>freeMarginalCoordinateLaw n j β α V B S
local notation "W"=>freeMarginalWeight n j β α V B S
local notation "Z"=>relativeDensity n j β α V

/-- Weighted score residual of the actual marginal, after the complementary fields are integrated. -/
def freeMarginalSteinResidual (L : (S → Vector) →ᴬ[ℝ] ℝ) (b a : S → Vector) : ℝ:=
  -(fderiv ℝ W a b)-L a*W a

/-- A residual moment in the unchanged actual normalization. The weighted
form avoids dividing the Haar Jacobian near the chart boundary. -/
def freeMarginalResidualMoment (L : (S → Vector) →ᴬ[ℝ] ℝ) (b : S → Vector)
    (g : (S → Vector) → ℝ) : ℝ:=
  (∫a in logDomain S,g a*freeMarginalSteinResidual n j β α V B S L b a)/Z

variable (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k)
include hflat hblock


/-- The score error keeps the actual generated action and Haar contact
separate, including at points where the Jacobian vanishes. -/
theorem freeMarginalSteinResidual_eq (L : (S → Vector) →ᴬ[ℝ] ℝ) (b a : S → Vector) :
    freeMarginalSteinResidual n j β α V B S L b a=
      W a*(fderiv ℝ (freeMarginalCost n j β α V B S) a b-L a)-
        freeMarginalFactor n j β α V B S a*fderiv ℝ (productJacobian (ι:=S)) a b := by
  have hC:=contDiff_freeMarginalCost n j β α V B hflat hblock S
  have hF:=contDiff_freeMarginalFactor n j β α V B hflat hblock S
  have he : freeMarginalFactor n j β α V B S=
      fun a=>Real.exp (-freeMarginalCost n j β α V B S a) :=by
    funext a
    simp only [freeMarginalCost,neg_neg,Real.exp_log (freeMarginalFactor_pos n j β α V B S a)]
  have hd : fderiv ℝ (freeMarginalFactor n j β α V B S) a b=
      -(freeMarginalFactor n j β α V B S a*fderiv ℝ (freeMarginalCost n j β α V B S) a b) :=by
    rw [he]
    have hh:=congrArg (fun T : (S → Vector) →L[ℝ] ℝ=>T b)
      (((hC.differentiable (by norm_num) a).hasFDerivAt.neg.exp).fderiv)
    simpa only [Pi.neg_apply,smul_apply,neg_apply,smul_eq_mul,mul_neg] using hh
  unfold freeMarginalSteinResidual freeMarginalWeight
  rw [fderiv_fun_mul (hF.differentiable (by norm_num) a)
    (contDiff_productJacobian.differentiable (by simp) a)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [hd]
  ring


/-- Exact current-law comparison identity; no Gaussian replacement is made. -/
theorem freeMarginalStein_identity (L : (S → Vector) →ᴬ[ℝ] ℝ) (b : S → Vector)
    (g : (S → Vector) → ℝ) (hg : ContDiff ℝ 1 g) :
    (∫a,L a*g a ∂μ)=(∫a,fderiv ℝ g a b ∂μ)-freeMarginalResidualMoment n j β α V B S L b g := by
  have hW:=contDiff_freeMarginalWeight n j β α V B hflat hblock S
  have hD : Continuous (fun a=>fderiv ℝ W a b):=
    (hW.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hI : IntegrableOn (fun a=>-(fderiv ℝ W a b)*g a) (logDomain S):=
    integrableOn_logDomain_of_continuous _ (hD.neg.mul hg.continuous)
  have hJ : IntegrableOn (fun a=>W a*(L a*g a)) (logDomain S):=
    integrableOn_logDomain_of_continuous _ (hW.continuous.mul (L.continuous.mul hg.continuous))
  have he : (∫a in logDomain S,g a*freeMarginalSteinResidual n j β α V B S L b a)=
      (∫a in logDomain S,W a*fderiv ℝ g a b)-(∫a in logDomain S,W a*(L a*g a)) :=by
    have hf : (fun a=>g a*freeMarginalSteinResidual n j β α V B S L b a)=
        (fun a=>-(fderiv ℝ W a b)*g a)-(fun a=>W a*(L a*g a)) :=by
      funext a
      unfold freeMarginalSteinResidual
      simp only [Pi.sub_apply]
      ring
    rw [hf]
    simp only [Pi.sub_def]
    rw [integral_sub hI hJ]
    congr 1
    simpa only [neg_mul,integral_neg] using (free_marginal_ibp n j β α V B hflat hblock S g hg b).symm
  rw [integral_freeMarginalCoordinateLaw,integral_freeMarginalCoordinateLaw,freeMarginalResidualMoment,he]
  ring

/-- The actual second moment equals the chosen reference pairing minus its actual weighted residual. -/
theorem freeMarginalStein_second (L M : (S → Vector) →ᴬ[ℝ] ℝ) (b : S → Vector) :
    (∫a,L a*M a ∂μ)=M.contLinear b-freeMarginalResidualMoment n j β α V B S L b M := by
  let :=freeMarginalCoordinate_probability n j β α V B hflat hblock S
  have h:=freeMarginalStein_identity n j β α V B S hflat hblock L b M M.contDiff
  have hd (a : S → Vector) : fderiv ℝ (fun a=>M a) a b=M.contLinear b :=by rw [M.hasFDerivAt.fderiv]
  simp_rw [hd] at h
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using h

/-- A cubic test retains all three derivative contacts in the fourth moment. -/
theorem freeMarginalStein_fourth (L M N P : (S → Vector) →ᴬ[ℝ] ℝ) (b : S → Vector) :
    (∫a,L a*(M a*N a*P a) ∂μ)=
      M.contLinear b*(∫a,N a*P a ∂μ)+N.contLinear b*(∫a,M a*P a ∂μ)+P.contLinear b*(∫a,M a*N a ∂μ)-
        freeMarginalResidualMoment n j β α V B S L b (fun a=>M a*N a*P a) := by
  let :=freeMarginalCoordinate_probability n j β α V B hflat hblock S
  have h:=freeMarginalStein_identity n j β α V B S hflat hblock L b
    (fun a=>M a*N a*P a) ((M.contDiff.mul N.contDiff).mul P.contDiff)
  have hd (a : S → Vector) : fderiv ℝ (fun a=>M a*N a*P a) a b=
      M.contLinear b*(N a*P a)+N.contLinear b*(M a*P a)+P.contLinear b*(M a*N a) :=by
    rw [fderiv_fun_mul (c:=fun x=>M x*N x) (d:=fun x=>P x)
        ((M.differentiableAt).mul N.differentiableAt) P.differentiableAt,
      fderiv_fun_mul (c:=fun x=>M x) (d:=fun x=>N x) M.differentiableAt N.differentiableAt,
      M.hasFDerivAt.fderiv,N.hasFDerivAt.fderiv,P.hasFDerivAt.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  simp_rw [hd] at h
  have hI (F : (S → Vector) → ℝ) (hF : Continuous F) : Integrable F μ:=
    (freeMarginalCoordinate_memLp n j β α V B hflat hblock S F hF).integrable (by norm_num)
  rw [integral_add (hI _ (by fun_prop)) (hI _ (by fun_prop)),
    integral_add (hI _ (by fun_prop)) (hI _ (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  exact h

/-- The actual mean is retained; its vanishing is not assumed. -/
theorem freeMarginalStein_mean (L : (S → Vector) →ᴬ[ℝ] ℝ) (b : S → Vector) :
    (∫a,L a ∂μ)=-freeMarginalResidualMoment n j β α V B S L b (fun _=>1) := by
  have h:=freeMarginalStein_identity n j β α V B S hflat hblock L b (fun _=>1) contDiff_const
  simpa only [mul_one,fderiv_const_apply,zero_apply,integral_zero,zero_sub] using h

/-- Odd moments contain the actual lower moments and the weighted residual. -/
theorem freeMarginalStein_third (L M N : (S → Vector) →ᴬ[ℝ] ℝ) (b : S → Vector) :
    (∫a,L a*(M a*N a) ∂μ)=M.contLinear b*(∫a,N a ∂μ)+N.contLinear b*(∫a,M a ∂μ)-
      freeMarginalResidualMoment n j β α V B S L b (fun a=>M a*N a) := by
  let :=freeMarginalCoordinate_probability n j β α V B hflat hblock S
  have h:=freeMarginalStein_identity n j β α V B S hflat hblock L b
    (fun a=>M a*N a) (M.contDiff.mul N.contDiff)
  have hd (a : S → Vector) : fderiv ℝ (fun a=>M a*N a) a b=M.contLinear b*N a+N.contLinear b*M a :=by
    rw [fderiv_fun_mul (c:=fun x=>M x) (d:=fun x=>N x) M.differentiableAt N.differentiableAt,M.hasFDerivAt.fderiv,N.hasFDerivAt.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  simp_rw [hd] at h
  have hM:=freeMarginalCoordinate_memLp n j β α V B hflat hblock S M M.continuous
  have hN:=freeMarginalCoordinate_memLp n j β α V B hflat hblock S N N.continuous
  rw [integral_add ((hN.integrable (by norm_num)).const_mul _) ((hM.integrable (by norm_num)).const_mul _),
    integral_const_mul,integral_const_mul] at h
  exact h

/-- Exact covariance of current squared sources, with every non-Gaussian correction explicit. -/
theorem freeMarginalStein_square_covariance (L M : (S → Vector) →ᴬ[ℝ] ℝ) (b : S → Vector) :
    _root_.ProbabilityTheory.covariance (fun a=>(L a)^2) (fun a=>(M a)^2) μ=
      2*(M.contLinear b)^2+(∫a,(M a)^2 ∂μ)*freeMarginalResidualMoment n j β α V B S L b L-
        2*(M.contLinear b)*freeMarginalResidualMoment n j β α V B S L b M-
        freeMarginalResidualMoment n j β α V B S L b (fun a=>L a*(M a)^2) := by
  let :=freeMarginalCoordinate_probability n j β α V B hflat hblock S
  have hLL:=freeMarginalStein_second n j β α V B S hflat hblock L L b
  have hLM:=freeMarginalStein_second n j β α V B S hflat hblock L M b
  have h4:=freeMarginalStein_fourth n j β α V B S hflat hblock L L M M b
  have hg : (fun a=>L a*M a*M a)=(fun a=>L a*(M a)^2):=by funext a;ring
  rw [hg] at h4
  have h4' : (∫a,(L a)^2*(M a)^2 ∂μ)=
      L.contLinear b*(∫a,(M a)^2 ∂μ)+2*(M.contLinear b)*(∫a,L a*M a ∂μ)-
        freeMarginalResidualMoment n j β α V B S L b (fun a=>L a*(M a)^2) :=by
    have he : (∫a,L a*(L a*M a*M a) ∂μ)=(∫a,(L a)^2*(M a)^2 ∂μ) :=by
      apply integral_congr_ae
      filter_upwards [] with a
      ring
    simp only [←pow_two] at h4
    rw [he] at h4
    nlinarith only [h4]
  simp only [←pow_two] at hLL
  rw [_root_.ProbabilityTheory.covariance_eq_sub
    (freeMarginalCoordinate_memLp n j β α V B hflat hblock S (fun a=>(L a)^2) (L.continuous.pow 2))
    (freeMarginalCoordinate_memLp n j β α V B hflat hblock S (fun a=>(M a)^2) (M.continuous.pow 2))]
  simp only [Pi.mul_apply]
  rw [h4',hLL,hLM]
  ring

/-- A quantitative comparison with a supplied reference pairing. The residual
is formed only after complementary Haar integration, with all generated interactions retained. -/
theorem freeMarginalStein_square_error (L M : (S → Vector) →ᴬ[ℝ] ℝ) (b : S → Vector) :
    |_root_.ProbabilityTheory.covariance (fun a=>(L a)^2) (fun a=>(M a)^2) μ-2*(M.contLinear b)^2|≤
      (∫a,(M a)^2 ∂μ)* |freeMarginalResidualMoment n j β α V B S L b L| +
      2* |M.contLinear b| * |freeMarginalResidualMoment n j β α V B S L b M| +
      |freeMarginalResidualMoment n j β α V B S L b (fun a=>L a*(M a)^2)| := by
  rw [freeMarginalStein_square_covariance n j β α V B S hflat hblock L M b]
  have he : 2*(M.contLinear b)^2+(∫a,(M a)^2 ∂μ)*freeMarginalResidualMoment n j β α V B S L b L-
      2*(M.contLinear b)*freeMarginalResidualMoment n j β α V B S L b M-
      freeMarginalResidualMoment n j β α V B S L b (fun a=>L a*(M a)^2)-2*(M.contLinear b)^2=
      (∫a,(M a)^2 ∂μ)*freeMarginalResidualMoment n j β α V B S L b L-
      2*(M.contLinear b)*freeMarginalResidualMoment n j β α V B S L b M-
      freeMarginalResidualMoment n j β α V B S L b (fun a=>L a*(M a)^2) :=by ring
  rw [he]
  have htri (x y z : ℝ) : |x-y-z|≤|x|+|y|+|z| :=by
    calc
      _≤|x-y|+|z| :=by simpa only [Real.norm_eq_abs] using (norm_sub_le (x-y) z)
      _≤|x|+|y|+|z| :=by
        have ht : |x-y|≤|x|+|y| :=by simpa only [Real.norm_eq_abs] using (norm_sub_le x y)
        linarith
  have hh:=htri ((∫a,(M a)^2 ∂μ)*freeMarginalResidualMoment n j β α V B S L b L)
    (2*(M.contLinear b)*freeMarginalResidualMoment n j β α V B S L b M)
    (freeMarginalResidualMoment n j β α V B S L b (fun a=>L a*(M a)^2))
  have hm : 0≤∫a,(M a)^2 ∂μ :=integral_nonneg (fun a=>sq_nonneg (M a))
  simpa [abs_mul,abs_of_nonneg hm] using hh



/-- The explicit residual scales sufficient for a normalized inverse-coupling
error. The inequalities below are hypotheses on the actual generated law;
this reduction does not assert that those estimates have been paid. -/
theorem freeMarginalStein_square_error_scaled (L M : (S → Vector) →ᴬ[ℝ] ℝ)
    (b : S → Vector) (hβ : 0<β) (M₂ K E₂L E₂M E₄ : ℝ)
    (hM₂ : (∫a,(M a)^2 ∂μ)≤M₂/β)
    (hK : |M.contLinear b|≤K/β)
    (hL : |freeMarginalResidualMoment n j β α V B S L b L|≤E₂L/β^2)
    (hM : |freeMarginalResidualMoment n j β α V B S L b M|≤E₂M/β^2)
    (h₄ : |freeMarginalResidualMoment n j β α V B S L b (fun a=>L a*(M a)^2)|≤E₄/β^3) :
    β^2/4* |_root_.ProbabilityTheory.covariance (fun a=>(L a)^2) (fun a=>(M a)^2) μ-2*(M.contLinear b)^2|≤
      (M₂*E₂L+2*K*E₂M+E₄)/(4*β) := by
  have hm0 : 0≤∫a,(M a)^2 ∂μ :=integral_nonneg (fun a=>sq_nonneg (M a))
  have hprod1:=mul_le_mul hM₂ hL (abs_nonneg _) (le_trans hm0 hM₂)
  have hprod2:=mul_le_mul hK hM (abs_nonneg _) (le_trans (abs_nonneg _) hK)
  have he:=freeMarginalStein_square_error n j β α V B S hflat hblock L M b
  calc
    _≤β^2/4*((∫a,(M a)^2 ∂μ)* |freeMarginalResidualMoment n j β α V B S L b L|+
        2* |M.contLinear b| * |freeMarginalResidualMoment n j β α V B S L b M|+
        |freeMarginalResidualMoment n j β α V B S L b (fun a=>L a*(M a)^2)|) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _≤β^2/4*((M₂/β)*(E₂L/β^2)+2*(K/β)*(E₂M/β^2)+E₄/β^3) :=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hprod1,hprod2,h₄]
    _=(M₂*E₂L+2*K*E₂M+E₄)/(4*β) :=by
      field_simp [hβ.ne']



/-- The linear-square covariance retains the actual mean and both residual contacts. -/
theorem freeMarginalStein_linear_square_covariance (L M : (S → Vector) →ᴬ[ℝ] ℝ) (b : S → Vector) :
    _root_.ProbabilityTheory.covariance L (fun a=>(M a)^2) μ=
      2*(M.contLinear b)*(∫a,M a ∂μ)-freeMarginalResidualMoment n j β α V B S L b (fun a=>(M a)^2)+
        (∫a,(M a)^2 ∂μ)*freeMarginalResidualMoment n j β α V B S L b (fun _=>1) := by
  let :=freeMarginalCoordinate_probability n j β α V B hflat hblock S
  have h3:=freeMarginalStein_third n j β α V B S hflat hblock L M M b
  have h1:=freeMarginalStein_mean n j β α V B S hflat hblock L b
  simp only [←pow_two] at h3
  rw [_root_.ProbabilityTheory.covariance_eq_sub
    (freeMarginalCoordinate_memLp n j β α V B hflat hblock S L L.continuous)
    (freeMarginalCoordinate_memLp n j β α V B hflat hblock S (fun a=>(M a)^2) (M.continuous.pow 2))]
  simp only [Pi.mul_apply]
  rw [h1,h3]
  ring

/-- A retained shift contributes its genuine mean term. No mean is set to zero. -/
theorem freeMarginalStein_shift_square_covariance (L M : (S → Vector) →ᴬ[ℝ] ℝ)
    (b : S → Vector) (c : ℝ) :
    _root_.ProbabilityTheory.covariance (fun a=>(L a+c)^2) (fun a=>(M a)^2) μ=
      2*(M.contLinear b)^2+4*c*(M.contLinear b)*(∫a,M a ∂μ)+
        (∫a,(M a)^2 ∂μ)*(freeMarginalResidualMoment n j β α V B S L b L+
          2*c*freeMarginalResidualMoment n j β α V B S L b (fun _=>1))-
        2*(M.contLinear b)*freeMarginalResidualMoment n j β α V B S L b M-
        freeMarginalResidualMoment n j β α V B S L b (fun a=>L a*(M a)^2)-
        2*c*freeMarginalResidualMoment n j β α V B S L b (fun a=>(M a)^2) := by
  let :=freeMarginalCoordinate_probability n j β α V B hflat hblock S
  have hL:=freeMarginalCoordinate_memLp n j β α V B hflat hblock S L L.continuous
  have hL2:=freeMarginalCoordinate_memLp n j β α V B hflat hblock S (fun a=>(L a)^2) (L.continuous.pow 2)
  have hM2:=freeMarginalCoordinate_memLp n j β α V B hflat hblock S (fun a=>(M a)^2) (M.continuous.pow 2)
  have he : (fun a=>(L a+c)^2)=(fun a=>(L a)^2+(2*c)*L a+c^2):=by funext a;ring
  rw [he,_root_.ProbabilityTheory.covariance_add_const_left
    (X:=fun a=>(L a)^2+(2*c)*L a) ((hL2.add (hL.const_mul (2*c))).integrable (by norm_num))]
  change _root_.ProbabilityTheory.covariance ((fun a=>(L a)^2)+(fun a=>(2*c)*L a)) (fun a=>(M a)^2) μ=_
  rw [_root_.ProbabilityTheory.covariance_add_left hL2 (hL.const_mul (2*c)) hM2,
    _root_.ProbabilityTheory.covariance_const_mul_left,
    freeMarginalStein_square_covariance n j β α V B S hflat hblock L M b,
    freeMarginalStein_linear_square_covariance n j β α V B S hflat hblock L M b]
  ring

end MarginalSteinMoments


section PhysicalPlaquetteComparison
open WilsonActionTaylor SU2WilsonBlockIntegration

/-- The original finest Wilson mark under the actual full history law.
The signed cubic is retained, and every eighth moment uses that same law.
The reference may vary continuously with the history, allowing gauge choices. -/
theorem historyPlaquette_signed_remainder_L2 (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (α : ℝ) (V : Field n) (p : Plaquette 4 (scaleIndex n (j+1)))
    (R : C(History n j,Fin 4 → SU2)) (hR : ∀h,holonomy (R h)=1) :
    let v : History n j → Fin 4 → SU2:=fun h i=>finestField n j h (linkAt p i)
    (∫h,(β*potential (holonomy (v h))-
      β*((1/2:ℝ)*‖plaquetteLinear (v h) (R h)‖^2+plaquetteCubic (v h) (R h)))^2
      ∂historyLaw n j β α V)≤
      (5184/β^2)*(∫h,∑i,(β*‖quaternion (v h i)-quaternion (R h i)‖^2)^4
        ∂historyLaw n j β α V) :=by
  let μ:=historyLaw n j β α V
  let : IsProbabilityMeasure μ:=historyLaw_probability n j β α V
  let : Nonempty (History n j):=nonempty_of_isProbabilityMeasure μ
  let v : History n j → Fin 4 → SU2:=fun h i=>finestField n j h (linkAt p i)
  have hv : Continuous v:=by
    apply continuous_pi
    intro i
    exact (continuous_apply (linkAt p i)).comp (continuous_finestField n j)
  have hL:=continuous_plaquetteLinear.comp (hv.prodMk R.continuous)
  simp only [Function.comp_def] at hL
  have hC:=continuous_plaquetteCubic.comp (hv.prodMk R.continuous)
  simp only [Function.comp_def] at hC
  have hP : Continuous (fun h=>potential (holonomy (v h))) :=by
    apply potential.continuous.comp
    exact ((((continuous_apply 0).comp hv).mul ((continuous_apply 1).comp hv)).mul
      ((continuous_apply 2).comp hv).inv).mul ((continuous_apply 3).comp hv).inv
  have hI : Integrable (fun h=>(β*potential (holonomy (v h))-
      β*((1/2:ℝ)*‖plaquetteLinear (v h) (R h)‖^2+plaquetteCubic (v h) (R h)))^2) μ:=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      (((continuous_const.mul hP).sub (continuous_const.mul
        ((continuous_const.mul (hL.norm.pow 2)).add hC))).pow 2)
  have hD (i : Fin 4) : Continuous (fun h=>(β*‖quaternion (v h i)-quaternion (R h i)‖^2)^4):=
    (continuous_const.mul (((continuous_quaternion.comp ((continuous_apply i).comp hv)).sub
      (continuous_quaternion.comp ((continuous_apply i).comp R.continuous))).norm.pow 2)).pow 4
  have hsum := continuous_finsetSum Finset.univ (fun i _ => hD i)
  have hJ : Integrable (fun h=>(5184/β^2)*∑i,(β*‖quaternion (v h i)-quaternion (R h i)‖^2)^4) μ:=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      (continuous_const.mul hsum)
  have ht:=integral_mono hI hJ (fun h=>scaled_signed_remainder_sq_le_eighth (v h) (R h) (hR h) hβ)
  simpa only [integral_const_mul] using ht


end PhysicalPlaquetteComparison

end IndependentReference

#print axioms historyPlaquette_signed_remainder_L2
#print axioms relativeDensity_eq_freeReferenceIntegral
#print axioms integral_freeMarginalWeight
#print axioms freeMarginalCost_hessian
#print axioms freeMarginalSteinResidual_eq
#print axioms freeMarginalStein_shift_square_covariance
#print axioms freeMarginalStein_square_error_scaled

#print axioms freeEnergy_lower_iff_coordinate
#print axioms freeEnergy_lower_iff_source
#print axioms hasDerivAt_generatedFreeEnergy_profile_deriv
#print axioms gauge_profile_ward
#print axioms frequently_negative_of_susceptibilityDifference_neg
#print axioms curvature_coercivity_requires_susceptibility

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
