import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegionalResponse
import Mettapedia.ProbabilityTheory.ExponentialTiltEntropy

/-!
# Upper response of the actual averaged Wilson free energy

The complete physical-history Haar law, every generated interaction and
every normalized-kernel factor remain. Simultaneous colour conjugation
pays the odd Cartan source before an absolute value is taken. The resulting
nonlinear upper bound has coefficient s=alpha*beta, independently of volume
and finite integration depth, at every retained Cartan angle.

The genuine second derivative also has upper bound s times link counting
mass: the exact score covariance has its nonpositive sign. These are upper
bounds. They neither give the positive curvature-relative lower reserve
nor bound discarded correlations or local bad-region activities.

For arbitrary retained SU(2) fields the exact variational slack is also
identified with the genuine, finite KL divergence between their actual
full-history posteriors. Its orientation is reference posterior relative
to target posterior. A free-energy lower bound requires an upper bound on
this slack; nonnegativity alone gives the opposite direction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Finset
open scoped Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedResponseBounds
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedPaths SU2WilsonAveragedBlock SU2WilsonAveragedHessian
open SU2WilsonAveragedKernel
open SU2WilsonAveragedCartanJets
open SU2WilsonAveragedLaplace SU2WilsonAveragedRelativeEntropy
open WilsonBlockElimination CompactTransferGap

theorem generatedFreeEnergy_profile_even (n j : ℕ) (β α : ℝ)
    (a : Link 4 n → ℝ) (t : ℝ) :
    generatedFreeEnergy n j β α (profileField n a (-t))=
      generatedFreeEnergy n j β α (profileField n a t):=by
  have h:=SU2WilsonAveragedLimit.generatedFreeEnergy_gauge n j β α
    (fun _=>SU2WilsonAveragedRegionalResponse.Conjugation.cartanFlipper) (profileField n a t)
  rw [SU2WilsonAveragedRegionalResponse.Conjugation.cartanFlipper_profile] at h
  exact h

private lemma exp_pair_lower (A B C : ℝ) (h : 2*C≤A+B) :
    2*Real.exp C≤Real.exp A+Real.exp B:=by
  have hA:=Real.add_one_le_exp (A-C)
  have hB:=Real.add_one_le_exp (B-C)
  have hh : 2≤Real.exp (A-C)+Real.exp (B-C):=by linarith only [h,hA,hB]
  have hh:=mul_le_mul_of_nonneg_left hh (Real.exp_pos C).le
  have heA : Real.exp C*Real.exp (A-C)=Real.exp A:=by rw [←Real.exp_add];congr 1;ring
  have heB : Real.exp C*Real.exp (B-C)=Real.exp B:=by rw [←Real.exp_add];congr 1;ring
  rw [mul_add,heA,heB,mul_comm] at hh
  exact hh

private lemma mean_re_le {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    (mean U l).re≤1:=by
  have h:=abs_real_inner_le_norm (mean U l) (1:ℍ)
  rw [SU2WilsonAveragedHessian.inner_right_one,norm_one,mul_one] at h
  exact (le_abs_self _).trans (h.trans (norm_mean_le U l))

private lemma phase_pair_sum {ι : Type*} [Fintype ι] (k t : ℝ) (a r v : ι → ℝ) :
    k * (∑ l, ((Real.cos (t*a l)-1)*r l + Real.sin (t*a l)*v l)) +
    k * (∑ l, ((Real.cos (-t*a l)-1)*r l + Real.sin (-t*a l)*v l)) =
      2*k * ∑ l, (Real.cos (t*a l)-1)*r l := by
  rw [← mul_add, ← sum_add_distrib, mul_comm 2 k, mul_assoc k 2, mul_sum (a := (2 : ℝ))]
  refine congrArg (fun z : ℝ => k*z) (sum_congr rfl ?_)
  intro l _
  simp only [neg_mul, Real.cos_neg, Real.sin_neg]
  ring

lemma phaseSource_pair_exp_lower (n j : ℕ) (β α : ℝ) (hs : 0≤α*β)
    (a : Link 4 n → ℝ) (t : ℝ) (h : History n j) :
    2*Real.exp (-(α*β)*∑l : Link 4 n,(1-Real.cos (t*a l)))≤
      Real.exp (phaseSource n j β α a t h)+Real.exp (phaseSource n j β α a (-t) h):=by
  apply exp_pair_lower
  have he : phaseSource n j β α a t h+phaseSource n j β α a (-t) h=
      2*(α*β)*∑l : Link 4 n,(Real.cos (t*a l)-1)*(mean (coarsestField n j h) l).re:=by
    have hsum := phase_pair_sum (α*β) t a (fun l => (mean (coarsestField n j h) l).re)
      (fun l => (mean (coarsestField n j h) l).imI)
    exact hsum
  have hl : (∑l : Link 4 n,(Real.cos (t*a l)-1))≤
      ∑l : Link 4 n,(Real.cos (t*a l)-1)*(mean (coarsestField n j h) l).re:=by
    apply sum_le_sum
    intro l _
    have hh:=mul_le_mul_of_nonpos_left (mean_re_le (coarsestField n j h) l)
      (by linarith [Real.cos_le_one (t*a l)] : Real.cos (t*a l)-1≤0)
    simpa only [mul_one] using hh
  rw [he]
  have he' : 2*(-(α*β)*∑l : Link 4 n,(1-Real.cos (t*a l)))=
      2*(α*β)*∑l : Link 4 n,(Real.cos (t*a l)-1):=by
    simp only [sum_sub_distrib,sum_const]
    ring
  rw [he']
  exact mul_le_mul_of_nonneg_left hl (by positivity)

lemma phase_moment_actual (n j : ℕ) (β α : ℝ) (a : Link 4 n → ℝ) (t : ℝ) :
    (∫h,Real.exp (phaseSource n j β α a t h) ∂historyLaw n j β α 1)=
      Real.exp (-generatedFreeEnergy n j β α (profileField n a t)):=by
  rw [←retainedSource_profile,integral_source_actual]
  unfold generatedFreeEnergy
  rw [neg_neg,Real.exp_log (div_pos (relativeDensity_pos n j β α _) (relativeDensity_pos n j β α _))]

/-- An unrestricted finite-temperature upper bound for the actual
generated free energy. No small-chart or collar hypothesis is imposed. -/
theorem generatedFreeEnergy_profile_upper (n j : ℕ) (β α : ℝ) (hs : 0≤α*β)
    (a : Link 4 n → ℝ) (t : ℝ) :
    generatedFreeEnergy n j β α (profileField n a t)≤
      (α*β)*∑l : Link 4 n,(1-Real.cos (t*a l)):=by
  let μ:=historyLaw n j β α 1
  have hP:=IntegralKernel.integrable_continuous_fun μ (phaseSource n j β α a t).continuous.rexp
  have hN:=IntegralKernel.integrable_continuous_fun μ (phaseSource n j β α a (-t)).continuous.rexp
  have hh:=integral_mono (integrable_const (μ := μ)
    (2*Real.exp (-(α*β)*∑l : Link 4 n,(1-Real.cos (t*a l))))) (hP.add hN)
      (phaseSource_pair_exp_lower n j β α hs a t)
  simp only [Pi.add_apply] at hh
  rw [integral_add hP hN] at hh
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  change 2*Real.exp (-(α*β)*∑l : Link 4 n,(1-Real.cos (t*a l)))≤
    (∫h,Real.exp (phaseSource n j β α a t h) ∂historyLaw n j β α 1)+
      (∫h,Real.exp (phaseSource n j β α a (-t) h) ∂historyLaw n j β α 1) at hh
  rw [phase_moment_actual,phase_moment_actual,generatedFreeEnergy_profile_even] at hh
  have he : Real.exp (-(α*β)*∑l : Link 4 n,(1-Real.cos (t*a l)))≤
      Real.exp (-generatedFreeEnergy n j β α (profileField n a t)):=by linarith only [hh]
  have h:=Real.exp_le_exp.mp he
  linarith only [h]

/-- The exact gauge identity can be used before this upper estimate.
The right side remains link mass modulo the chosen gauge, not a claimed
volume-independent Maxwell-relative norm. -/
theorem generatedFreeEnergy_profile_upper_gauge (n j : ℕ) (β α : ℝ) (hs : 0≤α*β)
    (a : Link 4 n → ℝ) (φ : Site 4 n → ℝ) (t : ℝ) :
    generatedFreeEnergy n j β α (profileField n a t)≤
      (α*β)*∑l : Link 4 n,(1-Real.cos (t*(a+WilsonMaxwellBlock.gradient φ) l)):=by
  rw [←generatedFreeEnergy_profile_add_gradient n j β α a φ t]
  exact generatedFreeEnergy_profile_upper n j β α hs _ t

lemma phaseContact_le_mass (n j : ℕ) (a : Link 4 n → ℝ) (t : ℝ) (h : History n j) :
    phaseContact n j a t h≤∑l : Link 4 n,(a l)^2:=by
  apply sum_le_sum
  intro l _
  have hp:=(le_abs_self (pairing (cartanHom (Circle.exp (t*a l)))
    (mean (coarsestField n j h) l))).trans
    ((SU2WilsonAveragedKernel.abs_pairing_le _ _).trans (norm_mean_le (coarsestField n j h) l))
  rw [pairing_cartan_exp] at hp
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg (a l))).trans_eq (mul_one _)

/-- The full contact-minus-variance Hessian has an order-s upper bound.
Its negative variance is not estimated by an absolute s-squared envelope. -/
theorem generatedFreeEnergy_profile_deriv2_upper (n j : ℕ) (β α : ℝ) (hs : 0≤α*β)
    (a : Link 4 n → ℝ) (t : ℝ) :
    deriv (deriv (fun r=>generatedFreeEnergy n j β α (profileField n a r))) t≤
      (α*β)*∑l : Link 4 n,(a l)^2:=by
  have he:=(hasDerivAt_generatedFreeEnergy_profile_deriv n j β α a t).deriv
  rw [he]
  let M : C(History n j,ℝ):=ContinuousMap.const _ (∑l : Link 4 n,(a l)^2)
  have hc:=expectation_mono (historyMeasure n j) (phaseWeight n j β α a t)
    (phaseContact n j a t) M (phaseWeight_pos n j β α a t)
      (phaseContact_le_mass n j a t)
  have hM : expectation (historyMeasure n j) (phaseWeight n j β α a t) M=
      ∑l : Link 4 n,(a l)^2:=by
    unfold expectation
    simp only [M,ContinuousMap.const_apply,integral_mul_const]
    exact mul_div_cancel_left₀ _ (partition_pos _ _ (phaseWeight_pos n j β α a t)).ne'
  rw [hM] at hc
  have hv:=covariance_self_nonneg (historyMeasure n j) (phaseWeight n j β α a t)
    (phaseScore n j a t) (phaseWeight_pos n j β α a t)
  nlinarith [mul_le_mul_of_nonneg_left hc hs,mul_nonneg (sq_nonneg (α*β)) hv]

theorem susceptibilityDifference_upper (n j : ℕ) (β α : ℝ) (hs : 0≤α*β)
    (a : Link 4 n → ℝ) :
    susceptibilityDifference n j β α a≤(α*β)*∑l : Link 4 n,(a l)^2:=by
  rw [←deriv2_profile]
  exact generatedFreeEnergy_profile_deriv2_upper n j β α hs a 0

/-- Changing the retained field tilts the same full physical-history law.
Every generated density and its field-dependent normalization remains. -/
theorem historyLaw_tilted_source (n j : ℕ) (β α : ℝ) (V B : Field n) :
    historyLaw n j β α V=(historyLaw n j β α B).tilted
      (fun h=>retainedSource n j β α V B h):=by
  have hi : Integrable (fun h=>Real.exp (Real.log (historyWeight n j β α B h)))
      (historyMeasure n j):=by
    simpa only [Real.exp_log (historyWeight_pos n j β α B _)] using
      IntegralKernel.integrable_continuous_fun (historyMeasure n j) (historyWeight n j β α B).continuous
  rw [historyLaw,historyLaw,
    normalizedLaw_eq_tilted_log _ _ (historyWeight_pos n j β α V),
    normalizedLaw_eq_tilted_log _ _ (historyWeight_pos n j β α B),tilted_tilted hi]
  congr 1
  funext h
  rw [historyWeight_source n j β α V B]
  simp only [Real.log_mul (historyWeight_pos n j β α B h).ne' (Real.exp_pos _).ne',
    Real.log_exp,Pi.add_apply]

theorem klDiv_historyLaw_ne_top (n j : ℕ) (β α : ℝ) (V B : Field n) :
    InformationTheory.klDiv (historyLaw n j β α B) (historyLaw n j β α V)≠⊤:=by
  have hF:=IntegralKernel.integrable_continuous_fun (historyLaw n j β α B)
    (retainedSource n j β α V B).continuous
  have hE:=IntegralKernel.integrable_continuous_fun (historyLaw n j β α B)
    (retainedSource n j β α V B).continuous.rexp
  rw [historyLaw_tilted_source n j β α V B]
  exact Mettapedia.ProbabilityTheory.ExponentialTiltEntropy.klDiv_tilted_ne_top
    (historyLaw n j β α B) (retainedSource n j β α V B) hF hE

/-- Exact finite-variation identity at every pair of retained backgrounds.
The actual posterior source mean and KL divergence are both retained. -/
theorem freeEnergy_difference_eq_source_mean_sub_klDiv (n j : ℕ) (β α : ℝ) (V B : Field n) :
    generatedFreeEnergy n j β α V-generatedFreeEnergy n j β α B=
      -(∫h,retainedSource n j β α V B h ∂historyLaw n j β α B)-
        (InformationTheory.klDiv (historyLaw n j β α B) (historyLaw n j β α V)).toReal:=by
  have hF:=IntegralKernel.integrable_continuous_fun (historyLaw n j β α B)
    (retainedSource n j β α V B).continuous
  have hE:=IntegralKernel.integrable_continuous_fun (historyLaw n j β α B)
    (retainedSource n j β α V B).continuous.rexp
  have h:=Mettapedia.ProbabilityTheory.ExponentialTiltEntropy.klDiv_tilted_toReal
    (historyLaw n j β α B) (retainedSource n j β α V B) hF hE
  rw [←historyLaw_tilted_source n j β α V B,integral_source_actual] at h
  have he : Real.log (relativeDensity n j β α V/relativeDensity n j β α B)=
      -generatedFreeEnergy n j β α V+generatedFreeEnergy n j β α B:=by
    unfold generatedFreeEnergy
    rw [Real.log_div (relativeDensity_pos n j β α V).ne' (relativeDensity_pos n j β α B).ne',
      Real.log_div (relativeDensity_pos n j β α V).ne' (relativeDensity_pos n j β α 1).ne',
      Real.log_div (relativeDensity_pos n j β α B).ne' (relativeDensity_pos n j β α 1).ne']
    ring
  rw [he] at h
  linarith only [h]

theorem freeEnergy_eq_source_mean_sub_klDiv (n j : ℕ) (β α : ℝ) (V : Field n) :
    generatedFreeEnergy n j β α V=
      -(∫h,retainedSource n j β α V 1 h ∂historyLaw n j β α 1)-
        (InformationTheory.klDiv (historyLaw n j β α 1) (historyLaw n j β α V)).toReal:=by
  have h:=freeEnergy_difference_eq_source_mean_sub_klDiv n j β α V 1
  simpa only [generatedFreeEnergy,div_self (relativeDensity_pos n j β α 1).ne',
    Real.log_one,neg_zero,sub_zero] using h

/-- Finite gauge changes have an exact source--entropy cancellation.
The posterior KL term is not silently replaced by a curvature energy. -/
theorem gauge_source_entropy_balance (n j : ℕ) (β α : ℝ) (B : Field n)
    (g : Site 4 n → SU2) :
    (InformationTheory.klDiv (historyLaw n j β α B)
      (historyLaw n j β α (gaugeAct g B))).toReal=
        -(∫h,retainedSource n j β α (gaugeAct g B) B h ∂historyLaw n j β α B):=by
  have h:=freeEnergy_difference_eq_source_mean_sub_klDiv n j β α (gaugeAct g B) B
  rw [SU2WilsonAveragedLimit.generatedFreeEnergy_gauge,sub_self] at h
  linarith only [h]

theorem freeEnergy_upper_source_mean (n j : ℕ) (β α : ℝ) (V : Field n) :
    generatedFreeEnergy n j β α V≤
      -(∫h,retainedSource n j β α V 1 h ∂historyLaw n j β α 1):=by
  rw [freeEnergy_eq_source_mean_sub_klDiv]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- The exact additional entropy inequality required for a proposed lower
barrier. This equivalence supplies no estimate of the KL term. -/
theorem freeEnergy_lower_iff_klDiv_upper (n j : ℕ) (β α c : ℝ) (V : Field n) :
    c≤generatedFreeEnergy n j β α V ↔
      (InformationTheory.klDiv (historyLaw n j β α 1) (historyLaw n j β α V)).toReal≤
        -(∫h,retainedSource n j β α V 1 h ∂historyLaw n j β α 1)-c:=by
  rw [freeEnergy_eq_source_mean_sub_klDiv]
  constructor <;> intro h <;> linarith only [h]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedResponseBounds
