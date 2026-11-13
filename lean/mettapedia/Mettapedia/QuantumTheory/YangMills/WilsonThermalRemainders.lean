/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CompactGibbsPolynomialMoments
import Mettapedia.QuantumTheory.YangMills.WilsonConvexCompletion
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentChartMargin

/-!
# Local thermal Taylor remainders under actual Wilson conditionals

For the primitive Wilson conditional, including its normalized averaged
kernel and logarithmic Haar density, local even moments are bounded by
M_k/beta^k around a constrained minimum. Here

  M_k = product_{j<k}(3*W+2*j+1)*(2/centerGap)^k,
  W = WilsonConditionalCenter.centerWeightMass.

All constants precede volume and retained background. On the fixed
calibratedRadius chart and for beta >= centerThreshold(p), the actual
minimum obeys the existing C*p/sqrt(beta) bound. Thus every local
Hamiltonian factor, including each Haar term, has a genuine cubic Taylor
remainder R_f with

  E R_f^2 <= C_R*(1+p)^6/beta,
  sqrt(E R_f^2) <= sqrt(C_R)*(1+p)^3/sqrt(beta).

The constant C_R is defined below. The constant, linear and quadratic
Taylor jets remain in the exact factor decomposition. No extensive
supremum replaces the local moment, and all expectations use the same
normalized actual conditional law.

The sourced current specialization retains the specified first regular
Wilson integral as its prior, both normalized kernels, the frozen first
region/cutoff/exterior, and the actual reference-source tilt. Its fixed
chart has gap beta*lambda/16 and moments with constants
product_{j<k}(3*W_s+2*j+1)*(16/lambda)^k. The reference index is not actual
nonlinear integration depth. These results do not compare regional
normalizers, pay exact source minimum shifts or full-Haar chart
complements, or preserve a contract through arbitrary histories.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonThermalRemainders
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedResolvent SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonConditionalKinetic WilsonConditionalCenter WilsonConvexCompletion
open Mettapedia.ProbabilityTheory LocalConvexity
open Mettapedia.Analysis.QuadraticCompletion
namespace Moments
open CompactGibbsPolynomialMoments

def momentBudget (k : ℕ) : ℝ := budget (3*centerWeightMass) k*(2/centerGap)^k

lemma momentBudget_nonneg (k : ℕ) : 0≤momentBudget k := by
  unfold momentBudget
  exact mul_nonneg (budget_nonneg (by positivity [centerWeightMass_pos]) k)
    (pow_nonneg (by positivity [centerGap_pos]) _)

theorem coordinate_centered_moment {α β p : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (b : Tangent n) (hb : ‖b‖≤calibratedRadius)
    (hmin : IsMinOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius) b)
    (o : RootIndex n) (k : ℕ) :
    (∫A,‖A o-b o‖^(2*k) ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
      (fun A=>-hamiltonian n β α V A)))≤momentBudget k/β^k := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hs (i : RootIndex n) : 0≤weight n o i:=(Real.exp_pos _).le
  have hs1 (i : RootIndex n) : weight n o i≤1:=Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr centerRate_pos.le) dist_nonneg)
  have hself : weight n o o=1:=by simp [weight]
  have h:=coordinate_power_moment_at_min calibratedRadius_pos
    WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius
    (show 0<β*centerGap/2 by positivity [centerGap_pos])
    (hamiltonian n β α V)
    (fun A hA=>contDiffAt_hamiltonian n β α V A (by norm_num : (0:ℝ)≤1/66) le_rfl
      (fun i=>(norm_le_pi_norm A i).trans hA.le))
    b hb hmin (weight n o) hs hs1 o hself
    (fun A hA v=>hamiltonian_weighted_hessian n hα4 hα8 hp hβ hlarge V A v
      (fun i=>(norm_le_pi_norm A i).trans hA) hV o) k
  have hD : dimension (δ:=Fin 3) (weight n o)≤3*centerWeightMass := by
    simpa only [dimension,Fintype.card_fin,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left (centerWeight_mass_le n o) (show (0:ℝ)≤3 by norm_num)
  have hc:=div_le_div_of_nonneg_right (budget_mono (dimension_nonneg _) hD k)
    (pow_nonneg (show 0≤β*centerGap/2 by positivity [centerGap_pos]) k)
  apply h.trans (hc.trans_eq _)
  unfold momentBudget
  simp only [div_pow,mul_pow]
  field_simp [hβ0.ne',centerGap_pos.ne']

end Moments
open Moments

private lemma sixth_add_bound {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x+y‖^6≤64*(‖x‖^6+‖y‖^6) := by
  have hh : ‖x+y‖≤2*max ‖x‖ ‖y‖:=
    (norm_add_le x y).trans (by linarith [le_max_left ‖x‖ ‖y‖,le_max_right ‖x‖ ‖y‖])
  have hpow:=pow_le_pow_left₀ (norm_nonneg (x+y)) hh 6
  have hm : (max ‖x‖ ‖y‖)^6≤‖x‖^6+‖y‖^6 := by
    rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg x) 6)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg y) 6)
  rw [mul_pow] at hpow
  norm_num only [show (2:ℝ)^6=64 by norm_num] at hpow
  nlinarith only [hpow,hm]

private lemma pi_sixth_le_sum {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (A : ι→E) : ‖A‖^6≤∑i,‖A i‖^6 := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let :=h
    have hA : A=0:=Subsingleton.elim _ _
    rw [hA]
    simp
  | inr h =>
    obtain ⟨i,hi,he⟩:=Finset.exists_mem_eq_sup univ univ_nonempty (fun i=>‖A i‖₊)
    have hn : ‖A‖=‖A i‖:=by simp only [Pi.norm_def,he,coe_nnnorm]
    rw [hn]
    exact single_le_sum (fun j _=>pow_nonneg (norm_nonneg (A j)) 6) (mem_univ i)

def sixthBudget : ℝ := 64*(momentBudget 3+centerConstant^6)
lemma sixthBudget_pos : 0<sixthBudget := by
  unfold sixthBudget
  positivity [momentBudget_nonneg 3,centerConstant_pos]

theorem coordinate_sixth_moment {α β p : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : centerThreshold p≤β)
    (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (o : RootIndex n) :
    (∫A,‖A o‖^6 ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
      (fun A=>-hamiltonian n β α V A)))≤sixthBudget*(1+p)^6/β^3 := by
  have hβ1 : 1≤β:=(le_max_left _ _).trans hβ
  have hβ0 : 0<β:=by linarith only [hβ1]
  have hlarge : thermalThreshold 4 p≤β:=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  obtain ⟨b,hb,hb2,hstat,hmin⟩:=exists_interior_center p hp hβ hα4 hα8 n V hV
  have hbball : ‖b‖≤calibratedRadius:=
    ((pi_norm_le_iff_of_nonneg (div_nonneg calibratedRadius_pos.le (by norm_num) : 0≤calibratedRadius/2)).mpr hb2).trans
      (by linarith only [calibratedRadius_pos])
  let μ:=(volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
    (fun A=>-hamiltonian n β α V A)
  have hc : ContinuousOn (hamiltonian n β α V) (Metric.closedBall 0 calibratedRadius):=
    fun A hA=>(contDiffAt_hamiltonian n β α V A calibratedRadius_pos.le (min_le_left _ _)
      (fun i=>(norm_le_pi_norm A i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA))).continuousAt.continuousWithinAt
  let hprob : IsProbabilityMeasure μ:=by
    dsimp only [μ]
    rw [LogConcave.volume_restrict_closedBall_eq_ball _ calibratedRadius_pos.ne']
    exact LogConcave.ball_tilted_probability _ calibratedRadius_pos hc
  have hcenter:=coordinate_centered_moment hα4 hα8 hp hβ1 hlarge n V hV b hbball hmin o 3
  have hT : Integrable (fun A : Tangent n=>‖A o-b o‖^6) μ:=
    ((LogConcave.memLp_tilted_compact volume (fun A=>-hamiltonian n β α V A) _
      (by fun_prop) (isCompact_closedBall _ _) 1).integrable le_rfl)
  have hi : (∫A,‖A o‖^6 ∂μ)≤64*((∫A,‖A o-b o‖^6 ∂μ)+‖b o‖^6) := by
    have hc : (∫_A : Tangent n,‖b o‖^6 ∂μ)=‖b o‖^6:=by simp
    rw [←hc,←integral_add hT (integrable_const _),←integral_const_mul]
    apply integral_mono
      ((LogConcave.memLp_tilted_compact volume (fun A=>-hamiltonian n β α V A) _
        (by fun_prop) (isCompact_closedBall _ _) 1).integrable le_rfl)
      ((hT.add (integrable_const _)).const_mul _)
    intro A
    change ‖A o‖^6≤64*(‖A o-b o‖^6+‖b o‖^6)
    simpa only [sub_add_cancel] using sixth_add_bound (A o-b o) (b o)
  have hb6:=pow_le_pow_left₀ (norm_nonneg (b o)) (hb o) 6
  have hsqrt : (Real.sqrt β)^6=β^3:=by
    rw [show (6:ℕ)=2*3 by norm_num,pow_mul,Real.sq_sqrt hβ0.le]
  rw [mul_pow,div_pow,hsqrt] at hb6
  have hboth : (∫A,‖A o‖^6 ∂μ)≤64*(momentBudget 3+centerConstant^6*p^6)/β^3 := by
    have hh:=mul_le_mul_of_nonneg_left (add_le_add hcenter hb6) (show (0:ℝ)≤64 by norm_num)
    exact hi.trans (by convert! hh using 1;ring)
  have hp1 : 1≤(1+p)^6:=one_le_pow₀ (by linarith only [hp])
  have hpp : p^6≤(1+p)^6:=pow_le_pow_left₀ hp (by linarith) 6
  apply hboth.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg hβ0.le 3)
  unfold sixthBudget
  have h1:=mul_le_mul_of_nonneg_left hp1 (momentBudget_nonneg 3)
  have h2:=mul_le_mul_of_nonneg_left hpp (pow_nonneg centerConstant_pos.le 6)
  nlinarith only [h1,h2]

private lemma memLp_continuousOn {n : ℕ} (H F : Tangent n→ℝ) {K : Set (Tangent n)}
    (hK : IsCompact K) (hF : ContinuousOn F K) (p : ENNReal) :
    MemLp F p ((volume.restrict K).tilted (fun A=>-H A)) := by
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hF
  apply MemLp.of_bound ((hF.aestronglyMeasurable hK.measurableSet).mono_ac
    (tilted_absolutelyContinuous _ _)) C
  apply (tilted_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem hK.measurableSet] with A hA
  exact hC A hA

def factorRemainder (n : ℕ) (β α : ℝ) (V : Link 4 n→SU2) (f : Index n)
    (A : Tangent n) : ℝ := remainder (localTerm n β α V f) (restriction n f A)

lemma factorRemainder_continuousOn (n : ℕ) (β α : ℝ) (V : Link 4 n→SU2) (f : Index n) :
    ContinuousOn (factorRemainder n β α V f) (Metric.closedBall 0 calibratedRadius) := by
  intro A hA
  have hn : ‖A‖≤calibratedRadius:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
  have hx : ‖restriction n f A‖<1:=
    ((restriction_norm n f A).trans hn).trans_lt ((min_le_left _ _).trans_lt (by norm_num : (1/66:ℝ)<1))
  exact ((remainder_smoothAt _ (localTerm_smooth n β α V f _ hx)).continuousAt.comp
    (restriction n f).continuous.continuousAt).continuousWithinAt

lemma factorRemainder_bound {α β : ℝ} (hα4 : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n : ℕ) (V : Link 4 n→SU2) (f : Index n) (A : Tangent n) (hA : ‖A‖≤calibratedRadius) :
    |factorRemainder n β α V f A|≤β*localThirdBudget*‖restriction n f A‖^3 := by
  let x:=restriction n f A
  have hx : ‖x‖≤calibratedRadius:=(restriction_norm n f A).trans hA
  have hh:=remainder_jets (localTerm n β α V f) (norm_nonneg x)
    (mul_nonneg (by linarith only [hβ]) localThirdBudget_pos.le)
    (fun y hy=>localTerm_smooth n β α V f y
      ((hy.trans hx).trans_lt ((min_le_left _ _).trans_lt (by norm_num : (1/66:ℝ)<1))))
    (fun y hy=>localTerm_third n hβ (by linarith only [hα4]) hα8 (min_le_left _ _) V f y
      (hy.trans hx)) le_rfl 0 (by norm_num)
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.sub_zero,factorRemainder,x] using hh

lemma factorRemainder_square_bound {α β : ℝ} (hα4 : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n : ℕ) (V : Link 4 n→SU2) (f : Index n) (A : Tangent n) (hA : ‖A‖≤calibratedRadius) :
    (factorRemainder n β α V f A)^2≤
      (β*localThirdBudget)^2*(∑i : support n f,‖A i.val‖^6) := by
  have h:=(sq_le_sq₀ (abs_nonneg (factorRemainder n β α V f A))
    (by positivity [localThirdBudget_pos] : 0≤β*localThirdBudget*‖restriction n f A‖^3)).mpr
      (factorRemainder_bound hα4 hα8 hβ n V f A hA)
  rw [sq_abs,mul_pow,←pow_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pi_sixth_le_sum (restriction n f A)) (sq_nonneg _))

def remainderBudget : ℝ := 33*localThirdBudget^2*sixthBudget
lemma remainderBudget_pos : 0<remainderBudget := by
  unfold remainderBudget
  positivity [localThirdBudget_pos,sixthBudget_pos]

theorem factorRemainder_square_mean {α β p : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : centerThreshold p≤β)
    (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (f : Index n) :
    (∫A,(factorRemainder n β α V f A)^2
      ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun A=>-hamiltonian n β α V A)))≤remainderBudget*(1+p)^6/β := by
  have hβ1 : 1≤β:=(le_max_left _ _).trans hβ
  have hβ0 : 0<β:=by linarith only [hβ1]
  let μ:=(volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
    (fun A=>-hamiltonian n β α V A)
  have hi (i : support n f) : Integrable (fun A : Tangent n=>‖A i.val‖^6) μ:=
    ((LogConcave.memLp_tilted_compact volume (fun A=>-hamiltonian n β α V A) _
      (by fun_prop) (isCompact_closedBall _ _) 1).integrable le_rfl)
  have hsum : Integrable (fun A : Tangent n=>∑i : support n f,‖A i.val‖^6) μ:=
    integrable_finsetSum _ (fun i _=>hi i)
  have hR : Integrable (fun A=>factorRemainder n β α V f A^2) μ:=
    (memLp_continuousOn _ _ (isCompact_closedBall _ _)
      ((factorRemainder_continuousOn n β α V f).pow 2) 1).integrable le_rfl
  have hh : (∫A,factorRemainder n β α V f A^2 ∂μ)≤
      (β*localThirdBudget)^2*(∫A,∑i : support n f,‖A i.val‖^6 ∂μ) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hR (hsum.const_mul _)
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with A hA
    exact factorRemainder_square_bound hα4 hα8 hβ1 n V f A
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA)
  rw [integral_finsetSum _ (fun i _=>hi i)] at hh
  have hmoment : (∑i : support n f,∫A : Tangent n,‖A i.val‖^6 ∂μ)≤
      33*(sixthBudget*(1+p)^6/β^3) := by
    calc
      _≤∑_i : support n f,sixthBudget*(1+p)^6/β^3:=
        sum_le_sum (fun i _=>coordinate_sixth_moment hα4 hα8 hp hβ n V hV i.val)
      _=(Fintype.card (support n f):ℝ)*(sixthBudget*(1+p)^6/β^3):=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast (show Fintype.card (support n f)≤33 by simpa only [Fintype.card_coe] using support_card n f))
        (by positivity [sixthBudget_pos])
  apply hh.trans
  have h:=mul_le_mul_of_nonneg_left hmoment (sq_nonneg (β*localThirdBudget))
  convert! h using 1
  unfold remainderBudget
  field_simp [hβ0.ne']

theorem factorRemainder_memLp (n : ℕ) (β α : ℝ) (V : Link 4 n→SU2) (f : Index n) :
    MemLp (factorRemainder n β α V f) 2
      ((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun A=>-hamiltonian n β α V A)) :=
  memLp_continuousOn _ _ (isCompact_closedBall _ _) (factorRemainder_continuousOn n β α V f) 2

theorem factorRemainder_L2 {α β p : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : centerThreshold p≤β)
    (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (f : Index n) :
    Real.sqrt (∫A,(factorRemainder n β α V f A)^2
      ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun A=>-hamiltonian n β α V A)))≤
      Real.sqrt remainderBudget*(1+p)^3/Real.sqrt β := by
  have hβ0 : 0<β:=lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hβ)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have he : (Real.sqrt remainderBudget*(1+p)^3/Real.sqrt β)^2=
      remainderBudget*(1+p)^6/β := by
    rw [div_pow,mul_pow,Real.sq_sqrt remainderBudget_pos.le,Real.sq_sqrt hβ0.le,←pow_mul]
  rw [he]
  exact factorRemainder_square_mean hα4 hα8 hp hβ n V hV f

namespace Current
open CompactGibbsPolynomialMoments WilsonCurrentChartMargin
open WilsonConditionalReference (referenceWeight referenceForceBudget)

def momentBudget (k : ℕ) : ℝ := budget (3*sourceWeightMass) k*
  (16/WilsonComplementaryReserve.conditionalRate)^k

lemma momentBudget_nonneg (k : ℕ) : 0≤momentBudget k := by
  unfold momentBudget
  exact mul_nonneg (budget_nonneg (by positivity [sourceWeightMass_pos]) k)
    (pow_nonneg (by positivity [WilsonComplementaryReserve.conditionalRate_pos]) k)

theorem source_coordinate_even_moment {p t : ℝ} (hp : 0≤p) (ht0 : 0≤t)
    (ht : t≤WilsonKineticResponse.sourceRate)
    (R : WilsonRegularCovariance.Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8) (V : Link 4 n→SU2)
    (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : couplingThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (b : Tangent n) (hb : ‖b‖≤enclosingRadius)
    (hmin : IsMinOn (currentSource R hn (α*R.β) V j T t) (Metric.closedBall 0 enclosingRadius) b)
    (o : RootIndex n) (k : ℕ) :
    (∫B,‖B o-b o‖^(2*k) ∂((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted
      (fun B=>-currentSource R hn (α*R.β) V j T t B)))≤momentBudget k/R.β^k := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have haux:=auxiliary_dominates hp hβ
  have hscale:=auxiliary_scale hβ0
  have hT:=auxiliary_threshold ((le_max_left _ _).trans hβ)
  have hreg' : WilsonCovariantCommutator.Regular V (auxiliaryParameter R.β/Real.sqrt R.β):=
    fun x μ ν=>(hreg x μ ν).trans haux.2
  have hrwindow : enclosingRadius≤auxiliaryParameter R.β/Real.sqrt R.β:=by
    rw [hscale]
    linarith only [enclosingRadius_pos]
  have hs (i : RootIndex n) : 0≤sourceWeight n o i:=(Real.exp_pos _).le
  have hs1 (i : RootIndex n) : sourceWeight n o i≤1:=Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sourceSpatialRate_pos.le) dist_nonneg)
  have hself : sourceWeight n o o=1:=by
    simp [sourceWeight,referenceWeight,Mettapedia.ProbabilityTheory.LocalConvexity.localWeight]
  have h:=coordinate_power_moment_at_min enclosingRadius_pos
    (enclosingRadius_le_quarter.trans_lt (by norm_num : (1/4:ℝ)<1))
    (show 0<WilsonComplementaryReserve.conditionalRate/16*R.β by
      positivity [WilsonComplementaryReserve.conditionalRate_pos])
    (currentSource R hn (α*R.β) V j T t)
    (fun B hB=>currentSource_smooth R hn _ V hbase j T t B hB)
    b hb hmin (sourceWeight n o) hs hs1 o hself
    (fun B hB A=>currentSource_weighted_hessian (auxiliaryParameter_nonneg R.β) ht0 ht
      R hn hα4 hα8 V hbase (hparam.trans haux.1) hreg' hT.2
      (hcutoff.trans haux.2) (hradius.trans haux.2) (fun i hi=>(hbext i hi).trans haux.2)
      j T B A enclosingRadius_pos.le hrwindow enclosingRadius_small
      (fun i=>(norm_le_pi_norm B i).trans hB) o) k
  have hD : dimension (δ:=Fin 3) (sourceWeight n o)≤3*sourceWeightMass := by
    simpa only [dimension,Fintype.card_fin,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left (sourceWeight_mass_le n o) (show (0:ℝ)≤3 by norm_num)
  have hc:=div_le_div_of_nonneg_right (budget_mono (dimension_nonneg _) hD k)
    (pow_nonneg (show 0≤WilsonComplementaryReserve.conditionalRate/16*R.β by
      positivity [WilsonComplementaryReserve.conditionalRate_pos]) k)
  apply h.trans (hc.trans_eq _)
  unfold momentBudget
  simp only [div_pow,mul_pow]
  field_simp [hβ0.ne',WilsonComplementaryReserve.conditionalRate_pos.ne']

end Current
lemma factor_decomposition (n : ℕ) (β α : ℝ) (V : Link 4 n→SU2) (f : Index n) (A : Tangent n) :
    fullTerm n β α V f A=taylor (localTerm n β α V f) (restriction n f A)+
      factorRemainder n β α V f A := by
  rw [factorRemainder,remainder]
  rw [add_sub_cancel,localTerm_agrees]

end Mettapedia.QuantumTheory.YangMills.WilsonThermalRemainders
