/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentChartMargin

/-!
# Scores and localized inverse response of an actual Wilson conditional

The prior is the specified first regular Wilson integral, used in the
next conditional. The Hamiltonian includes its generated interaction,
both normalized kernels and the Haar terms. The hypotheses and fixed
product-ball chart are those of `WilsonCurrentChartMargin`; no claim
about arbitrary generated histories is made. The reference index `j`
is not the number of nonlinear integration steps.

Write H_t = H - t * beta * referenceEnergy and let mu_t be the normalized
exp(-H_t) law on the radius-r0 product ball. For the fixed constants
rho, W and lambda from that chart construction, set
C_score = 6*W/r0 and C_inv = 16*sqrt(W)/lambda. These constants precede
coupling, volume, retained field and source data. The source strength
satisfies 0 <= t <= sourceRate.

The normalized score satisfies |E_mu_t DH_t[C]| <= C_score * sum_i |C_i|,
including the finite chart boundary. For each unit vector u at root o,
the actual Hessian at any point B of the fixed chart has a solution
D^2 H_t(B)[v,z] = beta * inner(u,z_o), with
|v_i| <= (16/lambda)*exp(-rho*dist(o,i)) and sum_i |v_i| <= C_inv.
This is a deterministic Hessian inverse, not a Gibbs covariance operator.

At a stationary center b, testing the score with this v gives
|E_mu_t inner(u,X_o-b_o)| <= (C_score*C_inv + E_mu_t |Q(X)|)/beta,
where Q is the exact score Taylor remainder. Its expectation remains
unbounded here; in particular no uniform O(1/beta) mean-bias estimate,
local entropy comparison or full-Haar signed reserve is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
open Finset Set MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentScore
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldHessian
open WilsonRegularCovariance WilsonRegularCurrent WilsonCurrentChartMargin
open WilsonConditionalReference (referenceEnergy referenceWeight)
open Mettapedia.ProbabilityTheory LogConcave LocalConvexity

def boundaryScoreBudget : ℝ := 6*sourceWeightMass/enclosingRadius
lemma boundaryScoreBudget_pos : 0<boundaryScoreBudget := by
  unfold boundaryScoreBudget
  positivity [sourceWeightMass_pos,enclosingRadius_pos]

lemma source_partition_pos (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (s : ℝ)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    0<∫B in Metric.closedBall 0 enclosingRadius,Real.exp (-currentSource R hn s V j T t B) := by
  have := source_probability R hn s V hbase j T t
  exact integral_exp_pos_of_tilted_probability _ (fun B=>-currentSource R hn s V j T t B)

def inverseColumnBudget : ℝ := (16/WilsonComplementaryReserve.conditionalRate)*Real.sqrt sourceWeightMass
lemma inverseColumnBudget_pos : 0 < inverseColumnBudget := by
  unfold inverseColumnBudget
  positivity [WilsonComplementaryReserve.conditionalRate_pos,sourceWeightMass_pos]

def growingWeight (n : ℕ) (o i : RootIndex n) : ℝ := (sourceWeight n o i)⁻¹
lemma growingWeight_pos (n : ℕ) (o i : RootIndex n) : 0<growingWeight n o i:=
  inv_pos.mpr (Real.exp_pos _)
lemma growingWeight_self (n : ℕ) (o : RootIndex n) : growingWeight n o o=1:=by
  simp [growingWeight,sourceWeight,referenceWeight,localWeight]
lemma growingWeight_trace (n : ℕ) (o : RootIndex n) :
    (∑i,(growingWeight n o i)⁻¹^2)≤sourceWeightMass:=by
  simpa only [growingWeight,inv_inv] using sourceWeight_mass_le n o


/-- The genuine score Taylor remainder, with the current Hamiltonian and
its normalization left explicit. No bound on this remainder is assumed. -/
def scoreTaylorRemainder {n : ℕ} (H : Tangent n→ℝ) (b C X : Tangent n) : ℝ :=
  fderiv ℝ H X C-fderiv ℝ H b C-fderiv ℝ (fderiv ℝ H) b (X-b) C

section Current
variable {p t : ℝ} (hp : 0≤p) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {α : ℝ} (hα4 : 4≤α) (hα8 : α≤8)
    (V : Field n) (hbase : hn ▸ R.retained=WilsonBlockGauge.referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : couplingThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))

include hp ht0 ht hα4 hα8 hbase hparam hreg hβ hcutoff hradius hbext

lemma fixed_weighted_hessian (B A : Tangent n) (hB : ‖B‖≤enclosingRadius) (o : RootIndex n) :
    (WilsonComplementaryReserve.conditionalRate/16*R.β)*mass (scale (sourceWeight n o) A)≤
      fderiv ℝ (fderiv ℝ (currentSource R hn (α*R.β) V j T t)) B A
        (scale (fun i=>(sourceWeight n o i)^2) A) := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have haux:=auxiliary_dominates hp hβ
  have hscale:=auxiliary_scale hβ0
  have hT:=auxiliary_threshold ((le_max_left _ _).trans hβ)
  have hreg' : WilsonCovariantCommutator.Regular V (auxiliaryParameter R.β/Real.sqrt R.β):=
    fun x μ ν=>(hreg x μ ν).trans haux.2
  exact currentSource_weighted_hessian (auxiliaryParameter_nonneg R.β) ht0 ht
    R hn hα4 hα8 V hbase (hparam.trans haux.1) hreg' hT.2
    (hcutoff.trans haux.2) (hradius.trans haux.2) (fun i hi=>(hbext i hi).trans haux.2)
    j T B A enclosingRadius_pos.le (by rw [hscale];linarith [enclosingRadius_pos])
    enclosingRadius_small (fun i=>(norm_le_pi_norm B i).trans hB) o

lemma source_centered_radial_nonneg (b A : Tangent n)
    (hb : ‖b‖≤enclosingRadius) (hA : ‖A‖≤enclosingRadius)
    (hstat : fderiv ℝ (currentSource R hn (α*R.β) V j T t) b=0) (o : RootIndex n) :
    0≤fderiv ℝ (currentSource R hn (α*R.β) V j T t) A
      (scale (fun i=>(sourceWeight n o i)^2) (A-b)) := by
  have hseg (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : ‖b+u • (A-b)‖≤enclosingRadius:=
    norm_affine_segment_le hb hA hu
  have hh:=weighted_gradient_lower_from (currentSource R hn (α*R.β) V j T t)
    (sourceWeight n o) b (A-b)
    (fun u hu=>currentSource_smooth R hn _ V hbase j T t _
      ((hseg u hu).trans_lt (enclosingRadius_le_quarter.trans_lt (by norm_num))))
    (fun u hu=>fixed_weighted_hessian hp ht0 ht R hn hα4 hα8 V hbase hparam hreg hβ
      hcutoff hradius hbext j T _ (A-b) (hseg u hu) o)
  rw [add_sub_cancel,hstat] at hh
  simp only [_root_.zero_apply,sub_zero] at hh
  apply le_trans _ hh
  exact mul_nonneg (by positivity [WilsonComplementaryReserve.conditionalRate_pos,R.coupling])
    (sum_nonneg (fun _ _=>sq_nonneg _))

/-- The normalized current score includes the finite chart boundary.
Its bound has no coupling or volume factor, for every frozen-rate source tilt. -/
theorem normalized_score_le (C : Tangent n) :
    |∫B,fderiv ℝ (currentSource R hn (α*R.β) V j T t) B C
      ∂((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted
        (fun B=>-currentSource R hn (α*R.β) V j T t B))|≤
      boundaryScoreBudget*(∑i,‖C i‖) := by
  obtain ⟨b,_,hb,_,hstat⟩:=exists_source_center hp ht0 ht R hn hα4 hα8 V hbase
    hparam hreg hβ hcutoff hradius hbext j T
  have hhalf : ‖b‖≤enclosingRadius/2:=hb.trans (by linarith [enclosingRadius_pos])
  have hbfull : ‖b‖≤enclosingRadius:=hb.trans (by linarith [enclosingRadius_pos])
  have hself (o : RootIndex n) : sourceWeight n o o=1:=by
    simp [sourceWeight,referenceWeight,localWeight]
  have hZ:=source_partition_pos R hn (α*R.β) V hbase j T t
  have hs (o i : RootIndex n) : 0≤sourceWeight n o i:=(Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : sourceWeight n o i≤1:=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sourceSpatialRate_pos.le) dist_nonneg)
  have h:=CompactGibbsLocalization.block_normalized_score_le enclosingRadius_pos
    (enclosingRadius_le_quarter.trans_lt (by norm_num : (1/4:ℝ)<1))
    (currentSource R hn (α*R.β) V j T t)
    (fun B hB=>(currentSource_smooth R hn _ V hbase j T t B hB).of_le (by norm_num))
    b hhalf (sourceWeight n) hs hs1 hself (sourceWeight_mass_le n)
    (fun o A hA=>source_centered_radial_nonneg hp ht0 ht R hn hα4 hα8 V hbase
      hparam hreg hβ hcutoff hradius hbext j T b A hbfull hA hstat o) hZ C
  rw [integral_tilted_neg,abs_div,abs_of_pos hZ]
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at h
  exact h.trans_eq (by unfold boundaryScoreBudget;ring)


/-- The actual sourced Hessian keeps a positive counting reserve throughout
one fixed chart; the generated prior is retained in this Hessian. -/
lemma fixed_hessian_lower (B A : Tangent n) (hB : ‖B‖≤enclosingRadius) :
    (7*WilsonComplementaryReserve.conditionalRate/16*R.β)*mass A≤
      fderiv ℝ (fderiv ℝ (currentSource R hn (α*R.β) V j T t)) B A A := by
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have haux:=auxiliary_dominates hp hβ
  have hscale:=auxiliary_scale hβ0
  have hT:=auxiliary_threshold ((le_max_left _ _).trans hβ)
  have hreg' : WilsonCovariantCommutator.Regular V (auxiliaryParameter R.β/Real.sqrt R.β):=
    fun x μ ν=>(hreg x μ ν).trans haux.2
  have hrwindow : enclosingRadius≤auxiliaryParameter R.β/Real.sqrt R.β:=by
    rw [hscale];linarith [enclosingRadius_pos]
  have h1 : ‖B‖<1:=hB.trans_lt (enclosingRadius_le_quarter.trans_lt (by norm_num))
  have hH:=WilsonCurrentReferenceSources.hamiltonian_curvature_lower
    (auxiliaryParameter_nonneg R.β) R hn hα4 hα8 V hbase (hparam.trans haux.1) hreg' hT.2
    (hcutoff.trans haux.2) (hradius.trans haux.2) (fun i hi=>(hbext i hi).trans haux.2)
    B A (fun i=>((norm_le_pi_norm B i).trans hB).trans hrwindow)
  change (WilsonComplementaryReserve.conditionalRate/2*R.β)*mass A≤_ at hH
  have hF:=(abs_le.mp (WilsonConditionalReference.reference_hessian_bound n j V T B A
    (fun i=>(norm_le_pi_norm B i).trans h1.le))).2
  have htB:=(mul_le_mul_of_nonneg_right ht WilsonConditionalReference.referenceHessianBudget_pos.le).trans
    WilsonCurrentReferenceSources.frozen_source_hessian_allowance
  have hfm:=mul_le_mul_of_nonneg_left hF (mul_nonneg ht0 hβ0.le)
  have hm : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hcost:=mul_le_mul_of_nonneg_right htB (mul_nonneg hβ0.le hm)
  rw [currentSource_hessian R hn _ V hbase j T t B A A h1]
  change _≤fderiv ℝ (fderiv ℝ (hamiltonian R hn (α*R.β) V)) B A A-
    t*R.β*fderiv ℝ (fderiv ℝ (referenceEnergy n j V T)) B A A
  change fderiv ℝ (fderiv ℝ (referenceEnergy n j V T)) B A A≤_ at hF
  nlinarith only [hH,hfm,hcost]

lemma fixed_growing_hessian (B A : Tangent n) (hB : ‖B‖≤enclosingRadius) (o : RootIndex n) :
    (WilsonComplementaryReserve.conditionalRate/16*R.β)*mass (scale (growingWeight n o) A)≤
      fderiv ℝ (fderiv ℝ (currentSource R hn (α*R.β) V j T t)) B A
        (scale (fun i=>(growingWeight n o i)^2) A) := by
  let C:=scale (fun i=>(growingWeight n o i)^2) A
  have hw (i : RootIndex n) : sourceWeight n o i≠0:=(Real.exp_pos _).ne'
  have he1 : scale (sourceWeight n o) C=scale (growingWeight n o) A:=by
    funext i
    simp only [C,scale,growingWeight,smul_smul]
    congr 1
    field_simp
  have he2 : scale (fun i=>(sourceWeight n o i)^2) C=A:=by
    funext i
    simp only [C,scale,growingWeight,smul_smul]
    rw [←mul_pow,mul_inv_cancel₀ (hw i),one_pow,one_smul]
  have hh:=fixed_weighted_hessian hp ht0 ht R hn hα4 hα8 V hbase hparam hreg hβ
    hcutoff hradius hbext j T B C hB o
  rw [he1,he2] at hh
  have hs:=(currentSource_smooth R hn (α*R.β) V hbase j T t B
    (hB.trans_lt (enclosingRadius_le_quarter.trans_lt (by norm_num)))).isSymmSndFDerivAt (by norm_num)
  rw [hs.eq] at hh
  exact hh

/-- A localized inverse column of the actual current Hessian, with a
counting-sum bound fixed before volume, background and source. -/
theorem source_local_inverse (B : Tangent n) (hB : ‖B‖≤enclosingRadius)
    (o : RootIndex n) (u : Vector) (hu : ‖u‖≤1) :
    ∃v : Tangent n,
      (∀w : Tangent n,fderiv ℝ (fderiv ℝ (currentSource R hn (α*R.β) V j T t)) B v w=R.β*⟪u,w o⟫_ℝ) ∧
      (∀i,‖v i‖≤(16/WilsonComplementaryReserve.conditionalRate)*sourceWeight n o i) ∧
      (∑i,‖v i‖)≤ inverseColumnBudget := by
  let D:=fderiv ℝ (fderiv ℝ (currentSource R hn (α*R.β) V j T t)) B
  let f : Tangent n→L[ℝ] ℝ:=(R.β • innerSL ℝ u).comp (ContinuousLinearMap.proj o)
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hpos (v : Tangent n) (hv : v≠0) : 0<D v v:=
    lt_of_lt_of_le (mul_pos (by positivity [WilsonComplementaryReserve.conditionalRate_pos])
      ((mass_pos_iff v).mpr hv))
      (fixed_hessian_lower hp ht0 ht R hn hα4 hα8 V hbase hparam hreg hβ hcutoff hradius hbext j T B v hB)
  obtain ⟨v,hv⟩:=exists_bilinear_solve D hpos f
  have hsolve (w : Tangent n) : D v w=R.β*⟪u,w o⟫_ℝ:=hv w
  have hg:=fixed_growing_hessian hp ht0 ht R hn hα4 hα8 V hbase hparam hreg hβ
    hcutoff hradius hbext j T B v hB o
  change (WilsonComplementaryReserve.conditionalRate/16*R.β)*mass (scale (growingWeight n o) v)≤D v _ at hg
  rw [hsolve] at hg
  have hforce : (WilsonComplementaryReserve.conditionalRate/16*R.β)*mass (scale (growingWeight n o) v)≤R.β*‖v o‖:=by
    apply hg.trans
    simp only [scale,growingWeight_self,one_pow,one_smul]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm u (v o)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hu)) hβ0.le
  have hh:=l1_le_of_weighted_coercivity (growingWeight n o) (growingWeight_pos n o) v o
    (growingWeight_self n o) (by positivity [WilsonComplementaryReserve.conditionalRate_pos])
    hβ0.le sourceWeightMass_pos.le (growingWeight_trace n o) hforce
  have he : R.β/(WilsonComplementaryReserve.conditionalRate/16*R.β)=16/WilsonComplementaryReserve.conditionalRate:=by
    field_simp
  have hl1 : (∑i,‖v i‖)≤ inverseColumnBudget:=hh.trans_eq (by rw [he];rfl)
  refine ⟨v,hsolve,?_,hl1⟩
  let M:=mass (scale (growingWeight n o) v)
  let γ:=WilsonComplementaryReserve.conditionalRate/16*R.β
  have hγ : 0<γ:=by dsimp [γ];positivity [WilsonComplementaryReserve.conditionalRate_pos]
  have hM : 0≤M:=sum_nonneg (fun _ _=>sq_nonneg _)
  have ho : ‖v o‖^2≤M:=by
    have h:=single_le_sum (fun i (_ : i∈(univ : Finset (RootIndex n)))=>sq_nonneg ‖scale (growingWeight n o) v i‖) (mem_univ o)
    simpa only [M,mass,scale,growingWeight_self,one_smul] using h
  have hroot : ‖v o‖≤Real.sqrt M:=(Real.le_sqrt (norm_nonneg _) hM).mpr ho
  have hbound : γ*Real.sqrt M≤R.β:=by
    have h:=hforce.trans (mul_le_mul_of_nonneg_left hroot hβ0.le)
    change γ*M≤R.β*Real.sqrt M at h
    nth_rw 1 [←Real.sq_sqrt hM] at h
    by_cases hz : Real.sqrt M=0
    · simpa only [hz,mul_zero] using hβ0.le
    · have hs : 0<Real.sqrt M:=lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
      nlinarith only [h,hs]
  intro i
  have hi : ‖scale (growingWeight n o) v i‖^2≤M:=
    single_le_sum (fun k (_ : k∈(univ : Finset (RootIndex n)))=>sq_nonneg ‖scale (growingWeight n o) v k‖) (mem_univ i)
  have hr:=(Real.le_sqrt (norm_nonneg _) hM).mpr hi
  simp only [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (growingWeight_pos n o i)] at hr
  have h:= (mul_le_mul_of_nonneg_left hr hγ.le).trans hbound
  have hc : growingWeight n o i*‖v i‖≤16/WilsonComplementaryReserve.conditionalRate:=by
    apply (le_div_iff₀ WilsonComplementaryReserve.conditionalRate_pos).mpr
    apply (mul_le_mul_iff_right₀ hβ0).mp
    dsimp only [γ] at h
    nlinarith only [h]
  have hpw : 0<sourceWeight n o i:=Real.exp_pos _
  have hh:=mul_le_mul_of_nonneg_right hc hpw.le
  have he : (growingWeight n o i*‖v i‖)*sourceWeight n o i=‖v i‖:=by
    unfold growingWeight
    field_simp
  rwa [he] at hh


/-- The actual inverse test reduces mean bias to one normalized, localized
Taylor remainder. Its boundary-score contribution is already paid; the
remainder is not asserted to be bounded independently of coupling. -/
theorem mean_bias_with_remainder (b : Tangent n) (hb : ‖b‖≤enclosingRadius)
    (hstat : fderiv ℝ (currentSource R hn (α*R.β) V j T t) b=0)
    (o : RootIndex n) (u : Vector) (hu : ‖u‖≤1) :
    ∃v : Tangent n,
      (∀w : Tangent n,fderiv ℝ (fderiv ℝ (currentSource R hn (α*R.β) V j T t)) b v w=R.β*⟪u,w o⟫_ℝ) ∧
      (∀i,‖v i‖≤(16/WilsonComplementaryReserve.conditionalRate)*sourceWeight n o i) ∧
      (∑i,‖v i‖)≤ inverseColumnBudget ∧
      |∫X,⟪u,X o-b o⟫_ℝ ∂((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted
        (fun X=>-currentSource R hn (α*R.β) V j T t X))|≤
        (boundaryScoreBudget*inverseColumnBudget+
          ∫X,|scoreTaylorRemainder (currentSource R hn (α*R.β) V j T t) b v X|
            ∂((volume.restrict (Metric.closedBall 0 enclosingRadius)).tilted
              (fun X=>-currentSource R hn (α*R.β) V j T t X)))/R.β := by
  let H:=currentSource R hn (α*R.β) V j T t
  let K:=Metric.closedBall (0 : Tangent n) enclosingRadius
  let μ:=(volume.restrict K).tilted (fun X=>-H X)
  let Z:=∫X in K,Real.exp (-H X)
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  obtain ⟨v,hv,hdec,hl1⟩:=source_local_inverse hp ht0 ht R hn hα4 hα8 V hbase
    hparam hreg hβ hcutoff hradius hbext j T b hb o u hu
  refine ⟨v,hv,hdec,hl1,?_⟩
  let L (X : Tangent n):=fderiv ℝ (fderiv ℝ H) b (X-b) v
  let Q (X : Tangent n):=scoreTaylorRemainder H b v X
  have hs:=(currentSource_smooth R hn (α*R.β) V hbase j T t b
    (hb.trans_lt (enclosingRadius_le_quarter.trans_lt (by norm_num)))).isSymmSndFDerivAt (by norm_num)
  have hpoint (X : Tangent n) : L X=R.β*⟪u,X o-b o⟫_ℝ:=by
    dsimp only [L,H]
    rw [hs.eq,hv]
    rfl
  have hZ : 0<Z:=source_partition_pos R hn (α*R.β) V hbase j T t
  have hc (X : Tangent n) (hX : X∈K) : ContDiffAt ℝ 2 H X:=
    currentSource_smooth R hn _ V hbase j T t X
      ((show ‖X‖≤enclosingRadius by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX).trans_lt
        (enclosingRadius_le_quarter.trans_lt (by norm_num)))
  have hHc : ContinuousOn H K:=fun X hX=>(hc X hX).continuousAt.continuousWithinAt
  have hDc : ContinuousOn (fderiv ℝ H) K:=fun X hX=>
    ((hc X hX).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hLc : Continuous L:=by unfold L;fun_prop
  have hiL : IntegrableOn (fun X=>L X*Real.exp (-H X)) K:=
    (hLc.continuousOn.mul hHc.neg.rexp).integrableOn_compact (isCompact_closedBall _ _)
  have hiS : IntegrableOn (fun X=>fderiv ℝ H X v*Real.exp (-H X)) K:=
    ((hDc.clm_apply continuousOn_const).mul hHc.neg.rexp).integrableOn_compact (isCompact_closedBall _ _)
  have he : (∫X in K,Q X*Real.exp (-H X))=
      (∫X in K,fderiv ℝ H X v*Real.exp (-H X))-(∫X in K,L X*Real.exp (-H X)):=by
    have hx (X : Tangent n) : Q X=fderiv ℝ H X v-L X:=by
      dsimp only [Q,scoreTaylorRemainder,L,H]
      rw [hstat]
      simp only [_root_.zero_apply,sub_zero]
    simp only [hx,sub_mul]
    exact integral_sub hiS hiL
  have hnorm : |∫X in K,Q X*Real.exp (-H X)|≤∫X in K,|Q X| *Real.exp (-H X):=by
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using
      norm_integral_le_integral_norm (μ:=volume.restrict K) (fun X=>Q X*Real.exp (-H X))
  dsimp only [Z] at hZ
  have hlinear : |∫X,L X ∂μ|≤|∫X,fderiv ℝ H X v ∂μ|+∫X,|Q X| ∂μ:=by
    simp only [μ,integral_tilted_neg,abs_div,abs_of_pos hZ]
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ hZ.le
    have h:=abs_sub (∫X in K,fderiv ℝ H X v*Real.exp (-H X)) (∫X in K,Q X*Real.exp (-H X))
    rw [he] at h hnorm
    simpa only [sub_sub_cancel] using h.trans (add_le_add le_rfl hnorm)
  have hscore:=(normalized_score_le hp ht0 ht R hn hα4 hα8 V hbase hparam hreg hβ
    hcutoff hradius hbext j T v).trans
      (mul_le_mul_of_nonneg_left hl1 boundaryScoreBudget_pos.le)
  have hmain:=hlinear.trans (add_le_add hscore le_rfl)
  simp only [hpoint,integral_const_mul,abs_mul,abs_of_pos hβ0] at hmain
  exact (le_div_iff₀ hβ0).mpr (by simpa only [mul_comm] using hmain)

end Current
end Mettapedia.QuantumTheory.YangMills.WilsonCurrentScore
