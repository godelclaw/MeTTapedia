/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFixedChartSchur

/-!
# Spatial covariance of the actual displaced-output posterior

The first integration region, exterior and completed input potential stay
fixed as the output changes. The posterior includes the exact local output
shift and its normalization. Its counting Hessian bounds are used only on
the doubled product chart; no global completion of the displaced potential
is assumed. The shift uses the existing mean supports, so the original
colouring and finite interaction range still apply.

All constants precede volume, region, exterior and output. This supplies
spatial control for the score covariance in the generated Hessian. The
regular input restriction remains; no full-Haar or arbitrary-depth estimate
is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonPosteriorSpatial
open StrongCouplingCrossing WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRegional SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedResolvent SU2WilsonAveragedEntropyLocality SU2WilsonSmallField.Spatial
open WilsonConvexCompletion WilsonConditionalCenter WilsonConditionalThird
open WilsonRegularCovariance WilsonRegularComparison WilsonRegularOutput WilsonRegularSchur
open WilsonFixedChartSchur
open Mettapedia.ProbabilityTheory LogConcave ConditionalMoments LocalConvexity
open _root_.ProbabilityTheory

def upper : ℝ := upperBudget+centerGap/4
lemma upper_pos : 0<upper := by unfold upper;positivity [upperBudget_pos,centerGap_pos]
def tensorization : ℝ := (3+8*upper/centerGap)^12
lemma tensorization_pos : 0<tensorization := by
  unfold tensorization;positivity [upper_pos,centerGap_pos]
def updateRate : ℝ := 1/(4096*tensorization)
lemma updateRate_pos : 0<updateRate := by unfold updateRate;positivity [tensorization_pos]
def spatialRate : ℝ := updateRate/64
lemma spatialRate_pos : 0<spatialRate := div_pos updateRate_pos (by norm_num)

lemma posterior_upper (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (B A : Noise R) (hB : ‖B‖≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1) :
    fderiv ℝ (fderiv ℝ (posteriorHamiltonian R W)) B A A≤
      R.β*upper*(∑i,‖A i‖^2) := by
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hs : 0≤R.α*R.β:=mul_nonneg (by linarith [R.width_lower]) hβ
  have hn:=norm_freezeCoordinates_le R.region R.exterior B zero_le_one hB hb
  have he:=(abs_le.mp (outputShift_second_bound R.n hs hδ R.retained W hW
    (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A)
    (fun i=>(norm_le_pi_norm _ i).trans hn))).2
  rw [sum_norm_sq_insertCoordinates] at he
  have hu:=(oneProfile R).upper B A
  have hw:=mul_le_mul_of_nonneg_right R.width_upper
    (show 0≤72*R.β*δ*(∑i,‖A i‖^2) by positivity)
  have hd:=mul_le_mul_of_nonneg_right hsmall
    (show 0≤576*R.β*(∑i,‖A i‖^2) by positivity)
  rw [posteriorHamiltonian_hessian]
  unfold upper
  nlinarith only [he,hu,hw,hd]

def system (R : Chart) (W : Field R.n) :
    FiniteRangeGibbs R.region (Fin 4096) (Link 4 R.n) where
  r := R.r
  radius_pos := R.radius_pos
  colour := fun i=>colour R.n i.val
  position := fun i=>origin R.n 0 i.val
  range := 4
  range_pos := by norm_num
  logWeight := ⟨fun B=>-posteriorHamiltonian R W (closedBallPiInclusion R.r B),
    ((posteriorHamiltonian_smooth R W).continuous.comp (continuous_closedBallPiInclusion R.r)).neg⟩

lemma measurePreserving (R : Chart) (W : Field R.n) :
    MeasurePreserving (closedBallPiInclusion R.r) (system R W).law (posteriorLaw R W) :=
  measurePreserving_closedBallPiInclusion_tilted R.radius_pos (posteriorHamiltonian R W)

/-- Local Hessian bounds suffice; the actual posterior is unchanged. -/
lemma variance_contract (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (F : Noise R→ℝ) (hF : MemLp F 2 (posteriorLaw R W)) :
    let μ:=posteriorLaw R W
    variance F μ≤tensorization*∑a,variance (F-μ[F | R.outside a]) μ := by
  dsimp only
  have hβ : 0<R.β:=by linarith [R.coupling]
  have h:=euclideanBlock_variance_colours_le R.radius_pos
    (by linarith [R.radius_pos] : 2*R.r<3*R.r) (posteriorHamiltonian R W)
    (fun _ _=>(posteriorHamiltonian_smooth R W).contDiffAt.of_le (by norm_num))
    (c:=R.β*centerGap/4) (C:=R.β*upper)
    (by positivity [centerGap_pos]) (by positivity [upper_pos])
    (fun B hB A=>posteriorHamiltonian_gap R hδ hsmall W hW B A (hB.trans hr) hb)
    (fun B hB A=>posterior_upper R hδ hsmall W hW B A (hB.trans hr) hb)
    12 (by norm_num) (fun i : R.region=>colour R.n i.val) F hF
  have he : (3+2*(R.β*upper)/(R.β*centerGap/4))^12=tensorization := by
    unfold tensorization
    congr 1
    field_simp [hβ.ne',centerGap_pos.ne']
    ring
  dsimp only at h
  rw [he] at h
  have he' (a : Fin 4096) : MeasurableSpace.comap
      (fun (B : R.region→Vector) (i : {i // i∉univ.filter (fun i : R.region=>colour R.n i.val=a)})=>B i)
      inferInstance=R.outside a :=
    comap_subtype_restrict_congr (E:=Vector)
      (fun i : R.region=>i∉univ.filter (fun i : R.region=>colour R.n i.val=a))
      (fun i=>colour R.n i.val≠a) (fun _=>by simp)
  simp_rw [he'] at h
  exact h

lemma variance_heatBath (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (F : C((system R W).Field,ℝ)) :
    variance ((system R W).heatBath F) (system R W).law≤
      Real.exp (-updateRate)*variance F (system R W).law := by
  have := posteriorLaw_probability R W
  have := (system R W).probability
  have hF:=(system R W).memLp F 2
  have hAT:=variance_contract_pullback (measurePreserving R W)
    (measurableEmbedding_closedBallPiInclusion R.r) R.outside R.outside_le tensorization
    (variance_contract R hδ hsmall W hW hr hb) F F.continuous.measurable hF
  have he (a : Fin 4096) : MeasurableSpace.comap (closedBallPiInclusion R.r) (R.outside a)=
      (system R W).outside a :=
    comap_closedBallPiInclusion_subtype R.r (fun i : R.region=>colour R.n i.val≠a)
  simp_rw [he] at hAT
  rw [variance_congr ((system R W).heatBath_condExp F)]
  have h:=variance_averageCondExp_le_exp (system R W).outside (system R W).outside_le F hF tensorization_pos hAT
  simpa only [Fintype.card_fin,Nat.cast_ofNat,updateRate,neg_div] using h

def interactions (R : Chart) (W : Field R.n) :
    (system R W).Interactions (Index R.n ⊕ Link 4 R.n) where
  term := Sum.elim
    (fun f B=>-completedTerm R.n R.β R.α R.cutoff R.retained f (coordinates R B))
    (fun l B=>-(R.α*R.β)*meanPair R.n R.retained l
      (quaternion (R.retained l)-quaternion (W l)) (coordinates R B))
  support := Sum.elim
    (fun f=>univ.filter (fun i : R.region=>i.val∈support R.n f))
    (fun l=>univ.filter (fun i : R.region=>i.val∈meanSupport R.n l))
  sum_eq := by
    intro B
    simp only [system,ContinuousMap.coe_mk,posteriorHamiltonian,oneProfile_hamiltonian,
      Chart.hamiltonian,completedHamiltonian,outputShift,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,coordinates,sum_neg_distrib,←mul_sum,neg_add,neg_mul]
  depends := by
    intro f B C hBC
    cases f with
    | inl f=>
      apply congrArg Neg.neg
      apply completedTerm_depends
      intro i hi
      by_cases hs : i∈R.region
      · simpa only [coordinates,freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using
          congrArg Subtype.val (hBC ⟨i,hs⟩ (by simpa using hi))
      · simp only [coordinates,freezeCoordinates_apply,dite_eq_right hs]
    | inr l=>
      apply congrArg (fun x : ℝ=>-(R.α*R.β)*x)
      apply meanPair_depends
      intro i hi
      by_cases hs : i∈R.region
      · simpa only [coordinates,freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using
          congrArg Subtype.val (hBC ⟨i,hs⟩ (by simpa using hi))
      · simp only [coordinates,freezeCoordinates_apply,dite_eq_right hs]
  colour := by
    intro f i hi j hj he
    apply Subtype.ext
    cases f with
    | inl f=>
      change i∈univ.filter (fun k : R.region=>k.val∈WilsonConvexCompletion.support R.n f) at hi
      change j∈univ.filter (fun k : R.region=>k.val∈WilsonConvexCompletion.support R.n f) at hj
      exact colour_separates R.n f i.val j.val (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 he
    | inr l=>
      change i∈univ.filter (fun k : R.region=>k.val∈meanSupport R.n l) at hi
      change j∈univ.filter (fun k : R.region=>k.val∈meanSupport R.n l) at hj
      exact colour_separates R.n (.inl (.inr l)) i.val j.val
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 he
  spatial := by
    intro f i hi j hj
    change dist (origin R.n 0 i.val) (origin R.n 0 j.val)≤4
    cases f with
    | inl f=>
      change i∈univ.filter (fun k : R.region=>k.val∈WilsonConvexCompletion.support R.n f) at hi
      change j∈univ.filter (fun k : R.region=>k.val∈WilsonConvexCompletion.support R.n f) at hj
      exact support_distance R.n f i.val j.val (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    | inr l=>
      change i∈univ.filter (fun k : R.region=>k.val∈meanSupport R.n l) at hi
      change j∈univ.filter (fun k : R.region=>k.val∈meanSupport R.n l) at hj
      exact WilsonBoundaryScoreForcing.meanSupport_distance R.n l i.val j.val
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

lemma locality (R : Chart) (W : Field R.n) : (system R W).Locality :=
  (interactions R W).locality

/-- Spatial covariance with the displaced output and exact posterior
normalization retained. Both mark variance budgets remain explicit. -/
theorem covariance_decay (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (l k : Link 4 R.n) (F G : C((system R W).Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn ((system R W).ball 4 l) F)
    (hG : WilsonLocalResponse.DependsOn ((system R W).ball 4 k) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hVF : variance F (system R W).law≤A) (hVG : variance G (system R W).law≤B) :
    |covariance F G (system R W).law|≤
      (Real.sqrt (A*B)*Real.exp (updateRate/2))*Real.exp (-(2*spatialRate)*dist l k) := by
  have h:=(system R W).covariance_decay_two_budgets (locality R W) updateRate updateRate_pos
    (variance_heatBath R hδ hsmall W hW hr hb) l k F G hF hG hA hB hVF hVG
  have he : updateRate/(8*(system R W).range)=2*spatialRate := by
    change updateRate/(8*4)=2*spatialRate
    unfold spatialRate
    ring
  simpa only [he] using h

def meanFunction (R : Chart) (l : Link 4 R.n) (q : ℍ) (X : Noise R) : ℝ :=
  meanPair R.n R.retained l q (freezeCoordinates R.region R.exterior X)

lemma meanFunction_smooth (R : Chart) (l : Link 4 R.n) (q : ℍ) :
    ContDiff ℝ 2 (meanFunction R l q) :=
  ((meanPair_smooth R.n R.retained l q).of_le (by simp)).comp
    (contDiff_freezeCoordinates R.region R.exterior)

lemma meanFunction_gradient_square (R : Chart) (l : Link 4 R.n) (q : ℍ)
    (X A : Noise R) (hX : ‖X‖≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1) :
    (fderiv ℝ (meanFunction R l q) X A)^2≤36*‖q‖^2*(∑i,‖A i‖^2) := by
  have hd : HasFDerivAt (freezeCoordinates R.region R.exterior) (insertCoordinates R.region) X := by
    change HasFDerivAt (fun Y : Noise R=>insertCoordinates R.region Y+
      (fun i=>if i∈R.region then 0 else R.exterior i)) (insertCoordinates R.region) X
    exact (insertCoordinates (V:=Vector) R.region).hasFDerivAt.add_const _
  have hF:=((meanPair_smooth R.n R.retained l q).differentiable (by simp)
    (freezeCoordinates R.region R.exterior X)).hasFDerivAt.comp X hd
  change HasFDerivAt (meanFunction R l q) _ X at hF
  rw [hF.fderiv,ContinuousLinearMap.comp_apply]
  have hn:=norm_freezeCoordinates_le R.region R.exterior X zero_le_one hX hb
  have hh:=meanPair_first_norm_bound R.n R.retained l q _ (insertCoordinates R.region A)
    (fun i=>(norm_le_pi_norm _ i).trans hn)
  have h1:=hh.trans (mul_le_mul_of_nonneg_left (norm_insertCoordinates_le R.region A) (by positivity))
  have hsq:=(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1
  rw [sq_abs] at hsq
  have hm:=mul_le_mul_of_nonneg_left (norm_sq_le_mass A) (show 0≤36*‖q‖^2 by positivity)
  change _≤36*‖q‖^2*(∑i,‖A i‖^2) at hm
  nlinarith only [hsq,hm]

/-- The variance has the required inverse-coupling scale, without a
thermal-radius or source-mean factor. -/
theorem meanFunction_variance (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (l : Link 4 R.n) (q : ℍ) :
    variance (meanFunction R l q) (posteriorLaw R W)≤144/(R.β*centerGap)*‖q‖^2 := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  have := posteriorLaw_probability R W
  have hh:=euclideanBlock_variance_le R.radius_pos
    (by linarith [R.radius_pos] : 2*R.r<3*R.r) (posteriorHamiltonian R W)
    (meanFunction R l q) (fun _=>36*‖q‖^2)
    (fun _ _=>(posteriorHamiltonian_smooth R W).contDiffAt.of_le (by norm_num))
    (meanFunction_smooth R l q) contDiff_const
    (show 0<R.β*centerGap/4 by positivity [centerGap_pos])
    (fun X hX A=>posteriorHamiltonian_gap R hδ hsmall W hW X A (hX.trans hr) hb)
    (fun X hX=>sum_blockBasis_sq_le_of_apply_sq_le _ (by positivity)
      (fun A=>meanFunction_gradient_square R l q X A (hX.trans hr) hb))
  change _≤(∫X,36*‖q‖^2 ∂posteriorLaw R W)/(R.β*centerGap/4) at hh
  rw [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  convert! hh using 1
  field_simp [hβ.ne',centerGap_pos.ne']
  ring

lemma meanMark_variance (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (l : Link 4 R.n) (q : ℍ) :
    variance (meanMark R l q) (system R W).law≤144/(R.β*centerGap)*‖q‖^2 := by
  have he:=(measurePreserving R W).variance_fun_comp
    (meanFunction_smooth R l q).continuous.measurable.aemeasurable
  change variance (meanMark R l q) (system R W).law=
    variance (meanFunction R l q) (posteriorLaw R W) at he
  rw [he]
  exact meanFunction_variance R hδ hsmall W hW hr hb l q

theorem mean_covariance_decay (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (l k : Link 4 R.n) (q z : ℍ) (hq : ‖q‖≤1) (hz : ‖z‖≤1) :
    |covariance (meanMark R l q) (meanMark R k z) (system R W).law|≤
      (144/(R.β*centerGap)*Real.exp (updateRate/2))*Real.exp (-(2*spatialRate)*dist l k) := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  have hc : 0≤144/(R.β*centerGap):=by positivity [centerGap_pos]
  have hv (l : Link 4 R.n) (q : ℍ) (hq : ‖q‖≤1) :
      variance (meanMark R l q) (system R W).law≤144/(R.β*centerGap) :=
    (meanMark_variance R hδ hsmall W hW hr hb l q).trans
      (mul_le_of_le_one_right hc (by nlinarith only [sq_nonneg (‖q‖-1),hq,norm_nonneg q]))
  have h:=covariance_decay R hδ hsmall W hW hr hb l k (meanMark R l q) (meanMark R k z)
    (meanMark_depends R l q) (meanMark_depends R k z) hc hc (hv l q hq) (hv k z hz)
  convert! h using 1
  simp only [←pow_two,Real.sqrt_sq hc]

def scaledMeanMark (R : Chart) (l : Link 4 R.n) (q : ℍ) : C(WilsonRegularOutput.Space R,ℝ) :=
  (R.α*R.β) • meanMark R l q

/-- The score-covariance scale is beta, rather than beta squared. -/
theorem scaled_covariance_decay (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (l k : Link 4 R.n) (q z : ℍ) (hq : ‖q‖≤1) (hz : ‖z‖≤1) :
    |covariance (scaledMeanMark R l q) (scaledMeanMark R k z) (system R W).law|≤
      (9216*R.β/centerGap*Real.exp (updateRate/2))*Real.exp (-(2*spatialRate)*dist l k) := by
  have hβ : 0<R.β:=by linarith [R.coupling]
  have hh:=mean_covariance_decay R hδ hsmall W hW hr hb l k q z hq hz
  have he : covariance (scaledMeanMark R l q) (scaledMeanMark R k z) (system R W).law=
      (R.α*R.β)^2*covariance (meanMark R l q) (meanMark R k z) (system R W).law := by
    change covariance (fun X=>(R.α*R.β)*meanMark R l q X)
      (fun X=>(R.α*R.β)*meanMark R k z X) _=_
    rw [covariance_const_mul_left,covariance_const_mul_right]
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hw : R.α^2≤64 := by
    have h:=pow_le_pow_left₀ (by linarith [R.width_lower] : 0≤R.α) R.width_upper 2
    norm_num at h
    exact h
  have hc : (R.α*R.β)^2*(144/(R.β*centerGap))≤9216*R.β/centerGap := by
    have he : (R.α*R.β)^2*(144/(R.β*centerGap))=R.α^2*(144*R.β/centerGap) := by
      field_simp [hβ.ne',centerGap_pos.ne']
    rw [he]
    exact (mul_le_mul_of_nonneg_right hw
      (show 0≤144*R.β/centerGap by positivity [centerGap_pos])).trans_eq (by ring)
  calc
    _≤(R.α*R.β)^2*((144/(R.β*centerGap)*Real.exp (updateRate/2))*
        Real.exp (-(2*spatialRate)*dist l k)) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _≤_ := by
      have h:=mul_le_mul_of_nonneg_right hc
        (show 0≤Real.exp (updateRate/2)*Real.exp (-(2*spatialRate)*dist l k) by positivity)
      nlinarith only [h]

/-- The spatial row includes coincident and nearby links. Its constant is
chosen before the lattice, the frozen region, and the output frames. -/
theorem scaled_covariance_weighted_sum (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (q : Link 4 R.n→ℍ) (hq : ∀l,‖q l‖≤1) (l : Link 4 R.n) :
    (∑k,Real.exp (spatialRate*dist l k)*
      |covariance (scaledMeanMark R l (q l)) (scaledMeanMark R k (q k)) (system R W).law|)≤
      (9216*R.β/centerGap*Real.exp (updateRate/2))*exponentialVolumeBound 4 spatialRate := by
  let C:=9216*R.β/centerGap*Real.exp (updateRate/2)
  have hc : 0≤C:=by dsimp only [C];positivity [centerGap_pos,R.coupling]
  have he (d : ℝ) : Real.exp (spatialRate*d)*(C*Real.exp (-(2*spatialRate)*d))=
      C*Real.exp (-spatialRate*d) := by
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    ring
  calc
    _≤∑k,C*Real.exp (-spatialRate*dist l k) := by
      apply sum_le_sum
      intro k _
      exact (mul_le_mul_of_nonneg_left
        (scaled_covariance_decay R hδ hsmall W hW hr hb l k (q l) (q k) (hq l) (hq k))
        (Real.exp_nonneg _)).trans_eq (he _)
    _≤C*exponentialVolumeBound 4 spatialRate := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_dist_le (by decide : 0<4) spatialRate_pos l) hc

def outputScore (R : Chart) (W : Field R.n) (l : Link 4 R.n) (a : WilsonKernelOutputResponse.Frame) :
    C(WilsonRegularOutput.Space R,ℝ) := scaledMeanMark R l (WilsonKernelOutputResponse.generator a*quaternion (W l))

lemma outputScore_actual (R : Chart) (W : Field R.n) (l : Link 4 R.n)
    (a : WilsonKernelOutputResponse.Frame) (X : WilsonRegularOutput.Space R) :
    outputScore R W l a X=WilsonKernelOutputResponse.score (R.α*R.β) a
      (SU2WilsonAveragedPaths.mean (rootedChart R.n R.retained (coordinates R X)) l) (W l) := rfl

theorem outputScore_covariance_weighted_sum (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (a : Link 4 R.n→WilsonKernelOutputResponse.Frame) (l : Link 4 R.n) :
    (∑k,Real.exp (spatialRate*dist l k)*
      |covariance (outputScore R W l (a l)) (outputScore R W k (a k)) (system R W).law|)≤
      (9216*R.β/centerGap*Real.exp (updateRate/2))*exponentialVolumeBound 4 spatialRate :=
  scaled_covariance_weighted_sum R hδ hsmall W hW hr hb _
    (fun l=>generator_norm (a l) (W l)) l

end Mettapedia.QuantumTheory.YangMills.WilsonPosteriorSpatial
