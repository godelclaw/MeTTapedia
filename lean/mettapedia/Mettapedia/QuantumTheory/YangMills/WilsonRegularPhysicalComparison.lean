/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularPhysicalSources
import Mettapedia.ProbabilityTheory.GibbsFreeEnergyDerivative

/-!
# Normalized physical-source comparison for the regular Wilson law

The sourced laws retain the actual completed primitive Wilson action,
normalized averaged kernel, Haar terms and frozen exterior. Colour
tensorization and finite propagation sum local covariances without an
ambient-volume factor. A local remainder has variance at most
remainderCoefficient*(1+p)^6/beta; a physical beta-scaled score has
variance at most energyVarianceCoefficient*(1+p)^2 per plaquette.

The exact source rectangle compares normalized physical-source costs
under the primitive law and its full quadratic reference. A second
interpolation replaces the reference source by its full quadratic Taylor
polynomial. That polynomial is taken in the full rooted field before
freezing the exterior, not around the constrained regional minimum.
Every constant and linear term and both source normalizers are retained.

fixed_primitive_physical_source_comparison chooses cutoff
completionRadius and integration radius completionRadius/2 before
coupling and volume. For beta>=fixedThreshold(p), 4<=alpha<=8, retained
plaquette chords and frozen exterior coordinates <=p/sqrt(beta), any
region and selected plaquette set T satisfy

  |log E_primitive exp(sigma*beta*physicalEnergy T)
   - log E_quadratic exp(sigma*quadraticSource T)|
   <= sigma*normalizationCoefficient*(1+p)^4*card(T)/sqrt(beta).

The fixed positive interval 0<=sigma<=sourceRate and the error coefficient
precede volume, backgrounds, region, exterior and selected plaquettes.
The quadratic reference uses the same bounded chart. No untruncated
Gaussian determinant, exact minimum-shift matching, arbitrary-history
comparison, differentiated bad activity or full-Haar signed reserve is
inferred from this estimate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularPhysicalSources
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedRooted SU2WilsonAveragedResolvent SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonConditionalKinetic WilsonConditionalCenter WilsonConvexCompletion WilsonRegularCovariance
open WilsonRegularComparison WilsonLocalInsertions SU2WilsonAveragedEntropyLocality
open SU2WilsonSmallField.Spatial Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory LocalConvexity LogConcave CompactGibbsPolynomialMoments
open Mettapedia.Analysis.QuadraticCompletion
open _root_.ProbabilityTheory
open WilsonRegularThermalComparison (weights weightMass weightMass_pos weights_mass rate rate_pos rate_le)
open SU2WilsonAveragedSmallFieldVariance WilsonConditionalSourceVariance
open WilsonCycleResponse WilsonCycleSecondResponse
def remainderCoefficient : ℝ := 33*localThirdBudget^2*rawMoment 3
lemma remainderCoefficient_pos : 0<remainderCoefficient := by
  unfold remainderCoefficient
  positivity [localThirdBudget_pos,rawMoment_pos 3]
def varianceBudget (R : Chart) : ℝ := remainderCoefficient*(1+R.p)^6/R.β
lemma varianceBudget_pos (R : Chart) : 0<varianceBudget R := by
  unfold varianceBudget
  have hp : 0<1+R.p:=by linarith [R.thermal_nonneg]
  have hβ : 0<R.β:=by linarith [R.coupling]
  positivity [remainderCoefficient_pos]

namespace Profile
variable {R : Chart} (P : Profile R)

theorem regularTerm_square_mean
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (f : Index R.n) :
    (∫A,(regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2 ∂P.law)≤varianceBudget R := by
  let μ:=P.law
  have hK:=isCompact_closedBall (0 : R.region→Vector) R.r
  have hi (i : support R.n f) : Integrable (fun A : R.region→Vector=>
      ‖freezeCoordinates R.region R.exterior A i.val‖^6) μ:=by
    dsimp only [μ,Profile.law]
    rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
    exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _
      (by exact ((continuous_apply i.val).comp (contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous).norm.pow 6)
      hK 1).integrable le_rfl
  have hsum : Integrable (fun A : R.region→Vector=>∑i : support R.n f,
      ‖freezeCoordinates R.region R.exterior A i.val‖^6) μ:=integrable_finsetSum _ (fun i _=>hi i)
  have hR : Integrable (fun A=> (regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2) μ:=by
    dsimp only [μ,Profile.law]
    rw [←volume_restrict_closedBall_eq_ball _ R.radius_pos.ne']
    exact (memLp_tilted_compact volume (fun A=>-P.hamiltonian A) _
      (((regularTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le)
        R.retained f).continuous.comp (contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous).pow 2)
      hK 1).integrable le_rfl
  have hh : (∫A,(regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2 ∂μ)≤
      (R.β*localThirdBudget)^2*(∫A,∑i : support R.n f,
        ‖freezeCoordinates R.region R.exterior A i.val‖^6 ∂μ) := by
    rw [←integral_const_mul]
    apply integral_mono hR (hsum.const_mul _)
    intro A
    change (regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2≤_
    have hh:=(sq_le_sq₀ (abs_nonneg _)
      (by positivity [R.coupling,localThirdBudget_pos] : 0≤R.β*localThirdBudget*
        ‖restriction R.n f (freezeCoordinates R.region R.exterior A)‖^3)).mpr
          (WilsonRegularThermalComparison.regularTerm_local_cubic R f (freezeCoordinates R.region R.exterior A))
    rw [sq_abs,mul_pow,←pow_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (CompactGibbsPolynomialMoments.pi_norm_pow_le_sum
      (restriction R.n f (freezeCoordinates R.region R.exterior A)) 6 (by norm_num)) (sq_nonneg _))
  rw [integral_finsetSum _ (fun i _=>hi i)] at hh
  have hmoment : (∑i : support R.n f,∫A,‖freezeCoordinates R.region R.exterior A i.val‖^6 ∂μ)≤
      33*(rawMoment 3*(1+R.p)^6/R.β^3) := by
    calc
      _≤∑_i : support R.n f,rawMoment 3*(1+R.p)^6/R.β^3:=
        sum_le_sum (fun i _=>by simpa only [show (2*3:ℕ)=6 by norm_num] using frozen_moment P hext i.val 3)
      _=(Fintype.card (support R.n f):ℝ)*(rawMoment 3*(1+R.p)^6/R.β^3):=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show Fintype.card (support R.n f)≤33 by simpa only [Fintype.card_coe] using support_card R.n f))
        (by positivity [rawMoment_pos 3,R.coupling])
  apply hh.trans
  have h:=mul_le_mul_of_nonneg_left hmoment (sq_nonneg (R.β*localThirdBudget))
  convert! h using 1
  unfold varianceBudget remainderCoefficient
  field_simp [show R.β≠0 by linarith [R.coupling]]

end Profile

def tensorization : ℝ := (3+8*(upperBudget+sourceBudget)/centerGap)^12
lemma tensorization_pos : 0<tensorization := by
  unfold tensorization
  positivity [upperBudget_pos,sourceBudget_pos,centerGap_pos]
def updateRate : ℝ := 1/(4096*tensorization)
lemma updateRate_pos : 0<updateRate := by unfold updateRate;positivity [tensorization_pos]
def spatialRate : ℝ := updateRate/64
lemma spatialRate_pos : 0<spatialRate := by unfold spatialRate;positivity [updateRate_pos]
def comparisonConstant : ℝ := 3332*Real.exp (updateRate/2)*exponentialVolumeBound 4 (2*spatialRate)
lemma comparisonConstant_nonneg : 0≤comparisonConstant := by
  unfold comparisonConstant exponentialVolumeBound
  positivity

namespace Profile
variable {R : Chart} (P : Profile R)

def system : FiniteRangeGibbs R.region (Fin 4096) (Link 4 R.n) where
  r := R.r
  radius_pos := R.radius_pos
  colour := fun i=>colour R.n i.val
  position := fun i=>origin R.n 0 i.val
  range := 4
  range_pos := by norm_num
  logWeight := ⟨fun B=>-P.hamiltonian (closedBallPiInclusion R.r B),
    (P.smooth.continuous.comp (continuous_closedBallPiInclusion R.r)).neg⟩

lemma measurePreserving : MeasurePreserving (closedBallPiInclusion R.r) P.system.law P.law :=
  measurePreserving_closedBallPiInclusion_tilted R.radius_pos P.hamiltonian

lemma variance_contract (F : (R.region→Vector)→ℝ) (hF : MemLp F 2 P.law) :
    variance F P.law≤tensorization*∑a,variance (F-P.law[F | R.outside a]) P.law := by
  have hb : 0<R.β:=by linarith [R.coupling]
  have h:=euclideanBlock_variance_colours_le R.radius_pos (by linarith [R.radius_pos] : 2*R.r<3*R.r)
    P.hamiltonian (fun _ _=>P.smooth.contDiffAt.of_le (by norm_num))
    (c:=R.β*centerGap/4) (C:=R.β*(upperBudget+sourceBudget))
    (by positivity [centerGap_pos]) (by positivity [upperBudget_pos,sourceBudget_pos])
    (fun B _ A=>P.lower B A) (fun B _ A=>P.upper B A)
    12 (by norm_num) (fun i : R.region=>colour R.n i.val) F hF
  have he : (3+2*(R.β*(upperBudget+sourceBudget))/(R.β*centerGap/4))^12=tensorization := by
    unfold tensorization
    congr 1
    field_simp [hb.ne',centerGap_pos.ne']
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

lemma variance_heatBath (F : C(P.system.Field,ℝ)) :
    variance (P.system.heatBath F) P.system.law≤Real.exp (-updateRate)*variance F P.system.law := by
  have := P.probability
  have := P.system.probability
  have hF:=P.system.memLp F 2
  have hAT:=variance_contract_pullback P.measurePreserving
    (measurableEmbedding_closedBallPiInclusion R.r) R.outside R.outside_le tensorization P.variance_contract
    F F.continuous.measurable hF
  have he (a : Fin 4096) : MeasurableSpace.comap (closedBallPiInclusion R.r) (R.outside a)=P.system.outside a :=
    comap_closedBallPiInclusion_subtype R.r (fun i : R.region=>colour R.n i.val≠a)
  simp_rw [he] at hAT
  rw [variance_congr (P.system.heatBath_condExp F)]
  have h:=variance_averageCondExp_le_exp P.system.outside P.system.outside_le F hF tensorization_pos hAT
  simpa only [Fintype.card_fin,Nat.cast_ofNat,updateRate,neg_div] using h

def term (f : Index R.n) (B : Tangent R.n) : ℝ := WilsonRegularComparison.term R P.base.weights f B-
  if f∈factors P.selected then P.strength*completedTerm R.n R.β R.α R.cutoff R.retained f B else 0

lemma sum_term (B : Tangent R.n) : (∑f : Index R.n,P.term f B)=P.full B := by
  unfold term full fullHamiltonian completedSource
  rw [sum_sub_distrib]
  congr 1
  classical
  simp only [←mul_sum,Finset.sum_ite_mem,Finset.univ_inter]

lemma term_depends (f : Index R.n) : _root_.DependsOn (P.term f) {i | i∈support R.n f} := by
  intro B C h
  unfold term
  rw [WilsonRegularComparison.term_depends R P.base.weights f h]
  by_cases hf : f∈factors P.selected
  · rw [ite_eq_left hf,ite_eq_left hf,completedTerm_depends R.n R.β R.α R.cutoff R.retained f h]
  · rw [ite_eq_right hf,ite_eq_right hf]

def interactions : P.system.Interactions (Index R.n) where
  term := fun f B=>-P.term f (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B))
  support := fun f=>univ.filter (fun i : R.region=>i.val∈support R.n f)
  sum_eq := by intro B;simp only [system,ContinuousMap.coe_mk,hamiltonian,sum_neg_distrib,P.sum_term]
  depends := by
    intro f B C hBC
    apply congrArg Neg.neg
    apply P.term_depends
    intro i hi
    by_cases hs : i∈R.region
    · simpa only [freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using
        congrArg Subtype.val (hBC ⟨i,hs⟩ (by simpa using hi))
    · simp only [freezeCoordinates_apply,dite_eq_right hs]
  colour := by
    intro f i hi j hj he
    exact Subtype.ext (colour_separates R.n f i.val j.val (by simpa using hi) (by simpa using hj) he)
  spatial := by
    intro f i hi j hj
    exact support_distance R.n f i.val j.val (by simpa using hi) (by simpa using hj)

lemma locality : P.system.Locality:=P.interactions.locality

theorem covariance_decay (l k : Link 4 R.n) (F G : C(P.system.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (P.system.ball 4 l) F)
    (hG : WilsonLocalResponse.DependsOn (P.system.ball 4 k) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hVF : variance F P.system.law≤A) (hVG : variance G P.system.law≤B) :
    |covariance F G P.system.law|≤
      (Real.sqrt (A*B)*Real.exp (updateRate/2))*Real.exp (-(2*spatialRate)*dist l k) := by
  have h:=P.system.covariance_decay_two_budgets P.locality updateRate updateRate_pos
    P.variance_heatBath l k F G hF hG hA hB hVF hVG
  have he : updateRate/(8*P.system.range)=2*spatialRate := by
    change updateRate/(8*4)=2*spatialRate
    unfold spatialRate
    ring
  simpa only [he] using h

abbrev mark (f : Index R.n) : C(P.system.Field,ℝ) := P.base.mark f
lemma mark_depends (f : Index R.n) (i : RootIndex R.n) (hi : i∈support R.n f) :
    WilsonLocalResponse.DependsOn (P.system.ball 4 (origin R.n 0 i)) (P.mark f) := P.base.mark_depends f i hi
lemma mark_zero_of_empty (f : Index R.n) (hf : support R.n f=∅) : P.mark f=0 := P.base.mark_zero_of_empty f hf

lemma mark_variance
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (f : Index R.n) :
    variance (P.mark f) P.system.law≤varianceBudget R := by
  have := P.system.probability
  have hh:=P.regularTerm_square_mean hext f
  have he : (∫A,(regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2 ∂P.law)=∫A,(P.mark f A)^2 ∂P.system.law := by
    symm
    exact P.measurePreserving.integral_comp (measurableEmbedding_closedBallPiInclusion R.r)
      (fun A : R.region→Vector=>(regularTerm R.n R.β R.α R.cutoff R.retained f
        (freezeCoordinates R.region R.exterior A))^2)
  rw [he] at hh
  exact (variance_le_expectation_sq (P.mark f).continuous.aestronglyMeasurable).trans hh

end Profile

def energyVarianceBudget (R : Chart) : ℝ := energyVarianceCoefficient*(1+R.p)^2
lemma energyVarianceBudget_pos (R : Chart) : 0<energyVarianceBudget R := by
  unfold energyVarianceBudget
  positivity [energyVarianceCoefficient_pos,show 0<1+R.p by linarith [R.thermal_nonneg]]
def comparisonBudget (R : Chart) : ℝ := comparisonConstant*Real.sqrt (energyVarianceBudget R*varianceBudget R)
lemma comparisonBudget_nonneg (R : Chart) : 0≤comparisonBudget R :=
  mul_nonneg comparisonConstant_nonneg (Real.sqrt_nonneg _)

namespace Profile
variable {R : Chart} (P : Profile R)

def physicalMark (q : Plaquette 4 (doubleIndex R.n)) : C(P.system.Field,ℝ) :=
  ⟨fun B=>completedTerm R.n R.β R.α R.cutoff R.retained (.inl (.inl q))
    (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B)),
  (completedTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained _).continuous.comp
    ((contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous.comp
      (continuous_closedBallPiInclusion R.r))⟩

lemma physicalMark_depends (q : Plaquette 4 (doubleIndex R.n)) :
    WilsonLocalResponse.DependsOn (P.system.ball 4 (factorOrigin R.n (.inl q))) (P.physicalMark q) := by
  intro B C hBC
  apply completedTerm_depends
  intro i hi
  by_cases hs : i∈R.region
  · have hd:=(root_factor_distance R.n (.inl q) i hi).trans (by norm_num : (2:ℝ)≤4)
    have hm : (⟨i,hs⟩ : R.region)∈P.system.ball 4 (factorOrigin R.n (.inl q)) := by
      simpa only [FiniteRangeGibbs.mem_ball,system,dist_comm] using hd
    simpa only [freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using
      congrArg Subtype.val (hBC ⟨i,hs⟩ hm)
  · simp only [freezeCoordinates_apply,dite_eq_right hs]

lemma physicalMark_eq (q : Plaquette 4 (doubleIndex R.n)) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) (B : P.system.Field) :
    P.physicalMark q B=R.β*physicalEnergy R {q} (closedBallPiInclusion R.r B) := by
  have hn:=WilsonRegularOutput.coordinates_bound R (by linarith [R.cutoff_pos]) hr hb B
  have hh:=completedSource_agrees R {q} (WilsonRegularOutput.coordinates R B) hn
  simpa only [completedSource,factors,Finset.image_singleton,Finset.sum_singleton,physicalMark,ContinuousMap.coe_mk,
    physicalEnergy,WilsonRegularOutput.coordinates] using hh

lemma physicalMark_variance (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (q : Plaquette 4 (doubleIndex R.n)) :
    variance (P.physicalMark q) P.system.law≤energyVarianceBudget R := by
  have hv:=P.physical_score_variance hext {q}
  simp only [Finset.card_singleton,Nat.cast_one,mul_one] at hv
  have he : (P.physicalMark q : P.system.Field→ℝ)=
      (fun A=>R.β*physicalEnergy R {q} A) ∘ closedBallPiInclusion R.r :=
    funext (fun B=>P.physicalMark_eq q hr hb B)
  rw [he]
  have hmeas : AEMeasurable (fun A=>R.β*physicalEnergy R {q} A) P.law :=
    (continuous_const.mul (physicalEnergy_smooth R {q}).continuous).measurable.aemeasurable
  rw [←variance_map (P.measurePreserving.map_eq.symm ▸ hmeas)
    P.measurePreserving.measurable.aemeasurable,P.measurePreserving.map_eq]
  exact hv

lemma sum_abs_covariance_mark_le
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (l : Link 4 R.n) (F : C(P.system.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (P.system.ball 4 l) F)
    {A : ℝ} (hA : 0≤A) (hVF : variance F P.system.law≤A) :
    (∑f : Index R.n,|covariance F (P.mark f) P.system.law|)≤
      comparisonConstant*Real.sqrt (A*varianceBudget R) := by
  have := P.system.probability
  let C:=Real.sqrt (A*varianceBudget R)*Real.exp (updateRate/2)
  have hC : 0≤C:=mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  let a:=fun i : RootIndex R.n=>Real.exp (-(2*spatialRate)*dist l (origin R.n 0 i))
  have ha (i : RootIndex R.n) : 0≤a i:=Real.exp_nonneg _
  have hf (f : Index R.n) : |covariance F (P.mark f) P.system.law|≤C*∑i∈support R.n f,a i := by
    rcases (support R.n f).eq_empty_or_nonempty with he|⟨i,hi⟩
    · rw [P.mark_zero_of_empty f he];simp [he]
    · exact (P.covariance_decay l (origin R.n 0 i) F (P.mark f) hF (P.mark_depends f i hi)
        hA (varianceBudget_pos R).le hVF (P.mark_variance hext f)).trans
        (mul_le_mul_of_nonneg_left (single_le_sum (fun j _=>ha j) hi) hC)
  have hs:=support_sum R.n a ha
  have hv:=sum_exp_origins (show 0<2*spatialRate by positivity [spatialRate_pos]) R.n 0 l
  norm_num only [SU2WilsonAveragedPressure.noiseMultiplicity,Nat.cast_ofNat] at hv
  calc
    _≤∑f : Index R.n,C*∑i∈support R.n f,a i:=sum_le_sum (fun f _=>hf f)
    _≤C*(68*∑i,a i):=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left hs hC
    _≤C*(68*(49*exponentialVolumeBound 4 (2*spatialRate))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) hC
    _=_:=by dsimp only [C,comparisonConstant];ring

theorem covariance_total_physical_compact (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    |covariance (fun B=>∑f : Index R.n,P.mark f B) (fun B=>∑q∈T,P.physicalMark q B) P.system.law|≤
      comparisonBudget R*T.card := by
  have := P.system.probability
  rw [covariance_comm,covariance_fun_sum_fun_sum'
    (fun q _=>P.system.memLp (P.physicalMark q) 2) (fun f _=>P.system.memLp (P.mark f) 2)]
  have hq (q : Plaquette 4 (doubleIndex R.n)) :
      (∑f : Index R.n,|covariance (P.physicalMark q) (P.mark f) P.system.law|)≤comparisonBudget R :=
    P.sum_abs_covariance_mark_le hext (factorOrigin R.n (.inl q)) (P.physicalMark q)
      (P.physicalMark_depends q) (energyVarianceBudget_pos R).le (P.physicalMark_variance hr hb hext q)
  calc
    _≤∑q∈T,|∑f : Index R.n,covariance (P.physicalMark q) (P.mark f) P.system.law|:=abs_sum_le_sum_abs _ _
    _≤∑q∈T,comparisonBudget R:=sum_le_sum (fun q _=>(abs_sum_le_sum_abs _ _).trans (hq q))
    _=_:=by simp only [sum_const,nsmul_eq_mul];ring

end Profile

def source (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) (B : R.region→Vector) : ℝ :=
  completedSource R T (freezeCoordinates R.region R.exterior B)
lemma source_smooth (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) : ContDiff ℝ 4 (source R T) :=
  (completedSource_smooth R T).comp (contDiff_freezeCoordinates R.region R.exterior)

lemma Profile.covariance_total_physical {R : Chart} (P : Profile R) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    |covariance (patch R univ) (source R T) P.law|≤comparisonBudget R*T.card := by
  rw [←P.measurePreserving.map_eq]
  rw [covariance_map ((patch_smooth R univ).continuous.aestronglyMeasurable)
    ((source_smooth R T).continuous.aestronglyMeasurable) P.measurePreserving.measurable.aemeasurable]
  have he : (source R T ∘ closedBallPiInclusion R.r : P.system.Field→ℝ)=
      fun B=>∑q∈T,P.physicalMark q B := by
    funext B
    simp only [source,completedSource,Function.comp_apply]
    rw [sum_factors]
    rfl
  rw [he]
  exact P.covariance_total_physical_compact hr hb hext T

def rectangle (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate)
    {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) : Profile R where
  base:=⟨fun _=>s,fun _=>abs_le.mpr ⟨by linarith only [hs.1],hs.2⟩⟩
  selected:=T
  strength:=σ*t
  nonneg:=mul_nonneg hσ ht.1
  small:=(mul_le_of_le_one_right hσ ht.2).trans hσr

lemma rectangle_hamiltonian (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate)
    {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    (rectangle R T hσ hσr hs ht).hamiltonian=
      GibbsSpatialComparison.perturbedHamiltonian (zeroProfile R).hamiltonian (patch R univ)
        (fun A=>σ*source R T A) (s,t) := by
  funext A
  simp only [rectangle,Profile.hamiltonian,Profile.full,GibbsSpatialComparison.perturbedHamiltonian,
    WilsonRegularComparison.Profile.hamiltonian,zeroProfile,fullHamiltonian,WilsonRegularComparison.term,
    patch,source,sum_add_distrib,zero_mul,add_zero,←mul_sum]
  ring

theorem sourceCost_comparison (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate) :
    |GibbsSpatialComparison.sourceCost R.r R.hamiltonian (fun A=>σ*source R T A)-
      GibbsSpatialComparison.sourceCost R.r (zeroProfile R).hamiltonian (fun A=>σ*source R T A)|≤
      σ*comparisonBudget R*T.card := by
  let H:=(zeroProfile R).hamiltonian
  let B:=patch R univ
  let F:=fun A=>σ*source R T A
  have hH : ContDiff ℝ 2 H:=(zeroProfile R).smooth.of_le (by norm_num)
  have hB : ContDiff ℝ 2 B:=(patch_smooth R univ).of_le (by norm_num)
  have hF : ContDiff ℝ 2 F:=(contDiff_const.mul (source_smooth R T)).of_le (by norm_num)
  let g : (ℝ×ℝ)→ℝ:=fun p=>GibbsSpatialComparison.freeEnergy R.r
    (GibbsSpatialComparison.perturbedHamiltonian H B F p)
  have hg : ContDiff ℝ 2 g:=GibbsSpatialComparison.contDiff_freeEnergy_perturbedHamiltonian
    R.radius_pos H B F hH hB hF
  have hbound (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |fderiv ℝ (fderiv ℝ g) (s,t) (1,0) (0,1)|≤σ*comparisonBudget R*T.card := by
    rw [GibbsSpatialComparison.hessian_freeEnergy_perturbedHamiltonian R.radius_pos H B F hH hB hF]
    have he:=rectangle_hamiltonian R T hσ hσr hs ht
    change (rectangle R T hσ hσr hs ht).hamiltonian=GibbsSpatialComparison.perturbedHamiltonian H B F (s,t) at he
    rw [←he]
    change |covariance (patch R univ) (fun A=>σ*source R T A) (rectangle R T hσ hσr hs ht).law|≤_
    rw [covariance_const_mul_right,abs_mul,abs_of_nonneg hσ]
    exact (mul_le_mul_of_nonneg_left
      ((rectangle R T hσ hσr hs ht).covariance_total_physical hr hb hext T) hσ).trans_eq (by ring)
  have h:=abs_four_point_increment_le g (0,0) (1,0) (0,1)
    (fun s hs t ht=>hg.contDiffAt) (by
      intro s hs t ht
      simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,Prod.mk_add_mk,zero_add,add_zero]
        using hbound s hs t ht)
  simp only [Prod.mk_add_mk,zero_add,add_zero] at h
  change |g (1,1)-g (1,0)-g (0,1)+g (0,0)|≤_ at h
  have he00 : GibbsSpatialComparison.perturbedHamiltonian H B F (0,0)=H:=by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  have he01 : GibbsSpatialComparison.perturbedHamiltonian H B F (0,1)=H-F:=by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  have he10 : GibbsSpatialComparison.perturbedHamiltonian H B F (1,0)=H+B:=by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  have he11 : GibbsSpatialComparison.perturbedHamiltonian H B F (1,1)=H+B-F:=by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  dsimp only [g] at h
  rw [he00,he01,he10,he11] at h
  have he : |GibbsSpatialComparison.sourceCost R.r (H+B) F-GibbsSpatialComparison.sourceCost R.r H F|=
      |GibbsSpatialComparison.freeEnergy R.r (H+B-F)-GibbsSpatialComparison.freeEnergy R.r (H+B)-
        GibbsSpatialComparison.freeEnergy R.r (H-F)+GibbsSpatialComparison.freeEnergy R.r H| := by
    unfold GibbsSpatialComparison.sourceCost
    rw [show (GibbsSpatialComparison.freeEnergy R.r (H+B)-GibbsSpatialComparison.freeEnergy R.r (H+B-F))-
      (GibbsSpatialComparison.freeEnergy R.r H-GibbsSpatialComparison.freeEnergy R.r (H-F))=
      -(GibbsSpatialComparison.freeEnergy R.r (H+B-F)-GibbsSpatialComparison.freeEnergy R.r (H+B)-
        GibbsSpatialComparison.freeEnergy R.r (H-F)+GibbsSpatialComparison.freeEnergy R.r H) by ring,abs_neg]
  rw [←he] at h
  have hsum : H+B=R.hamiltonian:=WilsonRegularComparison.oneProfile_add R
  rw [hsum] at h
  exact h


namespace Profile
variable {R : Chart} (P : Profile R)

lemma mean_mark_abs_le
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (f : Index R.n) :
    |∫B,P.mark f B ∂P.system.law|≤Real.sqrt (varianceBudget R) := by
  have := P.system.probability
  have hs:=P.regularTerm_square_mean hext f
  have he : (∫A,(regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior A))^2 ∂P.law)=∫B,(P.mark f B)^2 ∂P.system.law := by
    symm
    exact P.measurePreserving.integral_comp (measurableEmbedding_closedBallPiInclusion R.r)
      (fun A : R.region→Vector=>(regularTerm R.n R.β R.α R.cutoff R.retained f
        (freezeCoordinates R.region R.exterior A))^2)
  rw [he] at hs
  have hv:=variance_nonneg (P.mark f) P.system.law
  rw [variance_eq_sub (P.system.memLp (P.mark f) 2)] at hv
  simp only [Pi.pow_apply] at hv
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (varianceBudget_pos R).le]
  linarith only [hs,hv]

lemma mean_patch_abs_le
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β) (I : Finset (Index R.n)) :
    |∫A,patch R I A ∂P.law|≤Real.sqrt (varianceBudget R)*I.card := by
  have := P.system.probability
  have he : (∫A,patch R I A ∂P.law)=∫B,∑f∈I,P.mark f B ∂P.system.law := by
    symm
    exact P.measurePreserving.integral_comp (measurableEmbedding_closedBallPiInclusion R.r) (patch R I)
  rw [he,integral_finsetSum I (fun f _=>(P.system.memLp (P.mark f) 2).integrable (by norm_num))]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun f _=>P.mean_mark_abs_le hext f)).trans_eq
    (by simp only [sum_const,nsmul_eq_mul];ring))

end Profile

def quadraticSource (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) (A : R.region→Vector) : ℝ :=
  ∑f∈factors T,quadraticTerm R f (freezeCoordinates R.region R.exterior A)

lemma source_decomposition (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    source R T=quadraticSource R T+patch R (factors T) := by
  funext A
  unfold source completedSource quadraticSource patch
  simp only [Pi.add_apply,←sum_add_distrib]
  apply sum_congr rfl
  intro f _
  rfl

lemma factors_card {n : ℕ} (T : Finset (Plaquette 4 (doubleIndex n))) : (factors T).card=T.card :=
  card_image_of_injective _ (fun _a _b h=>Sum.inl.inj (Sum.inl.inj h))

def extractionProfile (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : Profile R where
  base:=⟨fun f=>if f∈factors T then σ*u else 0,by
    intro f
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg hσ hu.1)]
      exact ((mul_le_of_le_one_right hσ hu.2).trans hσr).trans (sourceRate_le_half.trans (by norm_num))
    · simp⟩
  selected:=T
  strength:=σ
  nonneg:=hσ
  small:=hσr

lemma extractionProfile_hamiltonian (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    (extractionProfile R T hσ hσr hu).hamiltonian=
      fun A=>(zeroProfile R).hamiltonian A-σ*source R T A+u*(σ*patch R (factors T) A) := by
  funext A
  simp only [extractionProfile,Profile.hamiltonian,Profile.full,
    WilsonRegularComparison.Profile.hamiltonian,zeroProfile,fullHamiltonian,WilsonRegularComparison.term,
    patch,source,sum_add_distrib,ite_mul,zero_mul,add_zero,Finset.sum_ite_mem,Finset.univ_inter,←mul_sum]
  ring

theorem quadratic_source_comparison (R : Chart)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate) :
    |GibbsSpatialComparison.sourceCost R.r (zeroProfile R).hamiltonian (fun A=>σ*source R T A)-
      GibbsSpatialComparison.sourceCost R.r (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)|≤
      σ*Real.sqrt (varianceBudget R)*T.card := by
  let H:=fun A=>(zeroProfile R).hamiltonian A-σ*source R T A
  let F:=fun A=>σ*patch R (factors T) A
  let g:=fun u=>GibbsSpatialComparison.freeEnergy R.r (fun A=>H A+u*F A)
  let dg:=fun u=>∫A,F A ∂((volume.restrict (Metric.ball 0 R.r)).tilted (fun A=>-(H A+u*F A)))
  have hH : ContDiff ℝ 2 H:=((zeroProfile R).smooth.sub (contDiff_const.mul (source_smooth R T))).of_le (by norm_num)
  have hF : ContDiff ℝ 2 F:=(contDiff_const.mul (patch_smooth R (factors T))).of_le (by norm_num)
  have hd (u : ℝ) : HasDerivAt g (dg u) u:=GibbsSpatialComparison.hasDerivAt_freeEnergy_affine R.radius_pos H F hH hF u
  have hb (u : ℝ) (hu : u∈Ico (0:ℝ) 1) : ‖dg u‖≤σ*Real.sqrt (varianceBudget R)*T.card := by
    let P:=extractionProfile R T hσ hσr ⟨hu.1,hu.2.le⟩
    have he : P.hamiltonian=fun A=>H A+u*F A:=extractionProfile_hamiltonian R T hσ hσr ⟨hu.1,hu.2.le⟩
    change |∫A,σ*patch R (factors T) A ∂((volume.restrict (Metric.ball 0 R.r)).tilted
      (fun A=>-(H A+u*F A)))|≤_
    change |∫A,σ*patch R (factors T) A ∂((volume.restrict (Metric.ball 0 R.r)).tilted
      (-(fun A=>H A+u*F A)))|≤_
    rw [←he]
    change |∫A,σ*patch R (factors T) A ∂P.law|≤_
    rw [integral_const_mul,abs_mul,abs_of_nonneg hσ]
    have hh:=mul_le_mul_of_nonneg_left (P.mean_patch_abs_le hext (factors T)) hσ
    rw [factors_card] at hh
    exact hh.trans_eq (by ring)
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' (fun u _=>(hd u).hasDerivWithinAt) hb
  have he0 : (fun A=>H A+(0:ℝ)*F A)=H:=by ext A;simp
  have he1 : (fun A=>H A+(1:ℝ)*F A)=
      (fun A=>(zeroProfile R).hamiltonian A-σ*quadraticSource R T A) := by
    ext A
    have hdecomp:=congrFun (source_decomposition R T) A
    simp only [Pi.add_apply] at hdecomp
    dsimp only [H,F]
    rw [hdecomp]
    ring
  change |g 1-g 0|≤_ at hh
  dsimp only [g] at hh
  rw [he0,he1] at hh
  unfold GibbsSpatialComparison.sourceCost
  change |(GibbsSpatialComparison.freeEnergy R.r (zeroProfile R).hamiltonian-
      GibbsSpatialComparison.freeEnergy R.r H)-
    (GibbsSpatialComparison.freeEnergy R.r (zeroProfile R).hamiltonian-
      GibbsSpatialComparison.freeEnergy R.r (fun A=>(zeroProfile R).hamiltonian A-σ*quadraticSource R T A))|≤_
  convert! hh using 1
  congr 1
  ring

def normalizationCoefficient : ℝ := comparisonConstant*Real.sqrt (energyVarianceCoefficient*remainderCoefficient)+
  Real.sqrt remainderCoefficient
lemma normalizationCoefficient_nonneg : 0≤normalizationCoefficient := by
  unfold normalizationCoefficient
  positivity [comparisonConstant_nonneg]

lemma sqrt_varianceBudget (R : Chart) :
    Real.sqrt (varianceBudget R)=Real.sqrt remainderCoefficient*(1+R.p)^3/Real.sqrt R.β := by
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hp : 0≤(1+R.p)^3:=by positivity [R.thermal_nonneg]
  unfold varianceBudget
  rw [show remainderCoefficient*(1+R.p)^6=remainderCoefficient*((1+R.p)^3)^2 by ring,
    Real.sqrt_div (by positivity [remainderCoefficient_pos]) R.β,
    Real.sqrt_mul remainderCoefficient_pos.le,Real.sqrt_sq hp]

lemma comparisonBudget_eq (R : Chart) :
    comparisonBudget R=comparisonConstant*Real.sqrt (energyVarianceCoefficient*remainderCoefficient)*
      (1+R.p)^4/Real.sqrt R.β := by
  have hp : 0≤(1+R.p)^4:=by positivity
  have he : energyVarianceBudget R*varianceBudget R=
      (energyVarianceCoefficient*remainderCoefficient)*((1+R.p)^4)^2/R.β := by
    unfold energyVarianceBudget varianceBudget
    ring
  unfold comparisonBudget
  rw [he,Real.sqrt_div (by positivity [energyVarianceCoefficient_pos,remainderCoefficient_pos]) R.β,
    Real.sqrt_mul (mul_nonneg energyVarianceCoefficient_pos.le remainderCoefficient_pos.le),Real.sqrt_sq hp]
  ring

lemma combined_error_le (R : Chart) {σ : ℝ} (hσ : 0≤σ) (N : ℕ) :
    σ*comparisonBudget R*N+σ*Real.sqrt (varianceBudget R)*N≤
      σ*normalizationCoefficient*(1+R.p)^4*N/Real.sqrt R.β := by
  rw [comparisonBudget_eq,sqrt_varianceBudget]
  have hp : (1+R.p)^3≤(1+R.p)^4 := by
    apply (le_mul_of_one_le_right (by positivity [R.thermal_nonneg] : 0≤(1+R.p)^3)
      (by linarith [R.thermal_nonneg] : 1≤1+R.p)).trans_eq
    ring
  have hh:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg remainderCoefficient))
    (Real.sqrt_nonneg R.β)) (mul_nonneg hσ (Nat.cast_nonneg N))
  have h:=add_le_add_left hh (σ*(comparisonConstant*Real.sqrt (energyVarianceCoefficient*remainderCoefficient)*
    (1+R.p)^4/Real.sqrt R.β)*N)
  unfold normalizationCoefficient
  convert! h using 1 <;> ring

theorem quadratic_sourceCost_comparison (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate) :
    |GibbsSpatialComparison.sourceCost R.r R.hamiltonian (fun A=>σ*source R T A)-
      GibbsSpatialComparison.sourceCost R.r (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A)|≤
      σ*normalizationCoefficient*(1+R.p)^4*T.card/Real.sqrt R.β := by
  have h1:=sourceCost_comparison R hr hb hext T hσ hσr
  have h2:=quadratic_source_comparison R hext T hσ hσr
  exact ((abs_sub_le _ (GibbsSpatialComparison.sourceCost R.r (zeroProfile R).hamiltonian
    (fun A=>σ*source R T A)) _).trans (add_le_add h1 h2)).trans (combined_error_le R hσ T.card)

lemma quadraticSource_smooth (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n))) :
    ContDiff ℝ 4 (quadraticSource R T) :=
  ContDiff.sum (fun f _=>(quadraticTerm_smooth R f).comp (contDiff_freezeCoordinates R.region R.exterior))

theorem normalized_quadratic_source_comparison (R : Chart) (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate) :
    |Real.log (∫A,Real.exp (σ*source R T A) ∂R.law)-
      Real.log (∫A,Real.exp (σ*quadraticSource R T A) ∂(zeroProfile R).law)|≤
      σ*normalizationCoefficient*(1+R.p)^4*T.card/Real.sqrt R.β := by
  have h:=quadratic_sourceCost_comparison R hr hb hext T hσ hσr
  rw [GibbsSpatialComparison.sourceCost_eq_log_moment R.radius_pos R.hamiltonian (fun A=>σ*source R T A) R.smooth.continuous
      (continuous_const.mul (source_smooth R T).continuous),
    GibbsSpatialComparison.sourceCost_eq_log_moment R.radius_pos (zeroProfile R).hamiltonian (fun A=>σ*quadraticSource R T A) (zeroProfile R).smooth.continuous
      (continuous_const.mul (quadraticSource_smooth R T).continuous)] at h
  exact h

lemma integral_physical_eq_completed (R : Chart) (T : Finset (Plaquette 4 (doubleIndex R.n)))
    (hr : R.r≤R.cutoff/2) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2)
    (H : (R.region→Vector)→ℝ) (σ : ℝ) :
    (∫A,Real.exp (σ*R.β*physicalEnergy R T A)
      ∂((volume.restrict (Metric.ball 0 R.r)).tilted (fun A=>-H A)))=
    ∫A,Real.exp (σ*source R T A)
      ∂((volume.restrict (Metric.ball 0 R.r)).tilted (fun A=>-H A)) := by
  apply integral_congr_ae
  apply (tilted_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
  have hnorm : ‖A‖≤R.r:=(by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<R.r).le
  have hn:=norm_freezeCoordinates_le R.region R.exterior A (by linarith [R.cutoff_pos]) (hnorm.trans hr) hb
  unfold source physicalEnergy
  rw [completedSource_agrees R T _ hn]
  congr 1
  ring

theorem primitive_physical_source_comparison (R : Chart)
    (hr : R.r≤R.cutoff/2) (hthermal : R.p/Real.sqrt R.β≤R.cutoff/2)
    (hext : ∀i∉R.region,‖R.exterior i‖≤R.p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex R.n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate) :
    |Real.log (∫A,Real.exp (σ*R.β*physicalEnergy R T A)
      ∂((volume.restrict (Metric.ball 0 R.r)).tilted
        (fun A=>-WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained
          (freezeCoordinates R.region R.exterior A))))-
      Real.log (∫A,Real.exp (σ*quadraticSource R T A) ∂(zeroProfile R).law)|≤
      σ*normalizationCoefficient*(1+R.p)^4*T.card/Real.sqrt R.β := by
  have hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2:=fun i hi=>(hext i hi).trans hthermal
  rw [←R.law_eq_primitive hr hb]
  have he : (∫A,Real.exp (σ*R.β*physicalEnergy R T A) ∂R.law)=
      ∫A,Real.exp (σ*source R T A) ∂R.law:=integral_physical_eq_completed R T hr hb R.hamiltonian σ
  rw [he]
  exact normalized_quadratic_source_comparison R hr hb hext T hσ hσr

theorem fixed_primitive_physical_source_comparison {p β α : ℝ} (hp : 0≤p)
    (hβ : WilsonRegularThermalComparison.fixedThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (n : ℕ) (V : Link 4 n→SU2)
    (hV : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (S : Finset (RootIndex n)) (ξ : RootIndex n→Vector)
    (hext : ∀i∉S,‖ξ i‖≤p/Real.sqrt β) (T : Finset (Plaquette 4 (doubleIndex n)))
    {σ : ℝ} (hσ : 0≤σ) (hσr : σ≤sourceRate) :
    let R:=WilsonRegularThermalComparison.fixedChart hp hβ hα4 hα8 n V hV S ξ
    |Real.log (∫A,Real.exp (σ*β*physicalEnergy R T A)
      ∂((volume.restrict (Metric.ball 0 (completionRadius/2))).tilted
        (fun A=>-WilsonConditionalCenter.hamiltonian n β α V (freezeCoordinates S ξ A))))-
      Real.log (∫A,Real.exp (σ*quadraticSource R T A) ∂(zeroProfile R).law)|≤
      σ*normalizationCoefficient*(1+p)^4*T.card/Real.sqrt β := by
  exact primitive_physical_source_comparison
    (WilsonRegularThermalComparison.fixedChart hp hβ hα4 hα8 n V hV S ξ)
    le_rfl (WilsonRegularThermalComparison.fixedThreshold_margin hp hβ) hext T hσ hσr
end Mettapedia.QuantumTheory.YangMills.WilsonRegularPhysicalSources
