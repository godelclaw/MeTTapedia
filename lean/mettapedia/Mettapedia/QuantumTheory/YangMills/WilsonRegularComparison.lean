/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularCovariance
import Mettapedia.ProbabilityTheory.GibbsSpatialComparison

/-!
# Normalized local source comparison for the regular Wilson action

Interpolate every local cutoff Taylor remainder at once, retaining the
constant, linear and full quadratic data of the primitive Wilson, normalized
kernel and logarithmic Haar action. Coefficients in [-1,1] preserve the
proved counting-mass Hessian bounds and the exact factor supports. Thus the
same color tensorization and finite propagation give spatial covariance
uniformly along the full source/perturbation rectangle.

Write H0 for the full quadratic reference, Hhat = H0 + sum R_f and
F_I = sum_(f in I) R_f. Under normalized product-ball laws, the difference
between log E_Hhat exp(F_I) and log E_H0 exp(F_I) is bounded by
C * delta^2 * card I, with no ambient-volume factor. Here
C = 3332 * exp(updateRate/2) * exponentialVolumeBound 4 (2*spatialRate)
and delta = beta * localThirdBudget * cutoff^3. A root patch touches at
most 68 factors. At cutoff = p / sqrt beta this gives an explicit
C * localThirdBudget^2 * p^6 / beta error and a uniform threshold for any
positive requested local tolerance. Both source normalizers and all
source-induced means remain in the exact mixed log-partition identity.

This is a regular-sector comparison for the completed primitive conditional
action, with exact primitive-law agreement on its previously stated chart.
It does not replace a later generated prior by Wilson plaquettes, estimate
the full-Haar complement, or bound an arbitrary curvature source. Nor does
it establish all-order connected localization or preservation of the frozen
RG spatial rate. Those remain separate analytic obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
open WilsonRegularCovariance WilsonConvexCompletion WilsonConditionalCenter
open WilsonLocalInsertions WilsonBlockGauge SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAveragedResolvent SU2WilsonAveragedEntropyLocality
open SU2WilsonSmallField.Spatial
open Mettapedia.ProbabilityTheory LogConcave ConditionalMoments LocalConvexity
open Mettapedia.Analysis.QuadraticCompletion
open _root_.ProbabilityTheory

variable (R : Chart)
def quadraticTerm (f : Index R.n) : Tangent R.n → ℝ :=
  taylor (localTerm R.n R.β R.α R.retained f) ∘ restriction R.n f
lemma quadraticTerm_smooth (f : Index R.n) : ContDiff ℝ 4 (quadraticTerm R f) :=
  ((taylor_smooth _).comp (restriction R.n f).contDiff).of_le (by simp)
lemma quadraticTerm_hessian (f : Index R.n) (B A : Tangent R.n) :
    fderiv ℝ (fderiv ℝ (quadraticTerm R f)) B A A =
      fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 A A := by
  let F := localTerm R.n R.β R.α R.retained f
  let L := restriction R.n f
  have hF : ContDiffAt ℝ ω F 0 := localTerm_smooth R.n R.β R.α R.retained f 0 (by simp)
  have hc := completedTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f
  have hlocal := product_completed_smooth F R.cutoff_pos (fun x hx =>
    localTerm_smooth R.n R.β R.α R.retained f x (by have hh:=R.cutoff_le.trans completionRadius_le;linarith))
  have he := congrArg (fun M => M ![L A,L A])
    ((product_completed_germ F R.cutoff_pos).iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  change fderiv ℝ (fderiv ℝ (taylor F ∘ L)) B A A =
    fderiv ℝ (fderiv ℝ (completed F (productCutoff R.cutoff) ∘ L)) 0 A A
  rw [hessian_comp_linear _ ((taylor_smooth F).of_le (by simp)) L B A,
    hessian_comp_linear _ hlocal L 0 A,map_zero,he,taylor_second_eq F hF]

lemma regularTerm_hessian (f : Index R.n) (B A : Tangent R.n) :
    fderiv ℝ (fderiv ℝ (regularTerm R.n R.β R.α R.cutoff R.retained f)) B A A =
      fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) B A A -
      fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 A A := by
  have he : completedTerm R.n R.β R.α R.cutoff R.retained f =
    fun B => quadraticTerm R f B+regularTerm R.n R.β R.α R.cutoff R.retained f B := rfl
  rw [he,hessian_add _ _ ((quadraticTerm_smooth R f).of_le (by norm_num))
    ((regularTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f).of_le (by norm_num))]
  rw [quadraticTerm_hessian R f]
  rw [←he]
  ring

def term (w : Index R.n → ℝ) (f : Index R.n) (B : Tangent R.n) : ℝ :=
  quadraticTerm R f B+w f*regularTerm R.n R.β R.α R.cutoff R.retained f B
lemma term_smooth (w : Index R.n → ℝ) (f : Index R.n) : ContDiff ℝ 4 (term R w f) :=
  (quadraticTerm_smooth R f).add (contDiff_const.mul
    (regularTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f))
lemma term_hessian_error (w : Index R.n → ℝ) (hw : ∀f,|w f|≤1)
    (f : Index R.n) (B A : Tangent R.n) :
    |fderiv ℝ (fderiv ℝ (term R w f)) B A A-
      fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 A A| ≤
      R.β*localThirdBudget*R.cutoff*(1+cutoffBudget 33)^2*(∑i∈support R.n f,‖A i‖^2) := by
  have hs := regularTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f
  unfold term
  rw [hessian_add _ _ ((quadraticTerm_smooth R f).of_le (by norm_num))
      ((contDiff_const.mul hs).of_le (by norm_num)),
    hessian_const_mul _ _ (hs.of_le (by norm_num)),quadraticTerm_hessian R f,
    regularTerm_hessian R f]
  rw [show (fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 A A+
    w f*(fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) B A A-
    fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 A A))-
    fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 A A =
    w f*(fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) B A A-
    fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 A A) by ring,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hw f)).trans
  exact completedTerm_hessian_error R.n R.coupling (by linarith [R.width_lower]) R.width_upper
    R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f B A

def fullHamiltonian (w : Index R.n → ℝ) (B : Tangent R.n) : ℝ := ∑f,term R w f B
lemma fullHamiltonian_smooth (w : Index R.n → ℝ) : ContDiff ℝ 4 (fullHamiltonian R w) :=
  ContDiff.sum (fun f _ => term_smooth R w f)
lemma fullHamiltonian_error (w : Index R.n → ℝ) (hw : ∀f,|w f|≤1) (B A : Tangent R.n) :
    |fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B A A-
      fderiv ℝ (fderiv ℝ (WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained)) 0 A A| ≤
      R.β*completionBudget*R.cutoff*mass A := by
  have hg := congrArg (fun M => M ![A,A])
    ((completedHamiltonian_germ R.n R.β R.α R.cutoff_pos R.retained).iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hg
  rw [←hg]
  unfold fullHamiltonian completedHamiltonian
  rw [Mettapedia.Analysis.QuadraticCompletion.hessian_sum _ (term_smooth R w) B A,
    Mettapedia.Analysis.QuadraticCompletion.hessian_sum _
      (fun f => completedTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f) 0 A,
    ←sum_sub_distrib]
  calc
    _ ≤ ∑f,|fderiv ℝ (fderiv ℝ (term R w f)) B A A-
      fderiv ℝ (fderiv ℝ (completedTerm R.n R.β R.α R.cutoff R.retained f)) 0 A A| := abs_sum_le_sum_abs _ _
    _ ≤ ∑f,R.β*localThirdBudget*R.cutoff*(1+cutoffBudget 33)^2*(∑i∈support R.n f,‖A i‖^2) :=
      sum_le_sum (fun f _ => term_hessian_error R w hw f B A)
    _ ≤ (R.β*localThirdBudget*R.cutoff*(1+cutoffBudget 33)^2)*(68*∑i,‖A i‖^2) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (support_sum R.n (fun i=>‖A i‖^2) (fun _=>sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [R.coupling]) localThirdBudget_pos.le) R.cutoff_pos.le) (sq_nonneg _))
    _ = _ := by unfold completionBudget mass;ring



lemma fullHamiltonian_lower (w : Index R.n → ℝ) (hw : ∀f,|w f|≤1) (B A : Tangent R.n) :
    (R.β*centerGap/2)*mass A≤fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B A A := by
  have h0 := hamiltonian_hessian_lower R.n R.width_lower R.width_upper R.thermal_nonneg
    (by linarith [R.coupling]) R.thermal R.retained 0 A
    (fun i => by simpa using WilsonConditionalKinetic.calibratedRadius_pos.le) R.curvature
  have he := (abs_le.mp (fullHamiltonian_error R w hw B A)).1
  have hc : completionBudget*R.cutoff≤centerGap/2 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num) completionBudget_pos)).mp
      (R.cutoff_le.trans (min_le_right (1/132:ℝ) (centerGap/(2*completionBudget))))
    linarith only [hh]
  have hm : 0≤mass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith [R.coupling] : 0≤R.β)) hm
  nlinarith only [h0,he,hb]
lemma fullHamiltonian_upper (w : Index R.n → ℝ) (hw : ∀f,|w f|≤1) (B A : Tangent R.n) :
    fderiv ℝ (fderiv ℝ (fullHamiltonian R w)) B A A≤R.β*upperBudget*mass A := by
  have he := (abs_le.mp (fullHamiltonian_error R w hw B A)).2
  have h0 := (le_abs_self _).trans (hamiltonian_hessian_upper R.n
    (by linarith [R.width_lower]) R.width_upper R.coupling (r:=0) (by norm_num) (by norm_num)
    R.retained 0 A (by simp))
  have hc := mul_le_mul_of_nonneg_left R.cutoff_le completionBudget_pos.le
  have hm : 0≤mass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith [R.coupling] : 0≤R.β)) hm
  unfold upperBudget
  nlinarith only [he,h0,hb]
lemma term_depends (w : Index R.n → ℝ) (f : Index R.n) :
    _root_.DependsOn (term R w f) {i : RootIndex R.n | i∈support R.n f} := by
  intro B C h
  have he : restriction R.n f B=restriction R.n f C := by funext i;exact h i.val i.property
  simp only [term,quadraticTerm,regularTerm,Function.comp_apply,he]

def budget (R : Chart) : ℝ := R.β*localThirdBudget*R.cutoff^3
lemma budget_pos (R : Chart) : 0<budget (R:=R) := by
  unfold budget
  have hb : 0<R.β := by linarith [R.coupling]
  positivity [localThirdBudget_pos,R.cutoff_pos]

def comparisonConstant : ℝ :=
  3332*Real.exp (updateRate/2)*exponentialVolumeBound 4 (2*WilsonRegularCovariance.spatialRate)
lemma comparisonConstant_nonneg : 0≤comparisonConstant := by
  unfold comparisonConstant exponentialVolumeBound
  positivity

structure Profile where
  weights : Index R.n → ℝ
  bounded : ∀f,|weights f|≤1

namespace Profile
variable {R : Chart} (P : Profile R)
def hamiltonian (B : R.region → Vector) : ℝ :=
  fullHamiltonian R P.weights (freezeCoordinates R.region R.exterior B)
lemma smooth : ContDiff ℝ 4 P.hamiltonian :=
  (fullHamiltonian_smooth R P.weights).comp (contDiff_freezeCoordinates R.region R.exterior)
lemma hessian (B A : R.region → Vector) :
    fderiv ℝ (fderiv ℝ P.hamiltonian) B A A =
      fderiv ℝ (fderiv ℝ (fullHamiltonian R P.weights))
        (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A) (insertCoordinates R.region A) := by
  change fderiv ℝ (fderiv ℝ (fun y : R.region → Vector =>
    fullHamiltonian R P.weights (insertCoordinates R.region y+(fun i=>if i∈R.region then 0 else R.exterior i)))) B A A = _
  exact hessian_comp_affine_apply_on_open (fullHamiltonian R P.weights)
    (insertCoordinates R.region) (fun i=>if i∈R.region then 0 else R.exterior i) isOpen_univ
    ((fullHamiltonian_smooth R P.weights).of_le (by norm_num)).contDiffOn B A A (mem_univ _)
lemma lower (B A : R.region → Vector) :
    (R.β*centerGap/2)*(∑i,‖A i‖^2) ≤ fderiv ℝ (fderiv ℝ P.hamiltonian) B A A := by
  rw [P.hessian]
  simpa only [mass,sum_norm_sq_insertCoordinates] using
    fullHamiltonian_lower R P.weights P.bounded (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A)
lemma upper (B A : R.region → Vector) :
    fderiv ℝ (fderiv ℝ P.hamiltonian) B A A ≤ R.β*upperBudget*(∑i,‖A i‖^2) := by
  rw [P.hessian]
  simpa only [mass,sum_norm_sq_insertCoordinates] using
    fullHamiltonian_upper R P.weights P.bounded (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A)
def law : Measure (R.region → Vector) :=
  (volume.restrict (Metric.ball 0 R.r)).tilted (fun B => -P.hamiltonian B)
lemma probability : IsProbabilityMeasure P.law :=
  ball_tilted_probability P.hamiltonian R.radius_pos P.smooth.continuous.continuousOn

def system : FiniteRangeGibbs R.region (Fin 4096) (Link 4 R.n) where
  r := R.r
  radius_pos := R.radius_pos
  colour := fun i => colour R.n i.val
  position := fun i => origin R.n 0 i.val
  range := 4
  range_pos := by norm_num
  logWeight := ⟨fun B => -P.hamiltonian (closedBallPiInclusion R.r B),
    (P.smooth.continuous.comp (continuous_closedBallPiInclusion R.r)).neg⟩

lemma measurePreserving : MeasurePreserving (closedBallPiInclusion R.r) P.system.law P.law :=
  measurePreserving_closedBallPiInclusion_tilted R.radius_pos P.hamiltonian

lemma variance_contract (F : (R.region → Vector) → ℝ) (hF : MemLp F 2 P.law) :
    variance F P.law ≤ tensorization * ∑a,variance (F-P.law[F | R.outside a]) P.law :=
  R.variance_contract_for P.hamiltonian P.smooth P.lower P.upper F hF

lemma variance_heatBath (F : C(P.system.Field,ℝ)) :
    variance (P.system.heatBath F) P.system.law ≤ Real.exp (-updateRate)*variance F P.system.law := by
  have := P.probability
  have := P.system.probability
  have hF := P.system.memLp F 2
  have hAT := variance_contract_pullback P.measurePreserving
    (measurableEmbedding_closedBallPiInclusion R.r) R.outside R.outside_le tensorization
    P.variance_contract F F.continuous.measurable hF
  have he (a : Fin 4096) : MeasurableSpace.comap (closedBallPiInclusion R.r) (R.outside a)=P.system.outside a :=
    comap_closedBallPiInclusion_subtype R.r (fun i : R.region => colour R.n i.val≠a)
  simp_rw [he] at hAT
  rw [variance_congr (P.system.heatBath_condExp F)]
  have h := variance_averageCondExp_le_exp P.system.outside P.system.outside_le F hF tensorization_pos hAT
  simpa only [Fintype.card_fin,Nat.cast_ofNat,updateRate,neg_div] using h


def interactions : P.system.Interactions (Index R.n) where
  term := fun f B => -term R P.weights f
    (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B))
  support := fun f => univ.filter (fun i : R.region => i.val∈support R.n f)
  sum_eq := by intro B;simp only [system,ContinuousMap.coe_mk,hamiltonian,fullHamiltonian,sum_neg_distrib]
  depends := by
    intro f B C hBC
    apply congrArg Neg.neg
    apply term_depends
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
lemma locality : P.system.Locality := P.interactions.locality
theorem covariance_decay (l k : Link 4 R.n) (F G : C(P.system.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (P.system.ball 4 l) F)
    (hG : WilsonLocalResponse.DependsOn (P.system.ball 4 k) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hVF : variance F P.system.law≤A) (hVG : variance G P.system.law≤B) :
    |covariance F G P.system.law| ≤
      (Real.sqrt (A*B)*Real.exp (updateRate/2))*Real.exp (-(2*WilsonRegularCovariance.spatialRate)*dist l k) := by
  have h := P.system.covariance_decay_two_budgets P.locality updateRate updateRate_pos
    P.variance_heatBath l k F G hF hG hA hB hVF hVG
  have he : updateRate/(8*P.system.range)=2*WilsonRegularCovariance.spatialRate := by
    change updateRate/(8*4)=2*WilsonRegularCovariance.spatialRate
    unfold WilsonRegularCovariance.spatialRate
    ring
  simpa only [he] using h





def mark (f : Index R.n) : C(P.system.Field,ℝ) :=
  ⟨fun B => regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B)),
    (regularTerm_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f).continuous.comp
      ((contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous.comp
        (continuous_closedBallPiInclusion R.r))⟩
lemma mark_depends (f : Index R.n) (i : RootIndex R.n) (hi : i∈support R.n f) :
    WilsonLocalResponse.DependsOn (P.system.ball 4 (origin R.n 0 i)) (P.mark f) := by
  intro B C hBC
  apply regularTerm_depends
  intro j hj
  by_cases hs : j∈R.region
  · have hd := support_distance R.n f i j hi hj
    have hm : (⟨j,hs⟩ : R.region)∈P.system.ball 4 (origin R.n 0 i) := by
      simpa only [FiniteRangeGibbs.mem_ball,system] using hd
    simpa only [freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using
      congrArg Subtype.val (hBC ⟨j,hs⟩ hm)
  · simp only [freezeCoordinates_apply,dite_eq_right hs]
lemma mark_variance (f : Index R.n) : variance (P.mark f) P.system.law≤(budget (R:=R))^2 := by
  have := P.system.probability
  have hb (B : P.system.Field) : |P.mark f B|≤budget (R:=R) :=
    regularTerm_bound R.n R.coupling (by linarith [R.width_lower]) R.width_upper
      R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained f _
  have h := variance_le_sq_of_bounded
    (ae_of_all P.system.law (fun B => abs_le.mp (hb B))) (P.mark f).continuous.aemeasurable
  simpa only [sub_neg_eq_add,add_self_div_two] using h
lemma mark_zero_of_empty (f : Index R.n) (hf : support R.n f=∅) : P.mark f=0 := by
  ext B
  have he : restriction R.n f (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B))=0 := by
    ext i
    exact (by simpa [hf] using i.property : False).elim
  change localRemainder R.n R.β R.α R.cutoff R.retained f
    (restriction R.n f (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B)))=0
  rw [he]
  simp [localRemainder,remainder,taylor]

lemma sum_abs_covariance_mark_le (l : Link 4 R.n) (F : C(P.system.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (P.system.ball 4 l) F)
    {A : ℝ} (hA : 0≤A) (hVF : variance F P.system.law≤A) :
    (∑f : Index R.n,|covariance F (P.mark f) P.system.law|) ≤
      comparisonConstant*Real.sqrt (A*(budget (R:=R))^2) := by
  have := P.system.probability
  let C := Real.sqrt (A*(budget (R:=R))^2)*Real.exp (updateRate/2)
  have hC : 0≤C := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  let a := fun i : RootIndex R.n => Real.exp (-(2*WilsonRegularCovariance.spatialRate)*dist l (origin R.n 0 i))
  have ha (i : RootIndex R.n) : 0≤a i := Real.exp_nonneg _
  have hf (f : Index R.n) : |covariance F (P.mark f) P.system.law|≤C*∑i∈support R.n f,a i := by
    rcases (support R.n f).eq_empty_or_nonempty with he | ⟨i,hi⟩
    · rw [P.mark_zero_of_empty f he];simp [he]
    · exact (P.covariance_decay l (origin R.n 0 i) F (P.mark f) hF (P.mark_depends f i hi)
        hA (sq_nonneg _) hVF (P.mark_variance f)).trans
        (mul_le_mul_of_nonneg_left (single_le_sum (fun j _=>ha j) hi) hC)
  have hs := support_sum R.n a ha
  have hv := sum_exp_origins (show 0<2*WilsonRegularCovariance.spatialRate by
    positivity [WilsonRegularCovariance.spatialRate_pos]) R.n 0 l
  norm_num only [SU2WilsonAveragedPressure.noiseMultiplicity,Nat.cast_ofNat] at hv
  calc
    _ ≤ ∑f : Index R.n,C*∑i∈support R.n f,a i := sum_le_sum (fun f _=>hf f)
    _ ≤ C*(68*∑i,a i) := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left hs hC
    _ ≤ C*(68*(49*exponentialVolumeBound 4 (2*WilsonRegularCovariance.spatialRate))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) hC
    _ = _ := by dsimp only [C,comparisonConstant];ring

lemma sum_abs_covariance_mark_mark (f : Index R.n) :
    (∑g : Index R.n,|covariance (P.mark f) (P.mark g) P.system.law|) ≤
      comparisonConstant*(budget (R:=R))^2 := by
  rcases (support R.n f).eq_empty_or_nonempty with hf | ⟨i,hi⟩
  · rw [P.mark_zero_of_empty f hf]
    simpa using mul_nonneg comparisonConstant_nonneg (sq_nonneg (budget (R:=R)))
  · have h:=P.sum_abs_covariance_mark_le (origin R.n 0 i) (P.mark f) (P.mark_depends f i hi)
      (sq_nonneg _) (P.mark_variance f)
    simpa only [←pow_two,Real.sqrt_sq (sq_nonneg (budget (R:=R)))] using h

lemma covariance_total_patch_compact (I : Finset (Index R.n)) :
    |covariance (fun B=>∑f : Index R.n,P.mark f B) (fun B=>∑f∈I,P.mark f B) P.system.law| ≤
      comparisonConstant*(budget (R:=R))^2*I.card := by
  have := P.system.probability
  rw [covariance_comm,covariance_fun_sum_fun_sum'
    (fun f _=>P.system.memLp (P.mark f) 2) (fun f _=>P.system.memLp (P.mark f) 2)]
  calc
    _ ≤ ∑f∈I,|∑g : Index R.n,covariance (P.mark f) (P.mark g) P.system.law| := abs_sum_le_sum_abs _ _
    _ ≤ ∑f∈I,comparisonConstant*(budget (R:=R))^2 := sum_le_sum (fun f _=>
      (abs_sum_le_sum_abs _ _).trans (P.sum_abs_covariance_mark_mark f))
    _ = _ := by simp only [sum_const,nsmul_eq_mul];ring

end Profile



def patch (I : Finset (Index R.n)) (B : R.region → Vector) : ℝ :=
  ∑f∈I,regularTerm R.n R.β R.α R.cutoff R.retained f (freezeCoordinates R.region R.exterior B)
lemma patch_smooth (I : Finset (Index R.n)) : ContDiff ℝ 4 (patch R I) :=
  ContDiff.sum (fun f _ => (regularTerm_smooth R.n R.β R.α R.cutoff_pos
    (R.cutoff_le.trans completionRadius_le) R.retained f).comp (contDiff_freezeCoordinates R.region R.exterior))
lemma Profile.covariance_total_patch (P : Profile R) (I : Finset (Index R.n)) :
    |covariance (patch R univ) (patch R I) P.law| ≤
      comparisonConstant*(budget (R:=R))^2*I.card := by
  rw [←P.measurePreserving.map_eq]
  rw [covariance_map ((patch_smooth R univ).continuous.aestronglyMeasurable)
    ((patch_smooth R I).continuous.aestronglyMeasurable) P.measurePreserving.measurable.aemeasurable]
  exact P.covariance_total_patch_compact I

def zeroProfile : Profile R := ⟨fun _=>0,by simp⟩
def oneProfile : Profile R := ⟨fun _=>1,by simp⟩
lemma oneProfile_hamiltonian : (oneProfile R).hamiltonian=R.hamiltonian := by
  funext B
  unfold oneProfile Profile.hamiltonian fullHamiltonian Chart.hamiltonian completedHamiltonian
  apply sum_congr rfl
  intro f _
  simp only [term,quadraticTerm,Function.comp_apply,regularTerm,localRemainder,completedTerm,
    completed,one_mul]
lemma oneProfile_add : (zeroProfile R).hamiltonian+patch R univ=R.hamiltonian := by
  rw [←oneProfile_hamiltonian R]
  ext B
  simp only [zeroProfile,oneProfile,Profile.hamiltonian,fullHamiltonian,term,zero_mul,add_zero,one_mul,
    patch,Pi.add_apply,sum_add_distrib]

def rectangle (I : Finset (Index R.n)) {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) : Profile R where
  weights := fun f => s-(if f∈I then t else 0)
  bounded := by intro f;split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
lemma rectangle_hamiltonian (I : Finset (Index R.n)) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    (rectangle R I hs ht).hamiltonian=
      GibbsSpatialComparison.perturbedHamiltonian (zeroProfile R).hamiltonian (patch R univ) (patch R I) (s,t) := by
  ext B
  simp only [rectangle,zeroProfile,Profile.hamiltonian,fullHamiltonian,term,
    GibbsSpatialComparison.perturbedHamiltonian,patch,zero_mul,add_zero,
    sub_mul,sum_add_distrib,sum_sub_distrib,←mul_sum]
  simp only [ite_mul,zero_mul,sum_ite_mem,Finset.univ_inter,←mul_sum]
  ring

/-- All local Taylor remainders may be varied simultaneously. The normalized
source cost of a selected patch changes quadratically in their uniform size,
with its own factor count and no ambient-volume factor. -/
theorem sourceCost_comparison (I : Finset (Index R.n)) :
    |GibbsSpatialComparison.sourceCost R.r R.hamiltonian (patch R I)-
      GibbsSpatialComparison.sourceCost R.r (zeroProfile R).hamiltonian (patch R I)| ≤
      comparisonConstant*(budget (R:=R))^2*I.card := by
  let H := (zeroProfile R).hamiltonian
  let T := patch R univ
  let F := patch R I
  have hH : ContDiff ℝ 2 H := (zeroProfile R).smooth.of_le (by norm_num)
  have hT : ContDiff ℝ 2 T := (patch_smooth R univ).of_le (by norm_num)
  have hF : ContDiff ℝ 2 F := (patch_smooth R I).of_le (by norm_num)
  let g : (ℝ×ℝ)→ℝ := fun p => GibbsSpatialComparison.freeEnergy R.r
    (GibbsSpatialComparison.perturbedHamiltonian H T F p)
  have hg : ContDiff ℝ 2 g := GibbsSpatialComparison.contDiff_freeEnergy_perturbedHamiltonian
    R.radius_pos H T F hH hT hF
  have hb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |fderiv ℝ (fderiv ℝ g) (s,t) (1,0) (0,1)| ≤
        comparisonConstant*(budget (R:=R))^2*I.card := by
    rw [GibbsSpatialComparison.hessian_freeEnergy_perturbedHamiltonian R.radius_pos H T F hH hT hF]
    have he := rectangle_hamiltonian R I hs ht
    change (rectangle R I hs ht).hamiltonian=GibbsSpatialComparison.perturbedHamiltonian H T F (s,t) at he
    rw [←he]
    exact (rectangle R I hs ht).covariance_total_patch R I
  have h:=abs_four_point_increment_le g (0,0) (1,0) (0,1)
    (fun s hs t ht=>hg.contDiffAt) (by
      intro s hs t ht
      simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,Prod.mk_add_mk,zero_add,add_zero] using hb s hs t ht)
  simp only [Prod.mk_add_mk,zero_add,add_zero] at h
  change |g (1,1)-g (1,0)-g (0,1)+g (0,0)|≤_ at h
  have he00 : GibbsSpatialComparison.perturbedHamiltonian H T F (0,0)=H := by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  have he01 : GibbsSpatialComparison.perturbedHamiltonian H T F (0,1)=H-F := by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  have he10 : GibbsSpatialComparison.perturbedHamiltonian H T F (1,0)=H+T := by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  have he11 : GibbsSpatialComparison.perturbedHamiltonian H T F (1,1)=H+T-F := by ext a;simp [GibbsSpatialComparison.perturbedHamiltonian]
  dsimp only [g] at h
  rw [he00,he01,he10,he11] at h
  have he : |GibbsSpatialComparison.sourceCost R.r (H+T) F-GibbsSpatialComparison.sourceCost R.r H F|=
      |GibbsSpatialComparison.freeEnergy R.r (H+T-F)-GibbsSpatialComparison.freeEnergy R.r (H+T)-
        GibbsSpatialComparison.freeEnergy R.r (H-F)+GibbsSpatialComparison.freeEnergy R.r H| := by
    unfold GibbsSpatialComparison.sourceCost
    rw [show (GibbsSpatialComparison.freeEnergy R.r (H+T)-GibbsSpatialComparison.freeEnergy R.r (H+T-F))-
      (GibbsSpatialComparison.freeEnergy R.r H-GibbsSpatialComparison.freeEnergy R.r (H-F))=
      -(GibbsSpatialComparison.freeEnergy R.r (H+T-F)-GibbsSpatialComparison.freeEnergy R.r (H+T)-
        GibbsSpatialComparison.freeEnergy R.r (H-F)+GibbsSpatialComparison.freeEnergy R.r H) by ring,abs_neg]
  rw [←he] at h
  simpa only [H,T,F,oneProfile_add R] using h

/-- Both probability normalizers are retained. The quadratic reference keeps
its full constant and linear terms, so the source mean is not discarded. -/
theorem normalized_source_comparison (I : Finset (Index R.n)) :
    |Real.log (∫B,Real.exp (patch R I B) ∂R.law)-
      Real.log (∫B,Real.exp (patch R I B) ∂(zeroProfile R).law)| ≤
      comparisonConstant*(budget (R:=R))^2*I.card := by
  have h := sourceCost_comparison R I
  rw [GibbsSpatialComparison.sourceCost_eq_log_moment R.radius_pos R.hamiltonian (patch R I)
      R.smooth.continuous (patch_smooth R I).continuous,
    GibbsSpatialComparison.sourceCost_eq_log_moment R.radius_pos (zeroProfile R).hamiltonian (patch R I)
      (zeroProfile R).smooth.continuous (patch_smooth R I).continuous] at h
  exact h




def touching (T : Finset (RootIndex R.n)) : Finset (Index R.n) :=
  T.biUnion (fun i=>univ.filter (fun f=>i∈support R.n f))
lemma touching_card (T : Finset (RootIndex R.n)) : (touching R T).card≤68*T.card := by
  apply card_biUnion_le.trans
  have h := sum_le_sum (s:=T) (fun i _=>WilsonRegularCovariance.support_incidence R.n i)
  simpa [mul_comm] using h

/-- Removing a selected patch of primitive Taylor terms has a quadratically
small normalized source correction, even when every other remainder is present. -/
theorem normalized_patch_comparison (T : Finset (RootIndex R.n)) :
    |Real.log (∫B,Real.exp (patch R (touching R T) B) ∂R.law)-
      Real.log (∫B,Real.exp (patch R (touching R T) B) ∂(zeroProfile R).law)| ≤
      (68*comparisonConstant)*(budget (R:=R))^2*T.card := by
  have h := normalized_source_comparison R (touching R T)
  have hh := mul_le_mul_of_nonneg_left (show ((touching R T).card : ℝ)≤68*T.card by exact_mod_cast touching_card R T)
    (mul_nonneg comparisonConstant_nonneg (sq_nonneg (budget (R:=R))))
  exact h.trans (hh.trans_eq (by ring))

/-- Thermal normalization gives an explicit inverse-coupling error, with
fixed constants chosen before volume, retained backgrounds and the patch. -/
theorem thermal_source_comparison (I : Finset (Index R.n))
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) :
    |Real.log (∫B,Real.exp (patch R I B) ∂R.law)-
      Real.log (∫B,Real.exp (patch R I B) ∂(zeroProfile R).law)| ≤
      comparisonConstant*(thermalBudget R.β R.p)^2*I.card := by
  have h := normalized_source_comparison R I
  simpa only [budget,hthermal,thermal_budget (by linarith [R.coupling] : 0<R.β),thermalBudget] using h




lemma thermalBudget_square {β p : ℝ} (hβ : 0<β) :
    (thermalBudget β p)^2=localThirdBudget^2*p^6/β := by
  unfold thermalBudget
  rw [div_pow,mul_pow,Real.sq_sqrt hβ.le,←pow_mul]

theorem thermal_patch_comparison (T : Finset (RootIndex R.n))
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) :
    |Real.log (∫B,Real.exp (patch R (touching R T) B) ∂R.law)-
      Real.log (∫B,Real.exp (patch R (touching R T) B) ∂(zeroProfile R).law)| ≤
      (68*comparisonConstant*localThirdBudget^2*R.p^6/R.β)*T.card := by
  have h := normalized_patch_comparison R T
  rw [budget,hthermal,thermal_budget (by linarith [R.coupling] : 0<R.β),
    ←thermalBudget,thermalBudget_square (by linarith [R.coupling] : 0<R.β)] at h
  exact h.trans_eq (by ring)

/-- This threshold depends only on the thermal-window parameter and requested
local comparison error, before any volume or boundary values. -/
def comparisonThreshold (p ε : ℝ) : ℝ :=
  max (completionThreshold p) (68*comparisonConstant*localThirdBudget^2*p^6/ε)

theorem thermal_patch_comparison_small (T : Finset (RootIndex R.n))
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) {ε : ℝ} (hε : 0<ε)
    (hβ : comparisonThreshold R.p ε≤R.β) :
    |Real.log (∫B,Real.exp (patch R (touching R T) B) ∂R.law)-
      Real.log (∫B,Real.exp (patch R (touching R T) B) ∂(zeroProfile R).law)| ≤ ε*T.card := by
  have h := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hβ)
  apply (thermal_patch_comparison R T hthermal).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by linarith [R.coupling] : 0<R.β)).mpr
  simpa only [mul_comm ε R.β] using h

end Mettapedia.QuantumTheory.YangMills.WilsonRegularComparison
