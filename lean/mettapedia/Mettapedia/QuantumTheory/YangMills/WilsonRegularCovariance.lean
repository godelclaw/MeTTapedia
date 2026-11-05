/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Combinatorics.FiniteSupportColoring
import Mettapedia.QuantumTheory.YangMills.WilsonLocalInsertions
import Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallFieldSpatial

/-!
# Spatial covariance of the completed Wilson conditional reference

The globally convex local completion is built from the actual normalized
kernel and logarithmic Haar potential, retaining their full quadratic data
and their values on the agreement chart. Its normalized product-ball law
has exponential spatial covariance decay. Colour
tensorization uses the full upper/lower Hessian ratio; diagonal dominance
is not assumed. Freezing any coordinate subset preserves the constants.

These are estimates for the explicitly completed reference. Comparing it
with a later generated prior and reconstructing the unconditioned Haar
law still require local sourced normalization and bad-region payments.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set
open scoped Classical Quaternion Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularCovariance
open WilsonConvexCompletion WilsonConditionalCenter
open WilsonBlockGauge SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAveragedResolvent SU2WilsonAveragedEntropyLocality
open SU2WilsonSmallField.Spatial
open Mettapedia.ProbabilityTheory LogConcave ConditionalMoments LocalConvexity
open _root_.ProbabilityTheory

lemma support_incidence (n : ℕ) (i : RootIndex n) :
    (univ.filter (fun f : Index n => i ∈ support n f)).card ≤ 68 := by
  have h := support_sum n (fun j => if j=i then (1:ℝ) else 0)
    (fun j => by split_ifs <;> norm_num)
  have hh : ((univ.filter (fun f : Index n => i ∈ support n f)).card : ℝ) ≤ 68 := by
    simpa using h
  exact_mod_cast hh

lemma exists_colours (n : ℕ) : ∃ c : RootIndex n → Fin 4096,
    ∀ f, ∀ i ∈ support n f, ∀ j ∈ support n f, c i=c j → i=j :=
  Mettapedia.Combinatorics.FiniteSupportColoring.exists_colouring (support n)
    (support_card n) (support_incidence n) (by norm_num)

def colour (n : ℕ) : RootIndex n → Fin 4096 := (exists_colours n).choose
lemma colour_separates (n : ℕ) (f : Index n) (i j : RootIndex n)
    (hi : i ∈ support n f) (hj : j ∈ support n f) (he : colour n i=colour n j) : i=j :=
  (exists_colours n).choose_spec f i hi j hj he

lemma support_distance (n : ℕ) (f : Index n) (i j : RootIndex n)
    (hi : i ∈ support n f) (hj : j ∈ support n f) :
    dist (origin n 0 i) (origin n 0 j) ≤ 4 := by
  cases f with
  | inl f =>
    by_contra h
    rcases factor_separates n i j (lt_of_not_ge h) f with h | h
    · exact h hi
    · exact h hj
  | inr k =>
    have hi' : i=k := by simpa [WilsonConvexCompletion.support] using hi
    have hj' : j=k := by simpa [WilsonConvexCompletion.support] using hj
    simp [hi',hj']

def upperBudget : ℝ := hessianUpper+completionBudget*completionRadius
lemma upperBudget_pos : 0<upperBudget :=
  add_pos hessianUpper_pos (mul_pos completionBudget_pos completionRadius_pos)
def tensorization : ℝ := (3+4*upperBudget/centerGap)^12
lemma tensorization_pos : 0<tensorization := by
  unfold tensorization
  positivity [upperBudget_pos,centerGap_pos]
def updateRate : ℝ := 1/(4096*tensorization)
lemma updateRate_pos : 0<updateRate := by unfold updateRate; positivity [tensorization_pos]
def spatialRate : ℝ := updateRate/64
lemma spatialRate_pos : 0<spatialRate := div_pos updateRate_pos (by norm_num)

lemma completed_gap_of_radius (n : ℕ) {β α p r : ℝ} (hβ : 1≤β)
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p)
    (hlarge : WilsonConditionalKinetic.thermalThreshold 4 p≤β)
    (hr : 0<r) (hrr : r≤completionRadius) (V : Link 4 n → SU2)
    (hV : ∀ q : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (B A : SU2WilsonAveragedRooted.Tangent n) :
    (β*centerGap/2)*mass A ≤ fderiv ℝ (fderiv ℝ (completedHamiltonian n β α r V)) B A A := by
  have h0 := hamiltonian_hessian_lower n hα4 hα8 hp (by linarith : 0<β) hlarge V 0 A
    (fun i => by simpa using WilsonConditionalKinetic.calibratedRadius_pos.le) hV
  have he := completed_hessian_error n hβ (by linarith) hα8 hr (hrr.trans completionRadius_le) V B A
  have hc : completionBudget*r≤centerGap/2 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num) completionBudget_pos)).mp
      (hrr.trans (min_le_right (1/132:ℝ) (centerGap/(2*completionBudget))))
    linarith only [hh]
  have hm : 0≤mass A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith : 0≤β)) hm
  have hleft := (abs_le.mp he).1
  nlinarith only [h0,hb,hleft]

/-- An arbitrary frozen region of the completed nonlinear conditional reference. -/
structure Chart where
  n : ℕ
  β : ℝ
  α : ℝ
  p : ℝ
  retained : Link 4 n → SU2
  coupling : 1 ≤ β
  width_lower : 4 ≤ α
  width_upper : α ≤ 8
  thermal_nonneg : 0 ≤ p
  thermal : WilsonConditionalKinetic.thermalThreshold 4 p ≤ β
  curvature : ∀ q : Plaquette 4 n,
    ‖quaternion (holonomy (fun i => retained (linkAt q i)))-1‖ ≤ p/Real.sqrt β
  cutoff : ℝ
  cutoff_pos : 0<cutoff
  cutoff_le : cutoff≤completionRadius
  r : ℝ
  radius_pos : 0<r
  region : Finset (RootIndex n)
  exterior : RootIndex n → Vector

namespace Chart
variable (R : Chart)

def hamiltonian (B : R.region → Vector) : ℝ :=
  completedHamiltonian R.n R.β R.α R.cutoff R.retained
    (freezeCoordinates R.region R.exterior B)
lemma smooth : ContDiff ℝ 4 R.hamiltonian :=
  (completedHamiltonian_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained).comp
    (contDiff_freezeCoordinates R.region R.exterior)

lemma hessian (B A : R.region → Vector) :
    fderiv ℝ (fderiv ℝ R.hamiltonian) B A A =
      fderiv ℝ (fderiv ℝ (completedHamiltonian R.n R.β R.α R.cutoff R.retained))
        (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A) (insertCoordinates R.region A) := by
  change fderiv ℝ (fderiv ℝ (fun y : R.region → Vector =>
    completedHamiltonian R.n R.β R.α R.cutoff R.retained
      (insertCoordinates R.region y+(fun i => if i∈R.region then 0 else R.exterior i)))) B A A = _
  exact hessian_comp_affine_apply_on_open
    (completedHamiltonian R.n R.β R.α R.cutoff R.retained)
    (insertCoordinates R.region) (fun i => if i∈R.region then 0 else R.exterior i) isOpen_univ
    ((completedHamiltonian_smooth R.n R.β R.α R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained).of_le
      (by norm_num)).contDiffOn B A A (mem_univ _)

lemma lower (B A : R.region → Vector) :
    (R.β*centerGap/2)*(∑i,‖A i‖^2) ≤ fderiv ℝ (fderiv ℝ R.hamiltonian) B A A := by
  rw [R.hessian]
  have h := completed_gap_of_radius R.n R.coupling R.width_lower R.width_upper R.thermal_nonneg
    R.thermal R.cutoff_pos R.cutoff_le R.retained R.curvature (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A)
  simpa only [mass,sum_norm_sq_insertCoordinates] using h
lemma upper (B A : R.region → Vector) :
    fderiv ℝ (fderiv ℝ R.hamiltonian) B A A ≤ R.β*upperBudget*(∑i,‖A i‖^2) := by
  rw [R.hessian]
  have h := completed_hessian_upper R.n R.coupling (by linarith [R.width_lower]) R.width_upper
    R.cutoff_pos (R.cutoff_le.trans completionRadius_le) R.retained (freezeCoordinates R.region R.exterior B)
    (insertCoordinates R.region A)
  have hu : hessianUpper+completionBudget*R.cutoff≤upperBudget := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left R.cutoff_le completionBudget_pos.le)
  apply (le_abs_self _).trans (h.trans _)
  simpa only [mass,sum_norm_sq_insertCoordinates] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by linarith [R.coupling]))
      (show 0≤mass (insertCoordinates R.region A) from sum_nonneg (fun _ _ => sq_nonneg _))

def law : Measure (R.region → Vector) :=
  (volume.restrict (Metric.ball 0 R.r)).tilted (fun B => -R.hamiltonian B)
lemma probability : IsProbabilityMeasure R.law :=
  ball_tilted_probability R.hamiltonian R.radius_pos R.smooth.continuous.continuousOn

def system : FiniteRangeGibbs R.region (Fin 4096) (Link 4 R.n) where
  r := R.r
  radius_pos := R.radius_pos
  colour := fun i => colour R.n i.val
  position := fun i => origin R.n 0 i.val
  range := 4
  range_pos := by norm_num
  logWeight := ⟨fun B => -R.hamiltonian (closedBallPiInclusion R.r B),
    (R.smooth.continuous.comp (continuous_closedBallPiInclusion R.r)).neg⟩

lemma measurePreserving : MeasurePreserving (closedBallPiInclusion R.r) R.system.law R.law :=
  measurePreserving_closedBallPiInclusion_tilted R.radius_pos R.hamiltonian

abbrev outside (a : Fin 4096) : MeasurableSpace (R.region → Vector) :=
  MeasurableSpace.comap (fun B (i : {i : R.region // colour R.n i.val ≠ a}) => B i) inferInstance
lemma outside_le (a : Fin 4096) : R.outside a ≤ (inferInstance : MeasurableSpace (R.region → Vector)) :=
  (show Measurable (fun (B : R.region → Vector) (i : {i : R.region // colour R.n i.val ≠ a}) => B i) by fun_prop).comap_le

/-- The fixed color tensorization bound applies to any smooth Hamiltonian
with the same proved counting-mass bounds. -/
lemma variance_contract_for (H : (R.region → Vector) → ℝ) (hH : ContDiff ℝ 4 H)
    (hL : ∀B A,(R.β*centerGap/2)*(∑i,‖A i‖^2)≤fderiv ℝ (fderiv ℝ H) B A A)
    (hU : ∀B A,fderiv ℝ (fderiv ℝ H) B A A≤R.β*upperBudget*(∑i,‖A i‖^2))
    (F : (R.region → Vector) → ℝ)
    (hF : MemLp F 2 ((volume.restrict (Metric.ball 0 R.r)).tilted (fun B=>-H B))) :
    let μ := (volume.restrict (Metric.ball 0 R.r)).tilted (fun B=>-H B)
    variance F μ≤tensorization*∑a,variance (F-μ[F | R.outside a]) μ := by
  have hb : 0<R.β := by linarith [R.coupling]
  have h := euclideanBlock_variance_colours_le R.radius_pos (by linarith [R.radius_pos] : 2*R.r<3*R.r)
    H (fun _ _ => hH.contDiffAt.of_le (by norm_num))
    (c:=R.β*centerGap/2) (C:=R.β*upperBudget)
    (by positivity [centerGap_pos]) (by positivity [upperBudget_pos])
    (fun B _ A => hL B A) (fun B _ A => hU B A)
    12 (by norm_num) (fun i : R.region => colour R.n i.val) F hF
  have he : (3+2*(R.β*upperBudget)/(R.β*centerGap/2))^12=tensorization := by
    unfold tensorization
    congr 1
    field_simp [ne_of_gt hb,ne_of_gt centerGap_pos]
    ring
  dsimp only at h
  rw [he] at h
  have he' (a : Fin 4096) : MeasurableSpace.comap
      (fun (B : R.region → Vector) (i : {i // i ∉ univ.filter (fun i : R.region => colour R.n i.val=a)}) => B i)
      inferInstance = R.outside a :=
    comap_subtype_restrict_congr (E:=Vector)
      (fun i : R.region => i ∉ univ.filter (fun i : R.region => colour R.n i.val=a))
      (fun i => colour R.n i.val≠a) (fun _ => by simp)
  simp_rw [he'] at h
  exact h

lemma variance_contract (F : (R.region → Vector) → ℝ) (hF : MemLp F 2 R.law) :
    variance F R.law ≤ tensorization * ∑a,variance (F-R.law[F | R.outside a]) R.law :=
  R.variance_contract_for R.hamiltonian R.smooth R.lower R.upper F hF

lemma variance_heatBath (F : C(R.system.Field,ℝ)) :
    variance (R.system.heatBath F) R.system.law ≤ Real.exp (-updateRate)*variance F R.system.law := by
  have := R.probability
  have := R.system.probability
  have hF := R.system.memLp F 2
  have hAT := variance_contract_pullback R.measurePreserving
    (measurableEmbedding_closedBallPiInclusion R.r) R.outside R.outside_le tensorization
    R.variance_contract F F.continuous.measurable hF
  have he (a : Fin 4096) : MeasurableSpace.comap (closedBallPiInclusion R.r) (R.outside a)=R.system.outside a :=
    comap_closedBallPiInclusion_subtype R.r (fun i : R.region => colour R.n i.val≠a)
  simp_rw [he] at hAT
  rw [variance_congr (R.system.heatBath_condExp F)]
  have h := variance_averageCondExp_le_exp R.system.outside R.system.outside_le F hF tensorization_pos hAT
  simpa only [Fintype.card_fin,Nat.cast_ofNat,updateRate,neg_div] using h

def interactions : R.system.Interactions (Index R.n) where
  term := fun f B => -completedTerm R.n R.β R.α R.cutoff R.retained f
    (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B))
  support := fun f => univ.filter (fun i : R.region => i.val ∈ support R.n f)
  sum_eq := by
    intro B
    simp only [system,ContinuousMap.coe_mk,hamiltonian,completedHamiltonian,sum_neg_distrib]
  depends := by
    intro f B C hBC
    apply congrArg Neg.neg
    apply completedTerm_depends
    intro i hi
    by_cases hs : i ∈ R.region
    · simpa only [freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using
        congrArg Subtype.val (hBC ⟨i,hs⟩ (by simpa using hi))
    · simp only [freezeCoordinates_apply,dite_eq_right hs]
  colour := by
    intro f i hi j hj he
    exact Subtype.ext (colour_separates R.n f i.val j.val
      (by simpa using hi) (by simpa using hj) he)
  spatial := by
    intro f i hi j hj
    exact support_distance R.n f i.val j.val (by simpa using hi) (by simpa using hj)

lemma locality : R.system.Locality := R.interactions.locality

/-- Spatial decay under the completed nonlinear reference, uniformly over
the chosen region and frozen exterior. Both mark variance budgets remain. -/
theorem covariance_decay (l k : Link 4 R.n) (F G : C(R.system.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.system.ball 4 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.system.ball 4 k) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hVF : variance F R.system.law≤A) (hVG : variance G R.system.law≤B) :
    |covariance F G R.system.law| ≤
      (Real.sqrt (A*B)*Real.exp (updateRate/2))*Real.exp (-(2*spatialRate)*dist l k) := by
  have h := R.system.covariance_decay_two_budgets R.locality updateRate updateRate_pos
    R.variance_heatBath l k F G hF hG hA hB hVF hVG
  have he : updateRate/(8*R.system.range)=2*spatialRate := by
    change updateRate/(8*4)=2*spatialRate
    unfold spatialRate
    ring
  simpa only [he] using h

/-- The exponential covariance row pays only the mark variance budget and
the fixed four-dimensional volume-growth constant. -/
theorem covariance_weighted_sum (F : RootIndex R.n → C(R.system.Field,ℝ))
    (hF : ∀i, WilsonLocalResponse.DependsOn (R.system.ball 4 (origin R.n 0 i)) (F i))
    {A : ℝ} (hA : 0≤A) (hV : ∀i, variance (F i) R.system.law≤A) (i : RootIndex R.n) :
    (∑j, Real.exp (spatialRate*dist (origin R.n 0 i) (origin R.n 0 j))*
      |covariance (F i) (F j) R.system.law|) ≤
        49*A*Real.exp (updateRate/2)*exponentialVolumeBound 4 spatialRate := by
  have hb (j : RootIndex R.n) := R.covariance_decay _ _ (F i) (F j) (hF i) (hF j) hA hA (hV i) (hV j)
  simp only [←pow_two,Real.sqrt_sq hA] at hb
  have he (d : ℝ) : Real.exp (spatialRate*d)*
      ((A*Real.exp (updateRate/2))*Real.exp (-(2*spatialRate)*d)) =
        (A*Real.exp (updateRate/2))*Real.exp (-spatialRate*d) := by
    calc
      _ = (A*Real.exp (updateRate/2))*(Real.exp (spatialRate*d)*Real.exp (-(2*spatialRate)*d)) := by ring
      _ = _ := by rw [←Real.exp_add]; congr 2; ring
  calc
    _ ≤ ∑j, (A*Real.exp (updateRate/2))*Real.exp (-spatialRate*dist (origin R.n 0 i) (origin R.n 0 j)) := by
      apply sum_le_sum
      intro j _
      exact (mul_le_mul_of_nonneg_left (hb j) (Real.exp_nonneg _)).trans_eq (he _)
    _ ≤ (A*Real.exp (updateRate/2))*(49*exponentialVolumeBound 4 spatialRate) := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (Real.exp_nonneg _))
      simpa only [SU2WilsonAveragedPressure.noiseMultiplicity,Nat.cast_ofNat] using
        sum_exp_origins spatialRate_pos R.n 0 (origin R.n 0 i)
    _ = _ := by ring

def activity (f : Index R.n) : C(R.system.Field,ℝ) :=
  ⟨fun B => Real.exp (WilsonLocalInsertions.regularTerm R.n R.β R.α R.cutoff R.retained f
      (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B)))-1,
    ((WilsonLocalInsertions.regularTerm_smooth R.n R.β R.α R.cutoff_pos
      (R.cutoff_le.trans completionRadius_le) R.retained f).continuous.comp
      ((contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous.comp
        (continuous_closedBallPiInclusion R.r))).rexp.sub continuous_const⟩

lemma activity_depends (f : Index R.n) (i : RootIndex R.n) (hi : i∈support R.n f) :
    WilsonLocalResponse.DependsOn (R.system.ball 4 (origin R.n 0 i)) (R.activity f) := by
  intro B C hBC
  apply congrArg (fun x : ℝ => Real.exp x-1)
  apply WilsonLocalInsertions.regularTerm_depends
  intro j hj
  by_cases hs : j∈R.region
  · have hd := support_distance R.n f i j hi hj
    have hm : (⟨j,hs⟩ : R.region)∈R.system.ball 4 (origin R.n 0 i) := by
      simpa only [FiniteRangeGibbs.mem_ball,system] using hd
    simpa only [freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using
      congrArg Subtype.val (hBC ⟨j,hs⟩ hm)
  · simp only [freezeCoordinates_apply,dite_eq_right hs]

lemma activity_variance (f : Index R.n) (hp : 0<R.p)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hlarge : (132*R.p)^2≤R.β)
    (hsmall : WilsonLocalInsertions.thermalBudget R.β R.p≤1) :
    variance (R.activity f) R.system.law ≤ (2*WilsonLocalInsertions.thermalBudget R.β R.p)^2 := by
  have := R.system.probability
  have hb (B : R.system.Field) : |R.activity f B|≤2*WilsonLocalInsertions.thermalBudget R.β R.p := by
    change |Real.exp (WilsonLocalInsertions.regularTerm R.n R.β R.α R.cutoff R.retained f _)-1|≤_
    rw [hthermal]
    exact WilsonLocalInsertions.regularActivity_bound R.n R.coupling
      (by linarith [R.width_lower]) R.width_upper hp hlarge hsmall R.retained f _
  have h := variance_le_sq_of_bounded
    (ae_of_all R.system.law (fun B => (abs_le.mp (hb B)))) (R.activity f).continuous.aemeasurable
  simpa only [sub_neg_eq_add,add_self_div_two] using h

/-- The actual local Taylor activities have an exponentially summable
covariance row under the completed nonlinear reference, of order delta². -/
theorem activity_covariance_weighted_sum (f : RootIndex R.n → Index R.n)
    (hf : ∀i,i∈support R.n (f i)) (hp : 0<R.p)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hlarge : (132*R.p)^2≤R.β)
    (hsmall : WilsonLocalInsertions.thermalBudget R.β R.p≤1) (i : RootIndex R.n) :
    (∑j,Real.exp (spatialRate*dist (origin R.n 0 i) (origin R.n 0 j))*
      |covariance (R.activity (f i)) (R.activity (f j)) R.system.law|) ≤
        196*(WilsonLocalInsertions.thermalBudget R.β R.p)^2*Real.exp (updateRate/2)*
          exponentialVolumeBound 4 spatialRate := by
  have h := R.covariance_weighted_sum (fun i => R.activity (f i))
    (fun i => R.activity_depends (f i) i (hf i)) (sq_nonneg _)
    (fun i => R.activity_variance (f i) hp hthermal hlarge hsmall) i
  exact h.trans_eq (by ring)

lemma activity_eq_zero_of_support_empty (f : Index R.n) (hf : support R.n f=∅) :
    R.activity f=0 := by
  ext B
  have he : restriction R.n f (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B))=0 := by
    ext i
    exact (by simpa [hf] using i.property : False).elim
  change Real.exp (WilsonLocalInsertions.localRemainder R.n R.β R.α R.cutoff R.retained f
    (restriction R.n f (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B))))-1=0
  rw [he]
  simp [WilsonLocalInsertions.localRemainder,Mettapedia.Analysis.QuadraticCompletion.remainder,
    Mettapedia.Analysis.QuadraticCompletion.taylor]

/-- A local mark has an absolutely summable response to every primitive
Taylor activity at once. The factor count disappears through incidence
and spatial decay; no product of normalizers is replaced by a product law. -/
theorem sum_abs_covariance_activity_le (l : Link 4 R.n) (F : C(R.system.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.system.ball 4 l) F)
    {A : ℝ} (hA : 0≤A) (hVF : variance F R.system.law≤A)
    (hp : 0<R.p) (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hlarge : (132*R.p)^2≤R.β)
    (hsmall : WilsonLocalInsertions.thermalBudget R.β R.p≤1) :
    (∑f : Index R.n,|covariance F (R.activity f) R.system.law|) ≤
      3332*Real.sqrt (A*(2*WilsonLocalInsertions.thermalBudget R.β R.p)^2)*
        Real.exp (updateRate/2)*exponentialVolumeBound 4 (2*spatialRate) := by
  have := R.system.probability
  let C := Real.sqrt (A*(2*WilsonLocalInsertions.thermalBudget R.β R.p)^2)*Real.exp (updateRate/2)
  have hC : 0≤C := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  let a := fun i : RootIndex R.n => Real.exp (-(2*spatialRate)*dist l (origin R.n 0 i))
  have ha (i : RootIndex R.n) : 0≤a i := Real.exp_nonneg _
  have hf (f : Index R.n) : |covariance F (R.activity f) R.system.law| ≤ C*∑i∈support R.n f,a i := by
    rcases (support R.n f).eq_empty_or_nonempty with he | ⟨i,hi⟩
    · rw [R.activity_eq_zero_of_support_empty f he]
      simp [he]
    · have h := R.covariance_decay l (origin R.n 0 i) F (R.activity f) hF
        (R.activity_depends f i hi) hA (sq_nonneg _) hVF (R.activity_variance f hp hthermal hlarge hsmall)
      exact h.trans (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => ha j) hi) hC)
  have hs := support_sum R.n a ha
  have hv := sum_exp_origins (show 0<2*spatialRate by positivity [spatialRate_pos]) R.n 0 l
  norm_num only [SU2WilsonAveragedPressure.noiseMultiplicity,Nat.cast_ofNat] at hv
  calc
    _ ≤ ∑f : Index R.n,C*∑i∈support R.n f,a i := sum_le_sum (fun f _ => hf f)
    _ ≤ C*(68*∑i,a i) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hs hC
    _ ≤ C*(68*(49*exponentialVolumeBound 4 (2*spatialRate))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) hC
    _ = _ := by dsimp only [C]; ring

/-- On the agreement chart the completed law is exactly the primitive
Wilson/kernel/Haar chart law. This does not assert a full-Haar chart probability. -/
theorem law_eq_primitive (hr : R.r≤R.cutoff/2)
    (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff/2) :
    R.law=(volume.restrict (Metric.ball 0 R.r)).tilted
      (fun B => -WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained
        (freezeCoordinates R.region R.exterior B)) := by
  apply tilted_congr
  filter_upwards [ae_restrict_mem measurableSet_ball] with B hB
  have hn : ‖freezeCoordinates R.region R.exterior B‖≤R.cutoff/2 :=
    norm_freezeCoordinates_le R.region R.exterior B (by linarith [R.cutoff_pos])
      ((by simpa only [Metric.mem_ball,dist_zero_right] using hB : ‖B‖<R.r).le.trans hr) hb
  exact congrArg Neg.neg (completedHamiltonian_agrees R.n R.β R.α R.cutoff_pos R.retained _ hn)

end Chart

/-- The thermal cutoff is admissible above an explicit threshold, selected
before volume, the regular retained field, region and frozen exterior. -/
def thermalChart (n : ℕ) {β α p : ℝ} (hp : 0<p)
    (hβ : completionThreshold p≤β) (hα4 : 4≤α) (hα8 : α≤8)
    (V : Link 4 n → SU2)
    (hV : ∀q : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    {r : ℝ} (hr : 0<r) (s : Finset (RootIndex n)) (b : RootIndex n → Vector) : Chart where
  n := n
  β := β
  α := α
  p := p
  retained := V
  coupling := completionThreshold_one hβ
  width_lower := hα4
  width_upper := hα8
  thermal_nonneg := hp.le
  thermal := completionThreshold_large hβ
  curvature := hV
  cutoff := p/Real.sqrt β
  cutoff_pos := div_pos hp (Real.sqrt_pos.mpr (by have h := completionThreshold_one hβ; linarith))
  cutoff_le := (completionThreshold_thermal hp.le hβ).trans (by linarith [completionRadius_pos])
  r := r
  radius_pos := hr
  region := s
  exterior := b

end Mettapedia.QuantumTheory.YangMills.WilsonRegularCovariance
