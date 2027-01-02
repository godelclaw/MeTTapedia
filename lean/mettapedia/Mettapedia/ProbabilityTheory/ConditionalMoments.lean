/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Update
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.CondVar
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Tilted
/-!
# Conditional moments and variance decomposition

An event and its complement decompose the original expectation exactly.
Their covariance decomposition includes the product of the differences
between conditional means. Null events are allowed and contribute zero;
all normalizations use Mathlib's conditional measures.

Conditional expectation is an orthogonal variance projection. A one-sided
estimate on one projected mean gives an explicit two-block variance bound,
without an independence hypothesis on the two conditioning sigma-algebras.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open scoped ENNReal Classical BigOperators
namespace Mettapedia.ProbabilityTheory.ConditionalMoments
open _root_.ProbabilityTheory
/-- The full Euclidean second moment includes the actual mean; centering is not assumed. -/
theorem integral_norm_sq_eq_sum_variance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Ω → EuclideanSpace ℝ ι)
    (hF : Integrable F μ) (hF2 : ∀i,MemLp (fun x => F x i) 2 μ) :
    (∫x,‖F x‖^2 ∂μ)=(∑i,variance (fun x => F x i) μ)+‖∫x,F x ∂μ‖^2 := by
  have hmean (i : ι) : (∫x,F x i ∂μ)=(∫x,F x ∂μ) i := by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
    exact L.integral_comp_comm hF
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => (hF2 i).integrable_sq),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_eq_sub (hF2 i),hmean]
  simp only [Pi.pow_apply]
  ring

/-- Coordinate variance estimates control the second moment with its mean cost retained. -/
theorem scaled_integral_norm_sq_le_of_coordinate_variance {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Ω → EuclideanSpace ℝ ι) (hF : Integrable F μ)
    (hF2 : ∀i,MemLp (fun x => F x i) 2 μ) (β K : ℝ)
    (hvar : ∀i,β*variance (fun x => F x i) μ≤K) :
    β*(∫x,‖F x‖^2 ∂μ)≤Fintype.card ι*K+β*‖∫x,F x ∂μ‖^2 := by
  rw [integral_norm_sq_eq_sum_variance F hF hF2,mul_add,Finset.mul_sum]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hvar i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  linarith

/-- A square-integrable observable with positive variance under an absolutely
continuous probability law also has positive variance under the original law. -/
lemma variance_pos_of_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hac : ν≪μ) {F : Ω → ℝ} (hF : MemLp F 2 μ) (hpos : 0<variance F ν) :
    0<variance F μ := by
  by_contra h
  have hz : variance F μ=0 := le_antisymm (not_lt.mp h) (variance_nonneg F μ)
  have he := hac.ae_eq (ae_eq_integral_of_variance_eq_zero hF hz)
  rw [variance_congr he,variance_eq_integral measurable_const.aemeasurable] at hpos
  simp at hpos

/-- A deterministic logarithmic bound survives normalized integration. -/
theorem abs_log_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {C : ℝ}
    (hp : ∀ᵐx ∂μ,0<f x) (hb : ∀ᵐx ∂μ,|Real.log (f x)|≤C) :
    |Real.log (∫x,f x ∂μ)|≤C := by
  have hlo : ∀ᵐx ∂μ,Real.exp (-C)≤f x := by
    filter_upwards [hp,hb] with x hx hh
    rw [←Real.exp_log hx]
    exact Real.exp_le_exp.mpr (abs_le.mp hh).1
  have hhi : ∀ᵐx ∂μ,f x≤Real.exp C := by
    filter_upwards [hp,hb] with x hx hh
    rw [←Real.exp_log hx]
    exact Real.exp_le_exp.mpr (abs_le.mp hh).2
  have hl : Real.exp (-C)≤∫x,f x ∂μ := by
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using
      integral_mono_ae (integrable_const (Real.exp (-C))) hf hlo
  have hu : (∫x,f x ∂μ)≤Real.exp C := by
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using
      integral_mono_ae hf (integrable_const (Real.exp C)) hhi
  have hpos := (Real.exp_pos (-C)).trans_le hl
  apply abs_le.mpr
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-C)) hl
  · simpa only [Real.log_exp] using Real.log_le_log hpos hu

section Events
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}

lemma memLp_cond {V : Type*} [NormedAddCommGroup V] {F : Ω → V} {p : ℝ≥0∞} (hF : MemLp F p μ) : MemLp F p (cond μ s) := by
  by_cases hs : μ s=0
  · simp [cond_eq_zero_of_meas_eq_zero hs]
  · exact (hF.restrict s).smul_measure (ENNReal.inv_ne_top.mpr hs)

lemma covariance_eq_sub_zero_or_probability [IsZeroOrProbabilityMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance F G μ=(∫x,F x*G x ∂μ)-(∫x,F x ∂μ)*(∫x,G x ∂μ) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl|h
  · simp
  · exact covariance_eq_sub hF hG

/-- Cauchy--Schwarz for covariance under an arbitrary finite measure. -/
lemma covariance_sq_le_variance_mul [IsFiniteMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance F G μ ^ 2 ≤ variance F μ * variance G μ := by
  have hp (t : ℝ) : 0≤variance F μ*(t*t)+(2*covariance F G μ)*t+variance G μ := by
    have h := variance_nonneg (X := fun x => t*F x+G x) (μ := μ)
    rw [variance_fun_add (hF.const_mul t) hG,variance_const_mul,covariance_const_mul_left] at h
    nlinarith
  have h := discrim_le_zero hp
  dsimp [discrim] at h
  nlinarith

lemma measure_smul_cond [IsFiniteMeasure μ] (hs : MeasurableSet s) :
    μ s • cond μ s=μ.restrict s := by
  ext t ht
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ht,mul_comm]
  simpa only [inter_comm] using cond_mul_eq_inter hs t μ

lemma integral_cond_mul [IsFiniteMeasure μ] (hs : MeasurableSet s) (F : Ω → ℝ) :
    μ.real s*(∫x,F x ∂cond μ s)=∫x in s,F x ∂μ := by
  rw [measureReal_def,←smul_eq_mul,←integral_smul_measure,measure_smul_cond hs]

/-- Exact event/complement decomposition, with both original probability weights. -/
theorem integral_cond_partition [IsFiniteMeasure μ] (hs : MeasurableSet s)
    {F : Ω → ℝ} (hF : Integrable F μ) :
    (∫x,F x ∂μ)=μ.real s*(∫x,F x ∂cond μ s)+μ.real sᶜ*(∫x,F x ∂cond μ sᶜ) := by
  rw [integral_cond_mul hs,integral_cond_mul hs.compl,integral_add_compl hs hF]

/-- Total covariance on an event partition, retaining the covariance of the two conditional means. -/
theorem covariance_cond_partition [IsProbabilityMeasure μ] (hs : MeasurableSet s)
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance F G μ=
      μ.real s*covariance F G (cond μ s)+μ.real sᶜ*covariance F G (cond μ sᶜ)+
      μ.real s*μ.real sᶜ*
        ((∫x,F x ∂cond μ s)-(∫x,F x ∂cond μ sᶜ))*
        ((∫x,G x ∂cond μ s)-(∫x,G x ∂cond μ sᶜ)) := by
  rw [covariance_eq_sub_zero_or_probability hF hG,
    covariance_eq_sub_zero_or_probability (memLp_cond hF) (memLp_cond hG),
    covariance_eq_sub_zero_or_probability (memLp_cond hF) (memLp_cond hG)]
  rw [integral_cond_partition hs (F := fun x => F x*G x) (hF.integrable_mul hG),
    integral_cond_partition hs (hF.integrable (by norm_num)),
    integral_cond_partition hs (hG.integrable (by norm_num))]
  have hp : μ.real s+μ.real sᶜ=1 := by simpa using measureReal_add_measureReal_compl (μ := μ) hs
  have hq : μ.real sᶜ=1-μ.real s := by linarith
  rw [hq]
  ring

end Events

section MeanBudgets
variable {Ω V : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] {μ : Measure Ω} [IsFiniteMeasure μ]
  {m : MeasurableSpace Ω} {F : Ω → V}

/-- Conditional means retain the original second-moment budget. -/
lemma integral_norm_sq_condExp_le (hm : m≤m₀) (hF : MemLp F 2 μ) :
    (∫x,‖μ[F | m] x‖^2 ∂μ)≤∫x,‖F x‖^2 ∂μ := by
  have hi := hF.norm.integrable_sq
  have hj : (fun x => ‖μ[F | m] x‖^2)≤ᵐ[μ] μ[(fun x => ‖F x‖^2) | m] := by
    simpa only [Real.rpow_two] using
      (Integrable.norm_condExp_rpow_le (f := F) (m := m) (by norm_num : (1:ℝ)≤2)
        (by simpa only [Real.rpow_two] using hi))
  exact (integral_mono_ae (hF.condExp (by norm_num)).norm.integrable_sq integrable_condExp hj).trans_eq
    (integral_condExp hm)

/-- The probability of a selected good event pays its conditional mean-square
budget. No reciprocal of that probability is discarded. -/
lemma event_weighted_condExp_norm_sq_le {s : Set Ω} (hs : @MeasurableSet Ω m₀ s)
    (hm : m≤m₀) (hF : MemLp F 2 μ) :
    μ.real s*(∫x,‖(ProbabilityTheory.cond μ s)[F | m] x‖^2 ∂ProbabilityTheory.cond μ s)≤
      ∫x,‖F x‖^2 ∂μ := by
  let : MeasurableSpace Ω := m₀
  have hFc := memLp_cond (s := s) hF
  apply (mul_le_mul_of_nonneg_left (integral_norm_sq_condExp_le hm hFc) (measureReal_nonneg)).trans
  rw [integral_cond_mul (μ := μ) hs]
  exact setIntegral_le_integral hF.norm.integrable_sq (ae_of_all _ (fun _ => sq_nonneg _))

end MeanBudgets

section TransportedMeanBudgets

variable {X Y V : Type*} [m₀ : MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure Y} [IsFiniteMeasure μ] {ρ : Measure X} [IsFiniteMeasure ρ]
/-- Event-restricted second moments pay conditional means after exact measure
transport; no inverse event probability remains. -/
lemma event_weighted_transport_condExp_norm_sq_le_setIntegral {f : X → Y} {s : Set Y}
    (hf : MeasurePreserving f ρ (ProbabilityTheory.cond μ s)) (hs : MeasurableSet s)
    {m : MeasurableSpace X} (hm : m≤m₀) {F : Y → V} (hF : MemLp F 2 μ) :
    μ.real s*(∫x,‖ρ[F ∘ f | m] x‖^2 ∂ρ)≤∫y in s,‖F y‖^2 ∂μ := by
  let : MeasurableSpace X := m₀
  have hFc := memLp_cond (s := s) hF
  have hff := hFc.comp_measurePreserving hf
  apply (mul_le_mul_of_nonneg_left (integral_norm_sq_condExp_le hm hff) (measureReal_nonneg)).trans
  have he : (∫x,‖(F ∘ f) x‖^2 ∂ρ)=∫y,‖F y‖^2 ∂ProbabilityTheory.cond μ s := by
    rw [←hf.map_eq]
    exact (integral_map hf.measurable.aemeasurable (by rw [hf.map_eq];exact hFc.norm.integrable_sq.aestronglyMeasurable)).symm
  rw [he,integral_cond_mul hs]

lemma event_weighted_transport_condExp_norm_sq_le {f : X → Y} {s : Set Y}
    (hf : MeasurePreserving f ρ (ProbabilityTheory.cond μ s)) (hs : MeasurableSet s)
    {m : MeasurableSpace X} (hm : m≤m₀) {F : Y → V} (hF : MemLp F 2 μ) :
    μ.real s*(∫x,‖ρ[F ∘ f | m] x‖^2 ∂ρ)≤∫y,‖F y‖^2 ∂μ := by
  let : MeasurableSpace X := m₀
  exact (event_weighted_transport_condExp_norm_sq_le_setIntegral hf hs hm hF).trans
    (setIntegral_le_integral hF.norm.integrable_sq (ae_of_all _ (fun _ => sq_nonneg _)))

end TransportedMeanBudgets

section FinitePatterns

variable {X V ι : Type*} [m₀ : MeasurableSpace X] [Fintype ι]
  {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma setIntegral_finite_fibers (P : X → ι)
    (hP : ∀i,MeasurableSet {x | P x=i}) {F : X → ℝ} (hF : Integrable F μ) :
    (∫x,F x ∂μ)=∑i,∫x in {x | P x=i},F x ∂μ := by
  have hd : Pairwise (fun i j => Disjoint {x : X | P x=i} {x : X | P x=j}) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hc : (⋃i,{x : X | P x=i})=Set.univ := by ext x;simp
  have h := integral_iUnion_fintype hP hd (fun _ => hF.integrableOn)
  rwa [hc,setIntegral_univ] at h

lemma integral_cond_finite_fibers (P : X → ι)
    (hP : ∀i,MeasurableSet {x | P x=i}) {F : X → ℝ} (hF : Integrable F μ) :
    (∫x,F x ∂μ)=∑i,μ.real {x | P x=i}*(∫x,F x ∂ProbabilityTheory.cond μ {x | P x=i}) := by
  simp_rw [integral_cond_mul (hP _)]
  exact setIntegral_finite_fibers P hP hF

/-- Exact covariance decomposition over a finite pattern partition. The
last two terms retain the covariance of the conditional means. -/
lemma covariance_cond_finite_fibers [IsProbabilityMeasure μ] (P : X → ι)
    (hP : ∀i,MeasurableSet {x | P x=i}) {F G : X → ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    _root_.ProbabilityTheory.covariance F G μ=
      (∑i,μ.real {x | P x=i}*_root_.ProbabilityTheory.covariance F G
        (ProbabilityTheory.cond μ {x | P x=i}))+
      (∑i,μ.real {x | P x=i}*(∫x,F x ∂ProbabilityTheory.cond μ {x | P x=i})*
        (∫x,G x ∂ProbabilityTheory.cond μ {x | P x=i}))-
      (∫x,F x ∂μ)*(∫x,G x ∂μ) := by
  rw [covariance_eq_sub_zero_or_probability hF hG,
    integral_cond_finite_fibers P hP (F := fun x => F x*G x) (hF.integrable_mul hG)]
  simp_rw [covariance_eq_sub_zero_or_probability (memLp_cond hF) (memLp_cond hG),
    mul_sub,Finset.sum_sub_distrib,←mul_assoc]
  ring

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
/-- Exact measure transport can vary with the pattern without enlarging the
summed conditional-mean budget. -/
lemma sum_pattern_transport_condExp_norm_sq_le {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] (P : Y → ι)
    (hP : ∀i,MeasurableSet {y | P y=i}) (ρ : ι → Measure X) [∀i,IsFiniteMeasure (ρ i)]
    (f : ι → X → Y) (hf : ∀i,MeasurePreserving (f i) (ρ i) (ProbabilityTheory.cond μ {y | P y=i}))
    (m : ι → MeasurableSpace X) (hm : ∀i,m i≤m₀) {F : Y → V} (hF : MemLp F 2 μ) :
    (∑i,μ.real {y | P y=i}*(∫x,‖MeasureTheory.condExp (m i) (ρ i) (F ∘ f i) x‖^2 ∂ρ i))≤
      ∫y,‖F y‖^2 ∂μ := by
  let : MeasurableSpace X := m₀
  rw [setIntegral_finite_fibers P hP hF.norm.integrable_sq]
  exact Finset.sum_le_sum (fun i _ => event_weighted_transport_condExp_norm_sq_le_setIntegral
    (hf i) (hP i) (hm i) hF)

/-- Conditional means can be summed over a full finite pattern partition
without multiplying their moment budget by the number of patterns. The
conditioning sigma-algebra may itself depend on the selected pattern. -/
lemma sum_pattern_condExp_norm_sq_le (P : X → ι)
    (hP : ∀i,MeasurableSet {x | P x=i}) (m : ι → MeasurableSpace X) (hm : ∀i,m i≤m₀)
    {F : X → V} (hF : MemLp F 2 μ) :
    (∑i,μ.real {x | P x=i}*(∫x,‖MeasureTheory.condExp (m i)
      (ProbabilityTheory.cond μ {x | P x=i}) F x‖^2 ∂ProbabilityTheory.cond μ {x | P x=i}))≤
      ∫x,‖F x‖^2 ∂μ := by
  simpa only [Function.comp_id] using sum_pattern_transport_condExp_norm_sq_le
    P hP (fun i => ProbabilityTheory.cond μ {x | P x=i}) (fun _ => id)
    (fun i => MeasurePreserving.id _) m hm hF

end FinitePatterns

/-- Select a measurable observable according to a finite measurable pattern. -/
lemma measurable_finite_fiber_select {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Ω → I) (hP : ∀i,MeasurableSet {x | P x=i}) (F : I → Ω → ℝ)
    (hF : ∀i,Measurable (F i)) : Measurable (fun x => F (P x) x) := by
  have he : (fun x => F (P x) x)=(fun x => ∑i : I,if P x=i then F i x else 0) := by
    funext x
    simp
  rw [he]
  exact Finset.measurable_sum _ (fun i _ => (hF i).ite (hP i) measurable_const)

/-- Exact integration of a pattern-dependent observable, with original weights. -/
lemma integral_finite_fiber_select {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω → I) (hP : ∀i,MeasurableSet {x | P x=i})
    (F : I → Ω → ℝ) (hi : Integrable (fun x => F (P x) x) μ) :
    (∫x,F (P x) x ∂μ)=∑i : I,μ.real {x | P x=i}*
      ∫x,F i x ∂ProbabilityTheory.cond μ {x | P x=i} := by
  rw [integral_cond_finite_fibers P hP hi]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply integral_congr_ae
  filter_upwards [ProbabilityTheory.ae_cond_mem (μ := μ) (hP i)] with x hx
  rw [show P x=i from hx]


section Projections

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {m m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [IsProbabilityMeasure μ] {F G : Ω → ℝ}

lemma variance_sub_condExp_add (hm : m≤m₀) (hF : MemLp F 2 μ) :
    variance (F-μ[F | m]) μ+variance (μ[F | m]) μ=variance F μ := by
  have he : variance (F-μ[F | m]) μ=∫x,(F x-μ[F | m] x)^2 ∂μ := by
    rw [variance_eq_sub (hF.sub (hF.condExp (by norm_num)))]
    simp only [Pi.sub_apply,Pi.pow_apply]
    rw [integral_sub (hF.integrable (by norm_num)) integrable_condExp,integral_condExp hm]
    simp only [sub_self,zero_pow (by decide : 2≠0),sub_zero]
  rw [he]
  have h := integral_condVar_add_variance_condExp hm hF
  rw [condVar,integral_condExp hm] at h
  exact h

lemma variance_sub_condExp_le (hm : m≤m₀) (hF : MemLp F 2 μ) :
    variance (F-μ[F | m]) μ≤variance F μ := by
  have h := variance_sub_condExp_add (m₀ := m₀) (μ := μ) hm hF
  linarith [variance_nonneg (μ[F | m]) μ]

lemma variance_sub_le_two_mul (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    variance (F-G) μ≤2*(variance F μ+variance G μ) := by
  have h := variance_nonneg (F+G) μ
  rw [variance_add hF hG] at h
  rw [variance_sub hF hG]
  linarith

/-- A one-sided estimate for the mean left by one conditional projection
gives a two-block variance inequality, with an explicit nonsharp constant. -/
lemma two_block_variance_le (hm₁ : m₁≤m₀) (hm₂ : m₂≤m₀)
    (hF : MemLp F 2 μ) {D : ℝ} (hD : 0≤D)
    (hmean : variance (μ[F | m₁]) μ≤
      D*variance (μ[F | m₁]-μ[μ[F | m₁] | m₂]) μ) :
    variance F μ≤(1+2*D)*
      (variance (F-μ[F | m₁]) μ+variance (F-μ[F | m₂]) μ) := by
  let U : Ω → ℝ := F-μ[F | m₁]
  let R : Ω → ℝ := F-μ[F | m₂]
  let V : Ω → ℝ := U-μ[U | m₂]
  have hP := hF.condExp (show (1:ENNReal)≤2 by norm_num) (m := m₁)
  have hU : MemLp U 2 μ := hF.sub hP
  have hR : MemLp R 2 μ := hF.sub (hF.condExp (by norm_num))
  have hV : MemLp V 2 μ := hU.sub (hU.condExp (by norm_num))
  have he : (μ[F | m₁]-μ[μ[F | m₁] | m₂])=ᵐ[μ] R-V := by
    filter_upwards [condExp_sub (hF.integrable (by norm_num)) (hP.integrable (by norm_num)) m₂] with x hx
    change μ[U | m₂] x=μ[F | m₂] x-μ[μ[F | m₁] | m₂] x at hx
    dsimp only [R,V,U,Pi.sub_apply]
    linarith
  rw [variance_congr he] at hmean
  have hv : variance V μ≤variance U μ := variance_sub_condExp_le (m₀ := m₀) (μ := μ) hm₂ hU
  have hb := variance_sub_le_two_mul (m₀ := m₀) (μ := μ) hR hV
  have ht := variance_sub_condExp_add (m₀ := m₀) (μ := μ) hm₁ hF
  have hu0 := variance_nonneg U μ
  have hr0 := variance_nonneg R μ
  change variance U μ+variance (μ[F | m₁]) μ=variance F μ at ht
  change variance F μ≤(1+2*D)*(variance U μ+variance R μ)
  have h1 := mul_le_mul_of_nonneg_left hb hD
  have h2 := mul_le_mul_of_nonneg_left hv (show 0≤2*D by positivity)
  nlinarith

end Projections

/-! ## Continuity in L² and smooth approximation -/

section L2Approximation
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma continuous_variance_L2 : Continuous (fun f : Lp ℝ 2 μ => variance f μ) := by
  let one : Lp ℝ 2 μ := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp _
  have he (f : Lp ℝ 2 μ) : inner ℝ one f=∫x,f x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) (p := 2) (1 : ℝ))] with x hx
    change inner ℝ (one x) (f x)=f x
    change one x=1 at hx
    simp [hx]
  have hv (f : Lp ℝ 2 μ) : variance f μ=inner ℝ f f-(inner ℝ one f)^2 := by
    rw [variance_eq_sub (Lp.memLp f),he,L2.inner_def]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by simp [pow_two])
  simp_rw [hv]
  exact (continuous_id.inner continuous_id).sub ((continuous_const.inner continuous_id).pow 2)

lemma continuous_variance_sub_condExp_L2 (m : MeasurableSpace Ω) (hm : m≤m₀) :
    Continuous (fun f : Lp ℝ 2 μ => variance ((f : Ω → ℝ)-μ[f | m]) μ) := by
  let : MeasurableSpace Ω := m₀
  let P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (lpMeas ℝ ℝ m 2 μ).subtypeL.comp (condExpL2 ℝ ℝ hm)
  have he (f : Lp ℝ 2 μ) :
      (fun x => (f-P f) x)=ᵐ[μ] (f : Ω → ℝ)-μ[f | m] := by
    have hp : (P f : Ω → ℝ)=ᵐ[μ] μ[f | m] := by
      simpa only [P,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,Lp.toLp_coeFn] using
        (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
    filter_upwards [Lp.coeFn_sub f (P f),hp] with x hx hx'
    simp only [Pi.sub_apply] at hx ⊢
    rw [hx,hx']
  have hv (f : Lp ℝ 2 μ) : variance ((f : Ω → ℝ)-μ[f | m]) μ=variance (f-P f) μ :=
    variance_congr (he f).symm
  simp_rw [hv]
  exact continuous_variance_L2.comp (continuous_id.sub P.continuous)

section SmoothDensity
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [IsProbabilityMeasure ν] [Fintype ι]

/-- A finite conditional-variance inequality proved for smooth observables
extends to all square-integrable observables with the same constant. -/
theorem variance_le_sum_condExp_of_smooth
    (m : ι → MeasurableSpace E) (hm : ∀i,m i≤(inferInstance : MeasurableSpace E))
    (K : ℝ)
    (h : ∀F : E → ℝ,ContDiff ℝ 2 F→MemLp F 2 ν→
      variance F ν≤K*(∑i,variance (F-ν[F | m i]) ν))
    (F : E → ℝ) (hF : MemLp F 2 ν) :
    variance F ν≤K*(∑i,variance (F-ν[F | m i]) ν) := by
  have hclosed : IsClosed {f : Lp ℝ 2 ν | variance f ν≤K*(∑i,variance ((f : E → ℝ)-ν[f | m i]) ν)} :=
    isClosed_le continuous_variance_L2 (continuous_const.mul
      (continuous_finsetSum _ (fun i _ => continuous_variance_sub_condExp_L2 (m i) (hm i))))
  have hd := Lp.dense_hasCompactSupport_contDiff (E := E) (F := ℝ) (μ := ν) (p := 2) (by norm_num)
  have hall (f : Lp ℝ 2 ν) : variance f ν≤K*(∑i,variance ((f : E → ℝ)-ν[f | m i]) ν) := by
    refine hd.induction ?_ hclosed f
    rintro g ⟨G,hg,hGc,hGs⟩
    have hG : MemLp G 2 ν := (Lp.memLp g).ae_eq hg
    have hb := h G (hGs.of_le (by simp)) hG
    rw [variance_congr hg]
    have he (i : ι) : (g : E → ℝ)-ν[g | m i]=ᵐ[ν] G-ν[G | m i] :=
      hg.sub (condExp_congr_ae hg)
    simpa only [variance_congr (he _)] using hb
  have hf := hall (hF.toLp F)
  rw [variance_congr hF.coeFn_toLp] at hf
  have he (i : ι) : ((hF.toLp F : Lp ℝ 2 ν) : E → ℝ)-ν[hF.toLp F | m i]=ᵐ[ν] F-ν[F | m i] :=
    hF.coeFn_toLp.sub (condExp_congr_ae hF.coeFn_toLp)
  simpa only [variance_congr (he _)] using hf

end SmoothDensity

end L2Approximation

/-! ## Conditional heat-bath updates and finite iteration -/

section HeatBath
variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι]

lemma variance_average_le (F : ι → Ω → ℝ) (hF : ∀i,MemLp (F i) 2 μ) :
    variance (fun x => (Fintype.card ι : ℝ)⁻¹*(∑i,F i x)) μ≤
      (Fintype.card ι : ℝ)⁻¹*(∑i,variance (F i) μ) := by
  have hN : (0 : ℝ)<Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hc (i j : ι) : covariance (F i) (F j) μ≤(variance (F i) μ+variance (F j) μ)/2 := by
    have h := variance_nonneg (F i-F j) μ
    rw [variance_sub (hF i) (hF j)] at h
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc i j))
  have he : (∑i : ι,∑j : ι,(variance (F i) μ+variance (F j) μ)/2)=
      (Fintype.card ι : ℝ)*(∑i,variance (F i) μ) := by
    simp_rw [add_div,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    simp only [←Finset.mul_sum,←Finset.sum_div]
    ring
  rw [he] at hs
  rw [variance_const_mul,variance_fun_sum hF]
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq
  field_simp

/-- Random-scan heat bath, expressed through the actual conditional expectations. -/
def averageCondExp (m : ι → MeasurableSpace Ω) (F : Ω → ℝ) : Ω → ℝ :=
  fun x => (Fintype.card ι : ℝ)⁻¹*(∑i,μ[F | m i] x)

omit [IsProbabilityMeasure μ] [Nonempty ι] in
lemma averageCondExp_memLp (m : ι → MeasurableSpace Ω) (F : Ω → ℝ)
    (hF : MemLp F 2 μ) : MemLp (averageCondExp (μ := μ) m F) 2 μ := by
  unfold averageCondExp
  apply MemLp.const_mul
  exact memLp_finsetSum Finset.univ (fun i _ => hF.condExp (m := m i) (by norm_num))

lemma integral_averageCondExp (m : ι → MeasurableSpace Ω) (hm : ∀i,m i≤m₀)
    (F : Ω → ℝ) :
    (∫x,averageCondExp (μ := μ) m F x ∂μ)=∫x,F x ∂μ := by
  unfold averageCondExp
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => integrable_condExp)]
  simp only [integral_condExp (hm _),Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]

/-- Approximate tensorization gives an explicit contraction for one random-scan update. -/
theorem variance_averageCondExp_le (m : ι → MeasurableSpace Ω) (hm : ∀i,m i≤m₀)
    (F : Ω → ℝ) (hF : MemLp F 2 μ) {K : ℝ} (hK : 0<K)
    (hAT : variance F μ≤K*(∑i,variance (F-μ[F | m i]) μ)) :
    variance (averageCondExp (μ := μ) m F) μ≤
      (1-1/((Fintype.card ι : ℝ)*K))*variance F μ := by
  have hN : (0 : ℝ)<Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have he (i : ι) : variance (μ[F | m i]) μ=variance F μ-variance (F-μ[F | m i]) μ := by
    have h := variance_sub_condExp_add (μ := μ) (hm i) hF
    linarith
  have h := variance_average_le (fun i => μ[F | m i]) (fun i => hF.condExp (by norm_num))
  change variance (averageCondExp (μ := μ) m F) μ≤_ at h
  simp_rw [he] at h
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hb : variance F μ/K≤∑i,variance (F-μ[F | m i]) μ :=
    (div_le_iff₀ hK).mpr (by simpa only [mul_comm] using hAT)
  apply h.trans
  calc
    _ ≤ (Fintype.card ι : ℝ)⁻¹*((Fintype.card ι : ℝ)*variance F μ-variance F μ/K) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (inv_nonneg.mpr hN.le)
    _ = _ := by field_simp

theorem variance_averageCondExp_le_exp (m : ι → MeasurableSpace Ω) (hm : ∀i,m i≤m₀)
    (F : Ω → ℝ) (hF : MemLp F 2 μ) {K : ℝ} (hK : 0<K)
    (hAT : variance F μ≤K*(∑i,variance (F-μ[F | m i]) μ)) :
    variance (averageCondExp (μ := μ) m F) μ≤
      Real.exp (-1/((Fintype.card ι : ℝ)*K))*variance F μ := by
  apply (variance_averageCondExp_le m hm F hF hK hAT).trans
  apply mul_le_mul_of_nonneg_right _ (variance_nonneg _ _)
  have h := Real.add_one_le_exp (-1/((Fintype.card ι : ℝ)*K))
  simpa only [neg_div,one_div,sub_eq_add_neg,add_comm] using h

lemma integral_condExp_mul_eq {m : MeasurableSpace Ω} (hm : m≤m₀)
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫x,μ[F | m] x*G x ∂μ)=∫x,μ[F | m] x*μ[G | m] x ∂μ := by
  let : MeasurableSpace Ω := m₀
  have hP : MemLp (μ[F | m]) 2 μ := hF.condExp (by norm_num)
  have h := condExp_mul_of_stronglyMeasurable_left (μ := μ)
    (f := μ[F | m]) (g := G) stronglyMeasurable_condExp
    (hP.integrable_mul hG) (hG.integrable (by norm_num))
  rw [←integral_condExp hm (μ := μ) (f := fun x => μ[F | m] x*G x)]
  exact integral_congr_ae h

lemma integral_mul_condExp_eq {m : MeasurableSpace Ω} (hm : m≤m₀)
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫x,F x*μ[G | m] x ∂μ)=∫x,μ[F | m] x*μ[G | m] x ∂μ := by
  let : MeasurableSpace Ω := m₀
  simpa only [mul_comm] using integral_condExp_mul_eq hm G F hG hF

/-- Each conditional update is self-adjoint for its actual interacting law. -/
theorem integral_condExp_mul_comm {m : MeasurableSpace Ω} (hm : m≤m₀)
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫x,μ[F | m] x*G x ∂μ)=∫x,F x*μ[G | m] x ∂μ := by
  let : MeasurableSpace Ω := m₀
  rw [integral_condExp_mul_eq hm F G hF hG,integral_mul_condExp_eq hm F G hF hG]

lemma integral_condExp_mul_self_nonneg {m : MeasurableSpace Ω} (hm : m≤m₀)
    (F : Ω → ℝ) (hF : MemLp F 2 μ) : 0≤∫x,μ[F | m] x*F x ∂μ := by
  let : MeasurableSpace Ω := m₀
  rw [integral_condExp_mul_eq hm F F hF hF]
  exact integral_nonneg (fun x => mul_self_nonneg _)

lemma covariance_condExp_eq {m : MeasurableSpace Ω} (hm : m≤m₀)
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance (μ[F | m]) G μ=covariance (μ[F | m]) (μ[G | m]) μ := by
  let : MeasurableSpace Ω := m₀
  rw [covariance_eq_sub (hF.condExp (by norm_num)) hG,
    covariance_eq_sub (hF.condExp (by norm_num)) (hG.condExp (by norm_num)),
    integral_condExp hm]
  simp only [Pi.mul_apply]
  rw [integral_condExp_mul_eq hm F G hF hG,integral_condExp hm]

omit [Nonempty ι] in
lemma integral_averageCondExp_mul_comm (m : ι → MeasurableSpace Ω) (hm : ∀i,m i≤m₀)
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫x,averageCondExp (μ := μ) m F x*G x ∂μ)=
      ∫x,F x*averageCondExp (μ := μ) m G x ∂μ := by
  have he (U V : Ω → ℝ) : (fun x => U x*averageCondExp (μ := μ) m V x)=
      fun x => (Fintype.card ι : ℝ)⁻¹*(∑i,U x*μ[V | m i] x) := by
    funext x
    simp only [averageCondExp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he' : (fun x => averageCondExp (μ := μ) m F x*G x)=
      fun x => (Fintype.card ι : ℝ)⁻¹*(∑i,μ[F | m i] x*G x) := by
    funext x
    simp only [averageCondExp,Finset.sum_mul,mul_assoc]
  rw [he',he,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => show Integrable (fun x => μ[F | m i] x*G x) μ from
      (hF.condExp (m := m i) (by norm_num)).integrable_mul hG),
    integral_finsetSum _ (fun i _ => show Integrable (fun x => F x*μ[G | m i] x) μ from
      hF.integrable_mul (hG.condExp (m := m i) (by norm_num)))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_condExp_mul_comm (hm i) F G hF hG

lemma integral_averageCondExp_mul_self_nonneg (m : ι → MeasurableSpace Ω) (hm : ∀i,m i≤m₀)
    (F : Ω → ℝ) (hF : MemLp F 2 μ) :
    0≤∫x,averageCondExp (μ := μ) m F x*F x ∂μ := by
  simp only [averageCondExp,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => show Integrable (fun x => μ[F | m i] x*F x) μ from (hF.condExp (m := m i) (by norm_num)).integrable_mul hF)]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => integral_condExp_mul_self_nonneg (hm i) F hF))

omit [Nonempty ι] in
lemma covariance_averageCondExp (m : ι → MeasurableSpace Ω)
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance (averageCondExp (μ := μ) m F) G μ=
      (Fintype.card ι : ℝ)⁻¹*(∑i,covariance (μ[F | m i]) G μ) := by
  unfold averageCondExp
  rw [covariance_const_mul_left,covariance_fun_sum_left (fun i => hF.condExp (m := m i) (by norm_num)) hG]

/-- The exact covariance decrement is an average of conditional-covariance
remainders. Disjoint supports alone do not make the original covariance vanish. -/
lemma covariance_sub_averageCondExp (m : ι → MeasurableSpace Ω) (hm : ∀i,m i≤m₀)
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance F G μ-covariance (averageCondExp (μ := μ) m F) G μ=
      (Fintype.card ι : ℝ)⁻¹*(∑i,(covariance F G μ-
        covariance (μ[F | m i]) (μ[G | m i]) μ)) := by
  rw [covariance_averageCondExp m F G hF hG]
  simp_rw [covariance_condExp_eq (hm _) F G hF hG]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hN : (Fintype.card ι : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [IsProbabilityMeasure μ] in
/-- A square-integrability-preserving update with exponential variance contraction
has the same explicit contraction at every finite iteration. -/
lemma variance_iterate_le_exp (T : (Ω → ℝ) → (Ω → ℝ))
    (hT : ∀F,MemLp F 2 μ→MemLp (T F) 2 μ) (γ : ℝ)
    (hvar : ∀F,MemLp F 2 μ→variance (T F) μ≤Real.exp (-γ)*variance F μ)
    (F : Ω → ℝ) (hF : MemLp F 2 μ) (k : ℕ) :
    MemLp (T^[k] F) 2 μ ∧ variance (T^[k] F) μ≤Real.exp (-γ*k)*variance F μ := by
  induction k with
  | zero => simpa using And.intro hF (le_refl (variance F μ))
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨hT _ ih.1,(hvar _ ih.1).trans ?_⟩
    calc
      Real.exp (-γ)*variance (T^[k] F) μ≤Real.exp (-γ)*(Real.exp (-γ*k)*variance F μ) :=
        mul_le_mul_of_nonneg_left ih.2 (Real.exp_nonneg _)
      _ = Real.exp (-γ*(k+1))*variance F μ := by
        rw [←mul_assoc,←Real.exp_add]
        congr 2
        ring
      _ = _ := by simp only [Nat.cast_add,Nat.cast_one]

omit [Fintype ι] [Nonempty ι] in
/-- A one-sided exponential variance budget yields covariance decay by
Cauchy--Schwarz, with the precise factor of two in the exponent. -/
lemma abs_covariance_le_exp_of_variance_le (F G : Ω → ℝ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) {C t : ℝ} (hC : 0≤C)
    (hVF : variance F μ≤Real.exp (-t)*C) (hVG : variance G μ≤C) :
    |covariance F G μ|≤C*Real.exp (-t/2) := by
  have hc := covariance_sq_le_variance_mul hF hG
  have hb := mul_le_mul hVF hVG (variance_nonneg G μ) (mul_nonneg (Real.exp_nonneg _) hC)
  have hexp : (C*Real.exp (-t/2))^2=Real.exp (-t)*C^2 := by
    rw [mul_pow,←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-t/2)=-t by ring]
    exact mul_comm _ _
  have hz : 0≤C*Real.exp (-t/2) := mul_nonneg hC (Real.exp_nonneg _)
  nlinarith [sq_abs (covariance F G μ),abs_nonneg (covariance F G μ)]

/-- Cauchy--Schwarz converts a variance contraction into a covariance bound.
The equality hypothesis is the exact early-update locality identity. -/
lemma abs_covariance_le_exp_of_iterate (T : (Ω → ℝ) → (Ω → ℝ))
    (hT : ∀F,MemLp F 2 μ→MemLp (T F) 2 μ) (γ : ℝ)
    (hvar : ∀F,MemLp F 2 μ→variance (T F) μ≤Real.exp (-γ)*variance F μ)
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    {C : ℝ} (hC : 0≤C) (hVF : variance F μ≤C) (hVG : variance G μ≤C)
    (k : ℕ) (hearly : covariance F G μ=covariance (T^[k] F) G μ) :
    |covariance F G μ|≤C*Real.exp (-γ*k/2) := by
  obtain ⟨hTk,hVk⟩ := variance_iterate_le_exp T hT γ hvar F hF k
  have hVk' : variance (T^[k] F) μ≤Real.exp (-γ*k)*C :=
    hVk.trans (mul_le_mul_of_nonneg_left hVF (Real.exp_nonneg _))
  rw [hearly]
  simpa only [neg_mul] using abs_covariance_le_exp_of_variance_le (T^[k] F) G hTk hG
    (t := γ*k) hC (by simpa only [neg_mul] using hVk') hVG

end HeatBath

/-- Scalar tilted integration retains its original normalization denominator. -/
lemma integral_tilted_eq_ratio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H F : Ω → ℝ) :
    (∫ x,F x ∂μ.tilted H)=(∫ x,Real.exp (H x)*F x ∂μ)/(∫ x,Real.exp (H x) ∂μ) := by
  rw [integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div]

/-! ## Exact conditioning of positive product densities -/


lemma integrable_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X,ℝ)) : Integrable f μ := by
  have hf : MemLp f 1 μ := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm)
  exact hf.integrable le_rfl

section CompactProducts
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [FirstCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y] in
lemma continuous_integral_compact (F : X × Y → ℝ) (hF : Continuous F) :
    Continuous (fun x => ∫y,F (x,y) ∂ν) := by
  let f : C(X × Y,ℝ) := ⟨F,hF⟩
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro x;exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x;exact ae_of_all _ (fun y => f.norm_coe_le_norm (x,y))
  · exact integrable_const _
  · exact ae_of_all _ (fun y => hF.comp (continuous_id.prodMk continuous_const))

omit [FirstCountableTopology X] in
lemma integral_exp_pos_compact (H : X → ℝ) (hH : Continuous H) :
    0<∫x,Real.exp (H x) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (integrable_continuous μ ⟨_,hH.rexp⟩)]
  have hs : Function.support (fun x => Real.exp (H x))=Set.univ := by
    ext x;simp [Real.exp_ne_zero]
  simp [hs]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y] in
lemma continuous_integral_tilted_fiber (H F : X × Y → ℝ)
    (hH : Continuous H) (hF : Continuous F) :
    Continuous (fun x => ∫y,F (x,y) ∂ν.tilted (fun y => H (x,y))) := by
  have he (x : X) : (∫y,F (x,y) ∂ν.tilted (fun y => H (x,y)))=
      (∫y,Real.exp (H (x,y))*F (x,y) ∂ν)/(∫y,Real.exp (H (x,y)) ∂ν) := by
    rw [integral_tilted]
    simp only [smul_eq_mul,div_mul_eq_mul_div]
    rw [integral_div]
  simp_rw [he]
  exact (continuous_integral_compact ν _ (hH.rexp.mul hF)).div
    (continuous_integral_compact ν _ hH.rexp)
    (fun x => (integral_exp_pos_compact ν _ (hH.comp (continuous_const.prodMk continuous_id))).ne')

/-- A bounded measurable mark has its normalized fiber integral as the
conditional expectation under the actual positive joint density. -/
theorem integral_tilted_fiber_ae_condExp_of_bounded (H F : X × Y → ℝ)
    (hH : Continuous H) (hF : Measurable F) (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (fun p : X × Y => ∫y,F (p.1,y) ∂ν.tilted (fun y => H (p.1,y)))=ᵐ[(μ.prod ν).tilted H]
      ((μ.prod ν).tilted H)[F | (MeasurableSpace.comap Prod.fst inferInstance)] := by
  let ρ := (μ.prod ν).tilted H
  let P : X → ℝ := fun x => ∫y,F (x,y) ∂ν.tilted (fun y => H (x,y))
  have he (x : X) : P x=(∫y,Real.exp (H (x,y))*F (x,y) ∂ν)/(∫y,Real.exp (H (x,y)) ∂ν) := by
    dsimp only [P]
    rw [integral_tilted]
    simp only [smul_eq_mul,div_mul_eq_mul_div]
    rw [integral_div]
  have hP : Measurable P := by
    simp_rw [funext he]
    exact ((hH.measurable.exp.mul hF).stronglyMeasurable.integral_prod_right').measurable.div
      (continuous_integral_compact ν _ hH.rexp).measurable
  have hPC (x : X) : ‖P x‖≤C := by
    have := isProbabilityMeasure_tilted
      (integrable_continuous ν ⟨fun y => Real.exp (H (x,y)),hH.rexp.comp (continuous_const.prodMk continuous_id)⟩)
    simpa only [P,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := ν.tilted (fun y => H (x,y)))
        (ae_of_all _ (fun y => hFC (x,y))))
  have hρ : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted
    (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩)
  have hi : Integrable (fun p : X × Y => P p.1) ρ :=
    (MemLp.of_bound (hP.comp measurable_fst).aestronglyMeasurable C
      (ae_of_all _ (fun p => hPC p.1)) : MemLp (fun p : X × Y => P p.1) 1 ρ).integrable le_rfl
  have hm : MeasurableSpace.comap (Prod.fst : X × Y → X) (inferInstance : MeasurableSpace X) ≤ (inferInstance : MeasurableSpace (X × Y)) :=
    measurable_fst.comap_le
  apply ae_eq_condExp_of_forall_setIntegral_eq hm
    ((MemLp.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC) : MemLp F 1 ρ).integrable le_rfl)
    (fun _ _ _ => hi.integrableOn)
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have he : Prod.fst ⁻¹' t=t ×ˢ (Set.univ : Set Y) := by ext p;simp
    change (∫p in Prod.fst ⁻¹' t,P p.1 ∂(μ.prod ν).tilted H)=_
    rw [setIntegral_tilted',setIntegral_tilted']
    · simp only [smul_eq_mul,div_mul_eq_mul_div]
      rw [integral_div,integral_div,he]
      congr 1
      have hiP : Integrable (fun p : X × Y => Real.exp (H p)*P p.1) (μ.prod ν) :=
        (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩).mul_bdd
          (hP.comp measurable_fst).aestronglyMeasurable (ae_of_all _ (fun p => hPC p.1))
      have hiF : Integrable (fun p : X × Y => Real.exp (H p)*F p) (μ.prod ν) :=
        (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩).mul_bdd
          hF.aestronglyMeasurable (ae_of_all _ hFC)
      rw [setIntegral_prod _ (s := t) (t := Set.univ) hiP.integrableOn,
        setIntegral_prod _ (s := t) (t := Set.univ) hiF.integrableOn]
      simp only [setIntegral_univ]
      apply setIntegral_congr_fun ht
      intro x _
      dsimp only
      rw [integral_mul_const]
      dsimp only [P]
      rw [integral_tilted]
      simp only [smul_eq_mul,div_mul_eq_mul_div]
      rw [integral_div]
      exact mul_div_cancel₀ _ (integral_exp_pos_compact ν _
        (hH.comp (continuous_const.prodMk continuous_id))).ne'
    · exact measurable_fst ht
    · exact measurable_fst ht
  · exact (hP.comp (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable

/-- Continuous marks are a special case of the measurable fiber identity. -/
theorem integral_tilted_fiber_ae_condExp (H F : X × Y → ℝ)
    (hH : Continuous H) (hF : Continuous F) :
    (fun p : X × Y => ∫y,F (p.1,y) ∂ν.tilted (fun y => H (p.1,y)))=ᵐ[(μ.prod ν).tilted H]
      ((μ.prod ν).tilted H)[F | (MeasurableSpace.comap Prod.fst inferInstance)] := by
  exact integral_tilted_fiber_ae_condExp_of_bounded μ ν H F hH hF.measurable
    ‖(⟨F,hF⟩ : C(X × Y,ℝ))‖ (⟨F,hF⟩ : C(X × Y,ℝ)).norm_coe_le_norm

end CompactProducts

section Transport
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {m₁ : MeasurableSpace X} {m₂ : MeasurableSpace Y}
  {μ : @Measure X mX} {ν : @Measure Y mY} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A measure-preserving chart transports the characterization of conditional
expectation whenever it respects the specified conditioning sigma-algebras. -/
theorem ae_condExp_of_comp_ae_condExp {e : X → Y}
    (he : @MeasurePreserving X Y mX mY e μ ν) (he' : @MeasurableEmbedding X Y mX mY e)
    (hm₁ : m₁≤mX) (hm₂ : m₂≤mY) (heM : Measurable[m₁,m₂] e)
    {F G : Y → ℝ} (hF : Integrable F ν) (hG : Integrable G ν)
    (hGM : StronglyMeasurable[m₂] G)
    (h : G ∘ e=ᵐ[μ] μ[F ∘ e | m₁]) : G=ᵐ[ν] ν[F | m₂] := by
  let : MeasurableSpace X := mX
  let : MeasurableSpace Y := mY
  apply ae_eq_condExp_of_forall_setIntegral_eq hm₂ hF (fun _ _ _ => hG.integrableOn)
  · intro s hs _
    rw [←he.setIntegral_preimage_emb he' G s,←he.setIntegral_preimage_emb he' F s]
    calc
      _ = ∫x in e ⁻¹' s,μ[F ∘ e | m₁] x ∂μ :=
        setIntegral_congr_ae (he.measurable (hm₂ _ hs)) (h.mono fun _ hx _ => hx)
      _ = _ := setIntegral_condExp hm₁ (he.integrable_comp_of_integrable hF) (heM hs)
  · exact hGM.aestronglyMeasurable

end Transport

section PullbackVariance
variable {X Y ι : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : @Measure X mX} {ν : @Measure Y mY} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Conditional expectation commutes with a measure-preserving embedding
when the conditioning sigma-algebra is pulled back with it. -/
theorem condExp_comp_embedding {e : X → Y}
    (he : @MeasurePreserving X Y mX mY e μ ν) (he' : @MeasurableEmbedding X Y mX mY e)
    (m : MeasurableSpace Y) (hm : m≤mY) (F : Y → ℝ) (hF : Integrable F ν) :
    (ν[F | m] ∘ e)=ᵐ[μ] μ[F ∘ e | MeasurableSpace.comap e m] := by
  let : MeasurableSpace X := mX
  let : MeasurableSpace Y := mY
  have hm' : MeasurableSpace.comap e m≤mX :=
    (MeasurableSpace.comap_mono hm).trans he.measurable.comap_le
  have hi : Integrable (ν[F | m] ∘ e) μ := he.integrable_comp_of_integrable integrable_condExp
  apply ae_eq_condExp_of_forall_setIntegral_eq hm'
    (he.integrable_comp_of_integrable hF) (fun _ _ _ => hi.integrableOn)
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    simp only [Function.comp_def]
    rw [he.setIntegral_preimage_emb he' (ν[F | m]),he.setIntegral_preimage_emb he' F]
    exact setIntegral_condExp hm hF ht
  · exact (stronglyMeasurable_condExp.measurable.comp (comap_measurable e)).stronglyMeasurable.aestronglyMeasurable

/-- A conditional-variance contract is invariant under an exact embedding
of probability spaces, with the sigma-algebras transported explicitly. -/
theorem variance_contract_pullback [Fintype ι] {e : X → Y}
    (he : @MeasurePreserving X Y mX mY e μ ν) (he' : @MeasurableEmbedding X Y mX mY e)
    (m : ι → MeasurableSpace Y) (hm : ∀i,m i≤mY) (K : ℝ)
    (hAT : ∀G : Y → ℝ,MemLp G 2 ν→variance G ν≤K*(∑i,variance (G-ν[G | m i]) ν))
    (F : X → ℝ) (hF : Measurable F) (hF₂ : MemLp F 2 μ) :
    variance F μ≤K*(∑i,variance (F-μ[F | MeasurableSpace.comap e (m i)]) μ) := by
  obtain ⟨G,hG,hGe⟩ := he'.exists_measurable_extend hF (fun _ => inferInstance)
  have hG₂ : MemLp G 2 ν := by
    rw [←he.map_eq,he'.memLp_map_measure_iff,hGe]
    exact hF₂
  have h := hAT G hG₂
  have hv : variance G ν=variance F μ := by
    rw [←he.variance_fun_comp hG.aemeasurable]
    simpa only [Function.comp_def] using congrArg (fun f : X → ℝ => variance f μ) hGe
  have hres (i : ι) : variance (G-ν[G | m i]) ν=
      variance (F-μ[F | MeasurableSpace.comap e (m i)]) μ := by
    have hc := condExp_comp_embedding he he' (m i) (hm i) G (hG₂.integrable (by norm_num))
    rw [hGe] at hc
    rw [←he.variance_fun_comp (hG₂.sub (hG₂.condExp (m := m i) (by norm_num))).aemeasurable]
    apply variance_congr
    filter_upwards [hc] with x hx
    have hgx := congrFun hGe x
    simp only [Function.comp_def] at hx hgx
    simp only [Pi.sub_apply,hgx,hx]
  simpa only [hv,hres] using h

end PullbackVariance

lemma measurePreserving_tilted_embedding {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {f : S → T} {μ : Measure S} {ν : Measure T}
    (hf : MeasurePreserving f μ ν) (hfe : MeasurableEmbedding f) (H : T → ℝ) :
    MeasurePreserving f (μ.tilted (fun x => -H (f x))) (ν.tilted (fun x => -H x)) := by
  refine ⟨hf.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs,tilted_apply_eq_ofReal_integral' _ (hs.preimage hf.measurable),
    tilted_apply_eq_ofReal_integral' _ hs]
  have hZ := hf.integral_comp hfe (fun y => Real.exp (-H y))
  rw [hZ]
  congr 1
  exact hf.setIntegral_preimage_emb hfe
    (fun y => Real.exp (-H y)/(∫y,Real.exp (-H y) ∂ν)) s

lemma measurePreserving_tilted_equiv {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (e : S ≃ᵐ T) {μ : Measure S} {ν : Measure T} (he : MeasurePreserving e μ ν)
    (H : T → ℝ) :
    MeasurePreserving e (μ.tilted (fun x => -H (e x))) (ν.tilted (fun y => -H y)) :=
  measurePreserving_tilted_embedding he e.measurableEmbedding H

/-- An additive potential constant cancels from the exact normalized measure. -/
lemma tilted_add_const {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (c : ℝ) :
    μ.tilted (fun x => f x+c)=μ.tilted f := by
  unfold Measure.tilted
  congr 1
  funext x
  rw [Real.exp_add]
  simp only [Real.exp_add,integral_mul_const]
  rw [mul_div_mul_right _ _ (Real.exp_pos c).ne']

/-- Equal energy increments determine the same normalized law, with no assumption on
an additive energy offset or on the positivity of the normalizer. -/
lemma tilted_neg_eq_of_sub_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (H K : X → ℝ) (x₀ : X) (h : ∀ᵐ x ∂μ,H x-H x₀=K x-K x₀) :
    μ.tilted (fun x => -H x)=μ.tilted (fun x => -K x) := by
  rw [←tilted_add_const μ (fun x => -K x) (K x₀-H x₀)]
  apply tilted_congr
  filter_upwards [h] with x hx
  linarith

section ProductTilts
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀i,MeasurableSpace (E i)]

/-- An additive potential on independent coordinates has the exact product
of normalized tilted laws. Zero normalizers follow Mathlib's zero-law convention. -/
theorem tilted_sum_pi (μ : (i : ι) → Measure (E i)) [∀i,SigmaFinite (μ i)]
    (H : (i : ι) → E i → ℝ) :
    (Measure.pi μ).tilted (fun x => ∑i,H i (x i))=Measure.pi (fun i => (μ i).tilted (H i)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hs)]
  simp_rw [Real.exp_sum]
  rw [integral_div,integral_fintype_prod_eq_prod (μ := μ) (fun i x => Real.exp (H i x)),
    Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun i x => Real.exp (H i x)),
    ←Finset.prod_div_distrib,ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  apply Finset.prod_congr rfl
  intro i _
  rw [tilted_apply_eq_ofReal_integral' _ (hs i),integral_div]

end ProductTilts

section ProductIndependence
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

omit [Fintype ι] in
lemma measurable_updateFinset (base : E) (s : Finset ι) :
    Measurable (Function.updateFinset (fun _ : ι => base) s) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i∈s
  · simpa only [Function.updateFinset,dite_eq_left hi] using measurable_pi_apply (⟨i,hi⟩ : s)
  · simpa only [Function.updateFinset,dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : s → E => base))

/-- Disjoint coordinate dependence gives independence under a product of
possibly different probability measures. -/
theorem indepFun_pi_of_dependsOn (ν : ι → Measure E) [∀i,IsProbabilityMeasure (ν i)]
    (base : E) (S T : Finset ι) (hST : Disjoint S T)
    (F G : (ι → E) → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFS : _root_.DependsOn F (S : Set ι)) (hGT : _root_.DependsOn G (T : Set ι)) :
    IndepFun F G (Measure.pi ν) := by
  let f : (S → E) → ℝ := fun A => F (Function.updateFinset (fun _ => base) S A)
  let g : (T → E) → ℝ := fun A => G (Function.updateFinset (fun _ => base) T A)
  have hf : Measurable f := hF.comp (measurable_updateFinset base S)
  have hg : Measurable g := hG.comp (measurable_updateFinset base T)
  have hind := iIndepFun_pi (μ := ν) (X := fun _ : ι => id) (fun _ => aemeasurable_id)
  have h := (hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)).comp hf hg
  have heF : (f ∘ (fun A : ι → E => fun i : S => A i))=F := by
    funext A
    apply hFS
    intro i hi
    change i∈S at hi
    simp [Function.updateFinset,hi]
  have heG : (g ∘ (fun A : ι → E => fun i : T => A i))=G := by
    funext A
    apply hGT
    intro i hi
    change i∈T at hi
    simp [Function.updateFinset,hi]
  simp only [id_eq] at h
  rw [heF,heG] at h
  exact h

theorem covariance_pi_eq_zero_of_dependsOn (ν : ι → Measure E) [∀i,IsProbabilityMeasure (ν i)]
    (base : E) (S T : Finset ι) (hST : Disjoint S T)
    (F G : (ι → E) → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFS : _root_.DependsOn F (S : Set ι)) (hGT : _root_.DependsOn G (T : Set ι))
    (hF₂ : MemLp F 2 (Measure.pi ν)) (hG₂ : MemLp G 2 (Measure.pi ν)) :
    covariance F G (Measure.pi ν)=0 :=
  (indepFun_pi_of_dependsOn ν base S T hST F G hF hG hFS hGT).covariance_eq_zero hF₂ hG₂

lemma measurePreserving_pi_restrict (ν : ι → Measure E) [∀i,IsProbabilityMeasure (ν i)]
    (s : Finset ι) :
    MeasurePreserving (fun A : ι → E => fun i : s => A i) (Measure.pi ν)
      (Measure.pi (fun i : s => ν i)) := by
  let prod (fs : Fintype s) : Measure (s → E) :=
    letI := fs
    Measure.pi (fun i : s => ν i)
  change MeasurePreserving _ _ (prod inferInstance)
  rw [show (inferInstance : Fintype s) = Subtype.fintype (fun i => i∈s) from Subsingleton.elim _ _]
  letI : Fintype s := Subtype.fintype (fun i => i∈s)
  have h := (measurePreserving_fst
    (μ := Measure.pi (fun i : s => ν i))
    (ν := Measure.pi (fun i : {i // i∉s} => ν i))).comp
    (measurePreserving_piEquivPiSubtypeProd ν (fun i => i∈s))
  exact h

lemma integral_pi_eq_subtype_of_dependsOn
    (ν : ι → Measure E) [∀i,IsProbabilityMeasure (ν i)]
    (base : E) (s : Finset ι) (F : (ι → E) → ℝ) (hF : Measurable F)
    (hFs : _root_.DependsOn F (s : Set ι)) :
    (∫A,F A ∂Measure.pi ν)=
      ∫A,F (Function.updateFinset (fun _ => base) s A) ∂Measure.pi (fun i : s => ν i) := by
  let f : (s → E) → ℝ := fun A => F (Function.updateFinset (fun _ => base) s A)
  have hf : Measurable f := hF.comp (measurable_updateFinset base s)
  have he (A : ι → E) : f (fun i : s => A i)=F A := by
    apply hFs
    intro i hi
    change i∈s at hi
    simp [Function.updateFinset,hi]
  have h := integral_map (μ := Measure.pi ν) (measurePreserving_pi_restrict ν s).measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [(measurePreserving_pi_restrict ν s).map_eq] at h
  simpa only [he] using h.symm

/-- Unused product coordinates can change their probability laws without
changing the expectation of the observable. -/
lemma integral_pi_congr_of_dependsOn
    (ν ν' : ι → Measure E) [∀i,IsProbabilityMeasure (ν i)] [∀i,IsProbabilityMeasure (ν' i)]
    (base : E) (s : Finset ι) (hν : ∀i∈s,ν i=ν' i)
    (F : (ι → E) → ℝ) (hF : Measurable F) (hFs : _root_.DependsOn F (s : Set ι)) :
    (∫A,F A ∂Measure.pi ν)=∫A,F A ∂Measure.pi ν' := by
  rw [integral_pi_eq_subtype_of_dependsOn ν base s F hF hFs,
    integral_pi_eq_subtype_of_dependsOn ν' base s F hF hFs]
  have he : (fun i : s => ν i)=(fun i : s => ν' i) := funext (fun i => hν i i.property)
  rw [he]

end ProductIndependence

section RestrictedCoordinates
lemma comap_subtype_restrict_congr {ι E : Type*} [MeasurableSpace E]
    (p q : ι → Prop) (hpq : ∀i,p i↔q i) :
    MeasurableSpace.comap (fun (b : ι → E) (i : {i // p i}) => b i) inferInstance=
      MeasurableSpace.comap (fun (b : ι → E) (i : {i // q i}) => b i) inferInstance := by
  have he : p=q := funext (fun i => propext (hpq i))
  cases he
  rfl

end RestrictedCoordinates

section CovarianceTransport
open _root_.ProbabilityTheory
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact conditional factorization makes one conditional update preserve
the covariance of the two marks under the original interacting law. -/
lemma covariance_eq_covariance_condExp_of_factorization {m : MeasurableSpace Ω} (hm : m≤m₀)
    (F G : Ω → ℝ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hfactor : μ[F*G | m]=ᵐ[μ] μ[F | m] * μ[G | m]) :
    covariance F G μ=covariance (μ[F | m]) G μ := by
  let : MeasurableSpace Ω := m₀
  rw [covariance_eq_sub hF hG,covariance_eq_sub (hF.condExp (by norm_num)) hG,integral_condExp hm]
  congr 1
  simp only [Pi.mul_apply]
  rw [integral_condExp_mul_eq hm F G hF hG]
  calc
    _ = ∫x,μ[F*G | m] x ∂μ := (integral_condExp hm).symm
    _ = _ := integral_congr_ae hfactor


omit [IsProbabilityMeasure μ] in
lemma covariance_congr_ae (F F' G G' : Ω → ℝ) (hF : F=ᵐ[μ] F') (hG : G=ᵐ[μ] G') :
    covariance F G μ=covariance F' G' μ := by
  unfold covariance
  rw [integral_congr_ae hF,integral_congr_ae hG]
  apply integral_congr_ae
  filter_upwards [hF,hG] with x hx hy
  rw [hx,hy]

omit [IsProbabilityMeasure μ] in
lemma covariance_comp_embedding {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {e : Ω → Y}
    (he : MeasurePreserving e μ ν) (hem : MeasurableEmbedding e) (F G : Y → ℝ) :
    covariance (F ∘ e) (G ∘ e) μ=covariance F G ν := by
  unfold covariance
  simp only [Function.comp_def]
  rw [he.integral_comp hem F,he.integral_comp hem G]
  exact he.integral_comp hem (fun y => (F y-(∫z,F z ∂ν))*(G y-(∫z,G z ∂ν)))


end CovarianceTransport

section MarkedEvents
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A selected event pays a square-root probability factor for an L2 mark. -/
lemma setIntegral_abs_le_sqrt {F : Ω → ℝ} (hF : MemLp F 2 μ) (s : Set Ω) :
    (∫x in s,|F x| ∂μ)≤Real.sqrt (∫x,(F x)^2 ∂μ)*Real.sqrt (μ.real s) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict s) Real.HolderConjugate.two_two
    (f := F) (g := fun _ : Ω => (1:ℝ)) (by simpa using hF.restrict s)
    (by simpa using (memLp_const (μ := μ.restrict s) (1:ℝ) : MemLp (fun _ : Ω => (1:ℝ)) 2 (μ.restrict s)))
  have he : (∫x in s,‖F x‖^(2:ℝ) ∂μ)=∫x in s,(F x)^2 ∂μ := by
    simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  have he1 : (∫_ : Ω,‖(1:ℝ)‖^(2:ℝ) ∂μ.restrict s)=μ.real s := by simp
  rw [he,he1,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at h
  simp only [norm_one,mul_one,Real.norm_eq_abs] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
  exact setIntegral_le_integral hF.integrable_sq (ae_of_all _ (fun _ => sq_nonneg _))

/-- A fourth-moment bound controls the energy-square contribution of a rare
event, without replacing a normalized energy by a coupling-dependent sup norm. -/
lemma setIntegral_sq_le_exp {F : Ω → ℝ} (hF : MemLp (fun x => (F x)^2) 2 μ)
    {B c : ℝ} (hB : 0≤B) (hfourth : (∫x,(F x)^4 ∂μ)≤B^2)
    (s : Set Ω) (htail : μ.real s≤Real.exp (-c)) :
    (∫x in s,(F x)^2 ∂μ)≤B*Real.exp (-c/2) := by
  have h := setIntegral_abs_le_sqrt hF s
  simp only [abs_sq,←pow_mul] at h
  norm_num only [Nat.reduceMul] at h
  apply h.trans
  apply mul_le_mul
  · exact (Real.sqrt_le_sqrt hfourth).trans_eq (Real.sqrt_sq hB)
  · exact (Real.sqrt_le_sqrt htail).trans_eq (by rw [←Real.exp_half])
  · exact Real.sqrt_nonneg _
  · exact hB
end MarkedEvents

section ConditioningTransport

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
/-- Conditioning on a pulled-back event commutes with exact measure transport,
including the null-event convention. -/
lemma measurePreserving_cond {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {s : Set Y} (hs : MeasurableSet s) :
    MeasurePreserving f (ProbabilityTheory.cond μ (f ⁻¹' s)) (ProbabilityTheory.cond ν s) := by
  refine ⟨hf.measurable,?_⟩
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul,(hf.restrict_preimage hs).map_eq,hf.measure_preimage hs.nullMeasurableSet]
  exact hf.measurable.aemeasurable

/-- Measurable exponential weights commute with exact measure transport;
injectivity of the transport is not required. -/
lemma measurePreserving_tilted_measurable {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) (H : Y → ℝ) (hH : Measurable H) :
    MeasurePreserving f (μ.tilted (H ∘ f)) (ν.tilted H) := by
  refine ⟨hf.measurable,?_⟩
  have hZ : (∫x,Real.exp (H (f x)) ∂μ)=∫y,Real.exp (H y) ∂ν := by
    rw [←hf.map_eq]
    exact (integral_map hf.measurable.aemeasurable hH.exp.aestronglyMeasurable).symm
  ext s hs
  rw [Measure.map_apply hf.measurable hs,tilted_apply' _ _ (hs.preimage hf.measurable),tilted_apply' _ _ hs]
  simp only [Function.comp_apply,hZ]
  exact hf.setLIntegral_comp_preimage hs (hH.exp.div_const _).ennreal_ofReal

lemma cond_congr_ae {μ : Measure X} {s t : Set X} (h : s=ᵐ[μ] t) :
    ProbabilityTheory.cond μ s=ProbabilityTheory.cond μ t := by
  unfold ProbabilityTheory.cond
  rw [measure_congr h,Measure.restrict_congr_set h]


end ConditioningTransport

section ConditioningTilts

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Conditioning a positive density retains its restricted normalizer, and
agrees with the exponential tilt of its logarithm. -/
lemma cond_withDensity_eq_tilted_log {f : X → ℝ} (hf : Measurable f)
    {s : Set X} (hs : MeasurableSet s) (hfi : IntegrableOn f s μ)
    (hfp : ∀ᵐx ∂μ.restrict s,0<f x) (hZ : 0<∫x in s,f x ∂μ) :
    ProbabilityTheory.cond (μ.withDensity (fun x => ENNReal.ofReal (f x))) s=
      (μ.restrict s).tilted (fun x => Real.log (f x)) := by
  have he : (fun x => Real.exp (Real.log (f x)))=ᵐ[μ.restrict s] f :=
    hfp.mono (fun x hx => Real.exp_log hx)
  rw [ProbabilityTheory.cond,withDensity_apply _ hs,
    ←ofReal_integral_eq_lintegral_ofReal hfi (hfp.mono (fun _ h => h.le)),
    restrict_withDensity hs,Measure.tilted,integral_congr_ae he,
    ←withDensity_smul _ (by fun_prop)]
  apply withDensity_congr_ae
  filter_upwards [he] with x hx
  simp only [Pi.smul_apply,smul_eq_mul,hx]
  rw [←ENNReal.ofReal_inv_of_pos hZ,←ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
  congr 1
  ring

lemma tilted_smul_of_pos (f : X → ℝ) {a : ℝ} (ha : 0<a) :
    ((ENNReal.ofReal a) • μ).tilted f=μ.tilted f := by
  unfold Measure.tilted
  rw [integral_smul_measure,ENNReal.toReal_ofReal ha.le,withDensity_smul_measure,
    ←withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [Pi.smul_apply,smul_eq_mul,←ENNReal.ofReal_mul ha.le]
  congr 1
  rw [mul_div_assoc',mul_div_mul_left _ _ ha.ne']

/-- Exact conditioning of an exponential density retains the restricted
normalizer. This does not assume any tensor-product shape of the event. -/
lemma cond_tilted_eq_restrict {f : X → ℝ} (hf : Measurable f)
    {s : Set X} (hs : MeasurableSet s) (hZ : 0<∫x,Real.exp (f x) ∂μ)
    (hZs : 0<∫x in s,Real.exp (f x) ∂μ) :
    ProbabilityTheory.cond (μ.tilted f) s=(μ.restrict s).tilted f := by
  rw [ProbabilityTheory.cond,tilted_apply_eq_ofReal_integral' f hs,integral_div,
    Measure.tilted,restrict_withDensity hs,
    ←withDensity_smul _ (by fun_prop)]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [←ENNReal.ofReal_inv_of_pos (div_pos hZs hZ),
    ←ENNReal.ofReal_mul (inv_nonneg.mpr (div_nonneg hZs.le hZ.le))]
  congr 1
  field_simp [hZ.ne',hZs.ne']

/-- Restricting the reference measure and renormalizing it gives the same
conditional tilted law. The selected event can have arbitrary geometry. -/
lemma cond_tilted_eq {f : X → ℝ} (hf : Measurable f)
    {s : Set X} (hs : MeasurableSet s) (hμs : 0<μ.real s)
    (hZ : 0<∫x,Real.exp (f x) ∂μ) (hZs : 0<∫x in s,Real.exp (f x) ∂μ) :
    ProbabilityTheory.cond (μ.tilted f) s=(ProbabilityTheory.cond μ s).tilted f := by
  rw [cond_tilted_eq_restrict hf hs hZ hZs,ProbabilityTheory.cond]
  have hμne : μ s≠∞ := (ENNReal.toReal_pos_iff.mp hμs).2.ne
  have hreal : 0<(μ s).toReal := hμs
  rw [←ENNReal.ofReal_toReal hμne,←ENNReal.ofReal_inv_of_pos hreal]
  exact (tilted_smul_of_pos f (inv_pos.mpr hμs)).symm

end ConditioningTilts

section ConditioningProducts


/-- Conditioning a product reference measure on a rectangle is exactly the
product of its coordinate conditionings. The result makes no claim for a
non-rectangular curvature event. -/
lemma cond_pi_rectangle {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀i,MeasurableSpace (X i)] (μ : ∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)]
    (s : ∀i,Set (X i)) (hs : ∀i,MeasurableSet (s i)) :
    ProbabilityTheory.cond (Measure.pi μ) (Set.univ.pi s)=
      Measure.pi (fun i => ProbabilityTheory.cond (μ i) (s i)) := by
  apply (Measure.pi_eq fun t ht => ?_).symm
  rw [ProbabilityTheory.cond_apply (MeasurableSet.univ_pi hs),←Set.pi_inter_distrib,
    Measure.pi_pi,Measure.pi_pi]
  simp only [ProbabilityTheory.cond_apply (hs _),Finset.prod_mul_distrib]
  rw [ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (measure_ne_top (μ j) (s j)))]

/-- Product reference conditioning on interior variables preserves the
exterior reference measure, before the interaction is reweighted. -/
lemma cond_prod_univ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (s : Set Y) :
    ProbabilityTheory.cond (μ.prod ν) (Set.univ ×ˢ s)=μ.prod (ProbabilityTheory.cond ν s) := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_prod,measure_univ,one_mul,←Measure.prod_restrict,Measure.restrict_univ,Measure.prod_smul_right]

lemma cond_prod_rectangle {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Set X) (t : Set Y) :
    ProbabilityTheory.cond (μ.prod ν) (s ×ˢ t)=
      (ProbabilityTheory.cond μ s).prod (ProbabilityTheory.cond ν t) := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_prod,Measure.prod_smul_left,Measure.prod_smul_right,Measure.prod_restrict,smul_smul]
  rw [ENNReal.mul_inv (Or.inr (measure_ne_top ν t)) (Or.inl (measure_ne_top μ s))]

end ConditioningProducts

/-! ## Exponential moments from tilted means -/

open _root_.ProbabilityTheory
/-- A uniform mean bound under the actual source tilts controls the joint
exponential moment. Integrability is retained for every real source. -/
lemma exponentialMoment_le_of_tiltedMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : ∀x,0≤X x)
    (hi : ∀t,Integrable (fun x => Real.exp (t*X x)) μ)
    {t K : ℝ} (ht : 0≤t)
    (hmean : ∀u∈Icc (0:ℝ) t,(∫x,X x ∂μ.tilted (fun x => u*X x))≤K) :
    (∫x,Real.exp (t*X x) ∂μ)≤Real.exp (K*t) := by
  have hset : integrableExpSet X μ=univ := by apply Set.eq_univ_iff_forall.mpr;intro u;exact hi u
  have hmem (u : ℝ) : u∈interior (integrableExpSet X μ) := by rw [hset,interior_univ];trivial
  have hd (u : ℝ) (_hu : u∈Icc (0:ℝ) t) : DifferentiableAt ℝ (cgf X μ) u :=
    (analyticAt_cgf (hmem u)).differentiableAt
  have hb (u : ℝ) (hu : u∈Icc (0:ℝ) t) : ‖deriv (cgf X μ) u‖≤K := by
    rw [←integral_tilted_mul_self (hmem u),Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hX)]
    exact hmean u hu
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc (0:ℝ) t) ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩
  simp only [cgf_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht] at h
  have he := Real.exp_le_exp.mpr ((le_abs_self (cgf X μ t)).trans h)
  rwa [exp_cgf (hi t)] at he


section ReplicaIntegration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
/-- Cross-product inequalities survive independent integration of their two
variables. The functions themselves need not be nonnegative. -/
theorem integral_cross_product_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {f h : X → ℝ} {g k : Y → ℝ} {C : ℝ}
    (hf : Integrable f μ) (hh : Integrable h μ) (hg : Integrable g ν) (hk : Integrable k ν)
    (hbound : ∀x y,f x*g y≤C*h x*k y) :
    (∫x,f x ∂μ)*(∫y,g y ∂ν)≤C*(∫x,h x ∂μ)*(∫y,k y ∂ν) := by
  have hx (x : X) : f x*(∫y,g y ∂ν)≤C*h x*(∫y,k y ∂ν) := by
    simpa only [integral_const_mul] using
      integral_mono (hg.const_mul (f x)) (hk.const_mul (C*h x)) (hbound x)
  simpa only [integral_mul_const,integral_const_mul] using
    integral_mono (hf.mul_const (∫y,g y ∂ν)) ((hh.const_mul C).mul_const (∫y,k y ∂ν)) hx

open _root_.ProbabilityTheory

/-- The exact two-replica identity retains both original means. -/
theorem covariance_eq_replica_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : Ω → ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance F G μ=(1/2:ℝ)*∫p : Ω × Ω,(F p.1-F p.2)*(G p.1-G p.2) ∂μ.prod μ := by
  have hf₁ := hF.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have hf₂ := hF.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  have hg₁ := hG.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have hg₂ := hG.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  have h₁₁ := hf₁.integrable_mul hg₁
  have h₁₂ := hf₁.integrable_mul hg₂
  have h₂₁ := hf₂.integrable_mul hg₁
  have h₂₂ := hf₂.integrable_mul hg₂
  have he : (∫p : Ω × Ω,(F p.1-F p.2)*(G p.1-G p.2) ∂μ.prod μ)=
      (∫p : Ω × Ω,F p.1*G p.1 ∂μ.prod μ)-(∫p : Ω × Ω,F p.1*G p.2 ∂μ.prod μ)-
      (∫p : Ω × Ω,F p.2*G p.1 ∂μ.prod μ)+(∫p : Ω × Ω,F p.2*G p.2 ∂μ.prod μ) := by
    rw [show (fun p : Ω × Ω => (F p.1-F p.2)*(G p.1-G p.2))=
      (fun p => (F p.1*G p.1-F p.1*G p.2)-F p.2*G p.1+F p.2*G p.2) by funext p;ring]
    rw [integral_add,integral_sub,integral_sub]
    · exact h₁₁
    · exact h₁₂
    · exact h₁₁.sub h₁₂
    · exact h₂₁
    · exact (h₁₁.sub h₁₂).sub h₂₁
    · exact h₂₂

  have hswap : (∫p : Ω × Ω,F p.2*G p.1 ∂μ.prod μ)=(∫x,G x ∂μ)*(∫x,F x ∂μ) := by
    rw [show (fun p : Ω × Ω => F p.2*G p.1)=(fun p => G p.1*F p.2) by funext p;ring]
    exact integral_prod_mul G F
  rw [he,hswap,integral_prod_mul,integral_fun_fst (fun x => F x*G x),
    integral_fun_snd (fun x => F x*G x),probReal_univ,one_smul,covariance_eq_sub hF hG]
  simp only [Pi.mul_apply]
  ring

/-- An antisymmetric integrand cancels under an exact measure-preserving
involution. Integrability is retained as part of the statement. -/
theorem integral_eq_zero_of_antisymmetric {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (σ : Ω ≃ᵐ Ω) (hσ : MeasurePreserving σ μ μ)
    {F : Ω → ℝ} (_hF : Integrable F μ) (hneg : ∀ᵐx ∂μ,F (σ x)=-F x) :
    (∫x,F x ∂μ)=0 := by
  have h := hσ.integral_comp' F
  rw [integral_congr_ae hneg,integral_neg] at h
  linarith

end ReplicaIntegration


/-- Agreement on a finite family of measurable fibers preserves every event
specified by the corresponding label. -/
theorem measure_predicate_of_finite_fibers {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ ν : Measure Ω) (P : Ω → I) (hP : ∀i,MeasurableSet {x | P x=i})
    (he : ∀i,μ {x | P x=i}=ν {x | P x=i}) (Q : I → Prop) :
    μ {x | Q (P x)}=ν {x | Q (P x)} := by
  let S := Finset.univ.filter Q
  have hset : {x | Q (P x)}=P ⁻¹' (↑S:Set I) := by ext x;simp [S]
  rw [hset,←sum_measure_preimage_singleton S (fun i _ => hP i),
    ←sum_measure_preimage_singleton S (fun i _ => hP i)]
  exact Finset.sum_congr rfl (fun i _ => he i)


section MarkedReplicaIntegrals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 4000
/-- Two positive tilted laws retain both original normalizers in the replica
integral. The density need only be measurable. -/
theorem integral_prod_tilted_log {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : X → ℝ) (V : Y → ℝ) (hW : Measurable W) (hV : Measurable V)
    (hWpos : ∀x,0<W x) (hVpos : ∀y,0<V y) (_hWi : Integrable W μ) (_hVi : Integrable V ν)
    (F : X×Y → ℝ) :
    (∫p,F p ∂(μ.tilted (fun x => Real.log (W x))).prod (ν.tilted (fun y => Real.log (V y))))=
      (∫p,W p.1*V p.2*F p ∂μ.prod ν)/((∫x,W x ∂μ)*(∫y,V y ∂ν)) := by
  have hZW : 0≤∫x,W x ∂μ := integral_nonneg (fun x => (hWpos x).le)
  have hZV : 0≤∫y,V y ∂ν := integral_nonneg (fun y => (hVpos y).le)
  have hw := (hW.div_const (∫x,W x ∂μ)).ennreal_ofReal
  have hv := (hV.div_const (∫y,V y ∂ν)).ennreal_ofReal
  simp only [Measure.tilted,Real.exp_log (hWpos _),Real.exp_log (hVpos _)]
  rw [prod_withDensity hw hv]
  have hd : Measurable (fun z : X×Y => ENNReal.ofReal (W z.1/(∫x,W x ∂μ))*
      ENNReal.ofReal (V z.2/(∫y,V y ∂ν))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul (μ := μ.prod ν) hd
    (ae_of_all _ (fun p => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) F]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (hWpos _).le hZW),
    ENNReal.toReal_ofReal (div_nonneg (hVpos _).le hZV),smul_eq_mul]
  simp_rw [div_mul_div_comm,div_mul_eq_mul_div]
  exact integral_div _ _
/-- A fractional event in [0,1] pays its square-root mass under the actual law,
while the physical mark is controlled by its original second moment. -/
theorem integral_abs_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F c : Ω → ℝ} (hF : MemLp F 2 μ)
    (hc : Measurable c) (hc0 : ∀x,0≤c x) (hc1 : ∀x,c x≤1) :
    (∫x,|F x| * c x ∂μ)≤Real.sqrt (∫x,(F x)^2 ∂μ)*Real.sqrt (∫x,c x ∂μ) := by
  have hcLp : MemLp c 2 μ := MemLp.of_bound hc.aestronglyMeasurable 1
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hc0 x)] using hc1 x))
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (f := F) (g := c) (by simpa using hF) (by simpa using hcLp)
  simp only [Real.norm_eq_abs,abs_of_nonneg (hc0 _),Real.rpow_two,sq_abs,
    ←Real.sqrt_eq_rpow] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  apply integral_mono_ae hcLp.integrable_sq (hcLp.integrable (by norm_num))
  filter_upwards [] with x
  nlinarith [hc0 x,hc1 x]

end MarkedReplicaIntegrals


section FiniteLabelExtensions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open MeasureTheory Finset
open scoped Classical ENNReal BigOperators
variable {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L] [Fintype L] [MeasurableSingletonClass L]

/-- A finite label extension retains its field-dependent probabilities in the
joint density. The underlying field marginal is certified separately. -/
def finiteWeightedExtension (μ : Measure Ω) (w : Ω → L → ℝ) : Measure (Ω×L) :=
  (μ.prod Measure.count).withDensity (fun p => ENNReal.ofReal (w p.1 p.2))

lemma measurable_labelWeight (w : Ω → L → ℝ) (hw : ∀l,Measurable (fun x => w x l)) :
    Measurable (fun p : Ω×L => w p.1 p.2) := measurable_from_prod_countable_left hw

lemma labelWeight_le_one (w : Ω → L → ℝ) (hw0 : ∀x l,0≤w x l) (hsum : ∀x,∑l,w x l=1)
    (x : Ω) (l : L) : w x l≤1 := by
  rw [←hsum x]
  exact Finset.single_le_sum (fun i _ => hw0 x i) (Finset.mem_univ _)

lemma finiteWeightedExtension_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → L → ℝ) (hw : ∀l,Measurable (fun x => w x l))
    (hw0 : ∀x l,0≤w x l) (hsum : ∀x,∑l,w x l=1) :
    IsProbabilityMeasure (finiteWeightedExtension μ w) := by
  constructor
  rw [finiteWeightedExtension,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [lintegral_prod _ (measurable_labelWeight w hw).ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_count,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun l _ => hw0 _ l),hsum]
  simp

/-- Exact expectation under a finite label extension. -/
theorem integral_finiteWeightedExtension (μ : Measure Ω) [IsFiniteMeasure μ]
    (w : Ω → L → ℝ) (hw : ∀l,Measurable (fun x => w x l)) (hw0 : ∀x l,0≤w x l)
    (F : Ω×L → ℝ) (hF : Integrable (fun p => w p.1 p.2*F p) (μ.prod Measure.count)) :
    (∫p,F p ∂finiteWeightedExtension μ w)=∫x,∑l,w x l*F (x,l) ∂μ := by
  unfold finiteWeightedExtension
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_labelWeight w hw).ennreal_ofReal
    (ae_of_all _ (fun p => ENNReal.ofReal_lt_top)) F]
  simp only [ENNReal.toReal_ofReal (hw0 _ _),smul_eq_mul]
  rw [integral_prod _ hF]
  simp only [integral_count]

/-- Every integrable original observable keeps its exact expectation. -/
theorem integral_finiteWeightedExtension_fst (μ : Measure Ω) [IsFiniteMeasure μ]
    (w : Ω → L → ℝ) (hw : ∀l,Measurable (fun x => w x l)) (hw0 : ∀x l,0≤w x l)
    (hsum : ∀x,∑l,w x l=1) (F : Ω → ℝ) (hF : Integrable F μ) :
    (∫p,F p.1 ∂finiteWeightedExtension μ w)=∫x,F x ∂μ := by
  have hm := measurable_labelWeight w hw
  have hi : Integrable (fun p : Ω×L => w p.1 p.2*F p.1) (μ.prod Measure.count) := by
    apply (hF.comp_fst Measure.count).bdd_mul (c := 1) hm.aestronglyMeasurable
    refine ae_of_all _ (fun p => ?_)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hw0 _ _)] using labelWeight_le_one w hw0 hsum p.1 p.2
  rw [integral_finiteWeightedExtension μ w hw hw0 _ hi]
  simp_rw [←Finset.sum_mul,hsum,one_mul]


/-- Every measurable joint event has its exact conditional-label probability. -/
theorem measureReal_finiteWeightedExtension (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → L → ℝ) (hw : ∀l,Measurable (fun x => w x l)) (hw0 : ∀x l,0≤w x l)
    (hsum : ∀x,∑l,w x l=1) (E : Set (Ω×L)) (hE : MeasurableSet E) :
    (finiteWeightedExtension μ w).real E=∫x,∑l,if (x,l)∈E then w x l else 0 ∂μ := by
  have := finiteWeightedExtension_probability μ w hw hw0 hsum
  have hm := measurable_labelWeight w hw
  let F : Ω×L → ℝ := E.indicator 1
  have hFm : Measurable F := measurable_const.indicator hE
  have hF : Integrable (fun p => w p.1 p.2*F p) (μ.prod Measure.count) := by
    apply (integrable_const (1:ℝ)).mono' (hm.mul hFm).aestronglyMeasurable
    filter_upwards [] with p
    by_cases hp : p∈E
    · simpa only [Pi.mul_apply,F,Set.indicator_of_mem hp,Pi.one_apply,mul_one,Real.norm_eq_abs,
        abs_of_nonneg (hw0 _ _)] using labelWeight_le_one w hw0 hsum p.1 p.2
    · simp only [Pi.mul_apply,F,Set.indicator_of_notMem hp,mul_zero,norm_zero,zero_le_one]
  rw [←integral_indicator_one hE,integral_finiteWeightedExtension μ w hw hw0 _ hF]
  apply integral_congr_ae
  filter_upwards [] with x
  apply Finset.sum_congr rfl
  intro l hl
  by_cases he : (x,l)∈E <;> simp [F,he]

/-- A physical event and a selected finite label set retain the original
physical measure in the remaining integral. -/
theorem measureReal_finiteWeightedExtension_prod (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → L → ℝ) (hw : ∀l,Measurable (fun x => w x l)) (hw0 : ∀x l,0≤w x l)
    (hsum : ∀x,∑l,w x l=1) (E : Set Ω) (hE : MeasurableSet E) (J : Finset L) :
    (finiteWeightedExtension μ w).real (E×ˢ(J : Set L))=∫x in E,∑l∈J,w x l ∂μ := by
  rw [measureReal_finiteWeightedExtension μ w hw hw0 hsum _ (hE.prod J.measurableSet),
    ←integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x∈E
  · simp only [Set.mem_prod,hx,true_and,Finset.mem_coe,Set.indicator_of_mem hx,←Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
  · simp only [Set.mem_prod,hx,false_and,↓reduceIte,Finset.sum_const_zero,Set.indicator_of_notMem hx]

end FiniteLabelExtensions


section MarkedMeasures
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open MeasureTheory Finset
open scoped Classical ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

lemma finite_withDensity_of_nonneg_integrable (μ : Measure Ω) {W : Ω → ℝ}
    (hW : Integrable W μ) (hW0 : ∀x,0≤W x) : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (W x))) := by
  apply isFiniteMeasure_withDensity
  rw [←ofReal_integral_eq_lintegral_ofReal hW (ae_of_all _ hW0)]
  exact ENNReal.ofReal_ne_top

/-- The marked measure retains the original unnormalized set integral. -/
theorem measureReal_withDensity_of_nonneg (μ : Measure Ω) {W : Ω → ℝ}
    (hW : Integrable W μ) (hW0 : ∀x,0≤W x) (E : Set Ω) (hE : MeasurableSet E) :
    (μ.withDensity (fun x => ENNReal.ofReal (W x))).real E=∫x in E,W x ∂μ := by
  rw [measureReal_def,withDensity_apply _ hE,
    ←ofReal_integral_eq_lintegral_ofReal hW.integrableOn (ae_of_all _ hW0),
    ENNReal.toReal_ofReal (integral_nonneg hW0)]

/-- Cauchy-Schwarz converts original joint probabilities into marked joint
costs; the entire physical second moment is retained. -/
theorem abs_marked_measure_tail_le (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → ℝ} (hF : MemLp F 2 μ) {M b : ℝ} (hM : 0≤M) (hb : 0≤b)
    (hsecond : (∫x,(F x)^2 ∂μ)≤M^2) (E : Set Ω) (hE : MeasurableSet E)
    (hprob : μ.real E≤b^2) :
    (μ.withDensity (fun x => ENNReal.ofReal |F x|)).real E≤M*b := by
  have hi : Integrable (fun x => |F x|) μ := by
    simpa only [Real.norm_eq_abs] using (hF.integrable (by norm_num)).norm
  rw [measureReal_withDensity_of_nonneg μ hi (fun x => abs_nonneg _) E hE]
  have h := setIntegral_abs_le_sqrt hF E
  apply h.trans
  apply mul_le_mul
  · exact (Real.sqrt_le_sqrt hsecond).trans_eq (Real.sqrt_sq hM)
  · exact (Real.sqrt_le_sqrt hprob).trans_eq (Real.sqrt_sq hb)
  · exact Real.sqrt_nonneg _
  · exact hM

end MarkedMeasures



section ReplicaEventIntegrals
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
open MeasureTheory Finset
open scoped Classical Topology ENNReal BigOperators

section

lemma sub_fourth_le (a b : ℝ) : (a-b)^4≤8*(a^4+b^4) := by
  have h1 : (a-b)^2≤2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]
  have h2 := mul_self_le_mul_self (sq_nonneg (a-b)) h1
  nlinarith [sq_nonneg (a^2-b^2)]
lemma replica_product_sq_le (a b c d : ℝ) : ((a-b)*(c-d))^2≤4*(a^4+b^4+c^4+d^4) := by
  have h1 := sub_fourth_le a b
  have h2 := sub_fourth_le c d
  nlinarith [sq_nonneg ((a-b)^2-(c-d)^2)]

/-- Exact marginals suffice to bound the replica numerator; independence is
not required. -/
theorem replica_product_second_moment_le_of_marginals {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (π : Measure Ω) (μ : Measure X)
    (a b : Ω → X) (ha : MeasurePreserving a π μ) (hb : MeasurePreserving b π μ)
    (F G : X → ℝ) (hF : Integrable (fun x => (F x)^4) μ)
    (hG : Integrable (fun x => (G x)^4) μ)
    (hN : Integrable (fun z => ((F (a z)-F (b z))*(G (a z)-G (b z)))^2) π)
    {B : ℝ} (hFB : (∫x,(F x)^4 ∂μ)≤B) (hGB : (∫x,(G x)^4 ∂μ)≤B) :
    (∫z,((F (a z)-F (b z))*(G (a z)-G (b z)))^2 ∂π)≤16*B := by
  have hf1:=ha.integrable_comp_of_integrable hF
  have hf2:=hb.integrable_comp_of_integrable hF
  have hg1:=ha.integrable_comp_of_integrable hG
  have hg2:=hb.integrable_comp_of_integrable hG
  simp only [Function.comp_def] at hf1 hf2 hg1 hg2
  have h12 : Integrable (fun z => (F (a z))^4+(F (b z))^4) π := hf1.add hf2
  have h123 : Integrable (fun z => (F (a z))^4+(F (b z))^4+(G (a z))^4) π := h12.add hg1
  have hi : Integrable (fun z => (F (a z))^4+(F (b z))^4+(G (a z))^4+(G (b z))^4) π := h123.add hg2
  have h:=integral_mono hN (hi.const_mul 4) (fun z => replica_product_sq_le (F (a z)) (F (b z)) (G (a z)) (G (b z)))
  rw [integral_const_mul,integral_add h123 hg2,integral_add h12 hg1,integral_add hf1 hf2] at h
  have he (f : Ω → X) (hf : MeasurePreserving f π μ) (H : X → ℝ) (hH : Integrable H μ) :
      (∫z,H (f z) ∂π)=∫x,H x ∂μ := by
    rw [←hf.map_eq]
    exact (integral_map (μ:=π) hf.measurable.aemeasurable
      (by simpa only [hf.map_eq] using hH.aestronglyMeasurable)).symm
  rw [he a ha _ hF,he b hb _ hF,he a ha _ hG,he b hb _ hG] at h
  linarith

/-- Four original fourth moments pay the physical replica numerator. -/
theorem replica_product_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F G : Ω → ℝ)
    (hF : Integrable (fun x => (F x)^4) μ) (hG : Integrable (fun x => (G x)^4) μ)
    (hN : Integrable (fun z : Ω×Ω => ((F z.1-F z.2)*(G z.1-G z.2))^2) (μ.prod μ))
    {B : ℝ} (hFB : (∫x,(F x)^4 ∂μ)≤B) (hGB : (∫x,(G x)^4 ∂μ)≤B) :
    (∫z : Ω×Ω,((F z.1-F z.2)*(G z.1-G z.2))^2 ∂μ.prod μ)≤16*B := by
  exact replica_product_second_moment_le_of_marginals (μ.prod μ) μ Prod.fst Prod.snd
    (measurePreserving_fst (μ:=μ) (ν:=μ)) (measurePreserving_snd (μ:=μ) (ν:=μ))
    F G hF hG hN hFB hGB

end

section
variable {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L] [Fintype L] [MeasurableSingletonClass L]

/-- Restricting a finite label extension keeps the exact, label-dependent
physical event and density. -/
theorem setIntegral_finiteWeightedExtension_fst (μ : Measure Ω) [IsFiniteMeasure μ]
    (w : Ω → L → ℝ) (hw : ∀l,Measurable (fun x => w x l)) (hw0 : ∀x l,0≤w x l)
    (hsum : ∀x,∑l,w x l=1) (F : Ω → ℝ) (hF : Integrable F μ)
    (E : Set (Ω×L)) (hE : MeasurableSet E) :
    (∫z in E,F z.1 ∂finiteWeightedExtension μ w)=
      ∑l : L,∫x in {x | (x,l)∈E},w x l*F x ∂μ := by
  have hm := measurable_labelWeight w hw
  have hi : Integrable (fun z : Ω×L => w z.1 z.2*F z.1) (μ.prod Measure.count) := by
    apply (hF.comp_fst Measure.count).bdd_mul (c := 1) hm.aestronglyMeasurable
    refine ae_of_all _ (fun z => ?_)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hw0 _ _)] using labelWeight_le_one w hw0 hsum z.1 z.2
  have hie : Integrable (fun z : Ω×L => w z.1 z.2*E.indicator (fun z => F z.1) z) (μ.prod Measure.count) := by
    rw [show (fun z : Ω×L => w z.1 z.2*E.indicator (fun z => F z.1) z)=
      E.indicator (fun z => w z.1 z.2*F z.1) by
        funext z
        by_cases hz : z∈E <;> simp [hz]]
    exact hi.indicator hE
  rw [←integral_indicator hE,integral_finiteWeightedExtension μ w hw hw0 _ hie]
  have hEl (l : L) : MeasurableSet {x | (x,l)∈E} := hE.preimage (measurable_id.prodMk measurable_const)
  have hil (l : L) : Integrable (fun x => w x l*F x) μ := by
    apply hF.bdd_mul (c := 1) (hw l).aestronglyMeasurable
    refine ae_of_all _ (fun x => ?_)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hw0 _ _)] using labelWeight_le_one w hw0 hsum x l
  have he (x : Ω) (l : L) : w x l*E.indicator (fun z => F z.1) (x,l)=
      ({x | (x,l)∈E} : Set Ω).indicator (fun x => w x l*F x) x := by
    by_cases hx : (x,l)∈E <;> simp [hx]
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ => (hil l).indicator (hEl l))]
  simp_rw [integral_indicator (hEl _)]

/-- If each finite label fiber cancels on its exact physical event, the
corresponding event integral in the joint law vanishes. -/
theorem setIntegral_finiteWeightedExtension_fst_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    (w : Ω → L → ℝ) (hw : ∀l,Measurable (fun x => w x l)) (hw0 : ∀x l,0≤w x l)
    (hsum : ∀x,∑l,w x l=1) (F : Ω → ℝ) (hF : Integrable F μ)
    (E : Set (Ω×L)) (hE : MeasurableSet E)
    (hzero : ∀l : L,(∫x in {x | (x,l)∈E},w x l*F x ∂μ)=0) :
    (∫z in E,F z.1 ∂finiteWeightedExtension μ w)=0 := by
  rw [setIntegral_finiteWeightedExtension_fst μ w hw hw0 hsum F hF E hE]
  exact Finset.sum_eq_zero (fun l _ => hzero l)

end

section
/-- An exact replica event integral keeps both positive normalizers. -/
theorem setIntegral_prod_tilted_log {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : X → ℝ) (V : Y → ℝ) (hW : Measurable W) (hV : Measurable V)
    (hWpos : ∀x,0<W x) (hVpos : ∀y,0<V y) (hWi : Integrable W μ) (hVi : Integrable V ν)
    (F : X×Y → ℝ) (E : Set (X×Y)) (hE : MeasurableSet E) :
    (∫z in E,F z ∂(μ.tilted (fun x => Real.log (W x))).prod (ν.tilted (fun y => Real.log (V y))))=
      (∫z in E,W z.1*V z.2*F z ∂μ.prod ν)/((∫x,W x ∂μ)*(∫y,V y ∂ν)) := by
  rw [←integral_indicator hE,integral_prod_tilted_log μ ν W V hW hV hWpos hVpos hWi hVi]
  congr 1
  rw [←integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z∈E <;> simp [hz]

end

end ReplicaEventIntegrals

/-- Bounded measurable test functions characterize an exact finite-measure pushforward. -/
lemma measurePreserving_of_integral_bounded {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (f : A → B) (hf : Measurable f)
    (h : ∀ (F : B → ℝ),Measurable F → ∀C : ℝ,(∀x,‖F x‖≤C) →
      (∫x,F (f x) ∂ρ)=∫y,F y ∂σ) : MeasurePreserving f ρ σ := by
  refine ⟨hf,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs]
  rw [←ENNReal.ofReal_toReal (measure_ne_top ρ (f ⁻¹' s)),
    ←ENNReal.ofReal_toReal (measure_ne_top σ s)]
  congr 1
  have he := h (s.indicator (fun _ => (1:ℝ))) (measurable_const.indicator hs) 1
    (fun x => by by_cases hx : x∈s <;> simp [hx])
  have hid : (fun x => s.indicator (fun _ => (1:ℝ)) (f x))=
      (f ⁻¹' s).indicator (fun _ => (1:ℝ)) := by ext x;simp [Set.indicator_apply]
  rw [hid,integral_indicator (hf hs),integral_indicator hs] at he
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ] using he

/-! ## Exact shared-background replica laws

The fiber marginal and the two-replica extension retain the original joint
density and all normalizers. Both replica projections recover the original
joint law; independence is asserted only at a fixed retained coordinate.
-/

section SharedFibers
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Logarithm of the actual fiber normalization. -/
def fiberLogPartition (H : X × Y → ℝ) (x : X) : ℝ :=
  Real.log (∫ y,Real.exp (H (x,y)) ∂ν)

/-- The generated retained-coordinate measure. -/
def fiberMarginal (H : X × Y → ℝ) : Measure X :=
  μ.tilted (fiberLogPartition ν H)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y] in
lemma continuous_fiberLogPartition (H : X × Y → ℝ) (hH : Continuous H) :
    Continuous (fiberLogPartition ν H) := by
  exact (continuous_integral_compact ν _ hH.rexp).log
    (fun x => (integral_exp_pos_compact ν _ (hH.comp (continuous_const.prodMk continuous_id))).ne')

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
lemma exp_fiberLogPartition (H : X × Y → ℝ) (hH : Continuous H) (x : X) :
    Real.exp (fiberLogPartition ν H x)=∫y,Real.exp (H (x,y)) ∂ν :=
  Real.exp_log (integral_exp_pos_compact ν _ (hH.comp (continuous_const.prodMk continuous_id)))

omit [SecondCountableTopology Y] in
lemma isProbabilityMeasure_fiberMarginal (H : X × Y → ℝ) (hH : Continuous H) :
    IsProbabilityMeasure (fiberMarginal μ ν H) :=
  isProbabilityMeasure_tilted (integrable_continuous μ ⟨_,(continuous_fiberLogPartition ν H hH).rexp⟩)

lemma integral_fiberMarginal (H : X × Y → ℝ) (hH : Continuous H)
    (F : X → ℝ) :
    (∫x,F x ∂fiberMarginal μ ν H)=
      (∫x,(∫y,Real.exp (H (x,y)) ∂ν)*F x ∂μ)/(∫p,Real.exp (H p) ∂μ.prod ν) := by
  rw [fiberMarginal,integral_tilted_eq_ratio]
  simp_rw [exp_fiberLogPartition ν H hH]
  congr 1
  exact (integral_prod (fun p => Real.exp (H p))
    (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩)).symm

/-- Exact disintegration of bounded measurable marks under a compact positive density. -/
lemma integral_tilted_disintegration_bounded (H F : X × Y → ℝ)
    (hH : Continuous H) (hF : Measurable F) (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (∫p,F p ∂(μ.prod ν).tilted H)=
      ∫x,(∫y,F (x,y) ∂ν.tilted (fun y => H (x,y))) ∂fiberMarginal μ ν H := by
  rw [integral_tilted_eq_ratio,integral_fiberMarginal μ ν H hH]
  congr 1
  have hi : Integrable (fun p : X × Y => Real.exp (H p)*F p) (μ.prod ν) :=
    (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩).mul_bdd
      hF.aestronglyMeasurable (ae_of_all _ hFC)
  rw [integral_prod _ hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    dsimp only
    rw [integral_tilted_eq_ratio]
    exact (mul_div_cancel₀ _ (integral_exp_pos_compact ν _
      (hH.comp (continuous_const.prodMk continuous_id))).ne').symm)

/-- The retained-coordinate marginal is the exact pushforward of the joint law. -/
lemma measurePreserving_fiberMarginal (H : X × Y → ℝ) (hH : Continuous H) :
    MeasurePreserving Prod.fst ((μ.prod ν).tilted H) (fiberMarginal μ ν H) := by
  have hJ : IsProbabilityMeasure ((μ.prod ν).tilted H) :=
    isProbabilityMeasure_tilted (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩)
  have hM := isProbabilityMeasure_fiberMarginal μ ν H hH
  refine ⟨measurable_fst,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_fst hs]
  rw [←ENNReal.ofReal_toReal (measure_ne_top ((μ.prod ν).tilted H) (Prod.fst ⁻¹' s)),
    ←ENNReal.ofReal_toReal (measure_ne_top (fiberMarginal μ ν H) s)]
  congr 1
  have he := integral_tilted_disintegration_bounded μ ν H
    (fun p : X × Y => s.indicator (fun _ : X => (1:ℝ)) p.1) hH
    ((measurable_const.indicator hs).comp measurable_fst) 1
    (fun p => by by_cases hp : p.1∈s <;> simp [hp])
  have hx (x : X) : (∫ y,s.indicator (fun _ : X => (1:ℝ)) x
      ∂ν.tilted (fun y => H (x,y)))=s.indicator (fun _ => (1:ℝ)) x := by
    have : IsProbabilityMeasure (ν.tilted (fun y => H (x,y))) := isProbabilityMeasure_tilted
      (integrable_continuous ν ⟨fun y => Real.exp (H (x,y)),hH.rexp.comp (continuous_const.prodMk continuous_id)⟩)
    simp
  simp_rw [hx] at he
  have hid : (fun p : X × Y => s.indicator (fun _ : X => (1:ℝ)) p.1)=
      (Prod.fst ⁻¹' s).indicator (fun _ => (1:ℝ)) := by ext p;simp [Set.indicator_apply]
  rw [hid,integral_indicator (measurable_fst hs),integral_indicator hs] at he
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ] using he


/-- The shared-background logarithmic density keeps one inverse fiber partition. -/
def sharedReplicaLogWeight (H : X × Y → ℝ) (p : X × (Y × Y)) : ℝ :=
  H (p.1,p.2.1)+H (p.1,p.2.2)-fiberLogPartition ν H p.1

/-- Two conditional replicas with one retained field drawn from its actual marginal. -/
def sharedReplicaLaw (H : X × Y → ℝ) : Measure (X × (Y × Y)) :=
  (μ.prod (ν.prod ν)).tilted (sharedReplicaLogWeight ν H)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y] in
lemma continuous_sharedReplicaLogWeight (H : X × Y → ℝ) (hH : Continuous H) :
    Continuous (sharedReplicaLogWeight ν H) := by
  exact ((hH.comp (continuous_fst.prodMk continuous_snd.fst)).add
    (hH.comp (continuous_fst.prodMk continuous_snd.snd))).sub
    ((continuous_fiberLogPartition ν H hH).comp continuous_fst)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma sharedReplica_partition_fiber (H : X × Y → ℝ) (hH : Continuous H) (x : X) :
    (∫p,Real.exp (sharedReplicaLogWeight ν H (x,p)) ∂ν.prod ν)=
      ∫y,Real.exp (H (x,y)) ∂ν := by
  simp only [sharedReplicaLogWeight,Real.exp_sub,Real.exp_add,exp_fiberLogPartition ν H hH]
  rw [integral_div,integral_prod_mul (fun y => Real.exp (H (x,y))) (fun y => Real.exp (H (x,y)))]
  exact mul_div_cancel_right₀ _ (integral_exp_pos_compact ν _
    (hH.comp (continuous_const.prodMk continuous_id))).ne'

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma fiberLogPartition_sharedReplica (H : X × Y → ℝ) (hH : Continuous H) :
    fiberLogPartition (ν.prod ν) (sharedReplicaLogWeight ν H)=fiberLogPartition ν H := by
  funext x
  unfold fiberLogPartition
  rw [sharedReplica_partition_fiber ν H hH]

lemma sharedReplica_partition (H : X × Y → ℝ) (hH : Continuous H) :
    (∫p,Real.exp (sharedReplicaLogWeight ν H p) ∂μ.prod (ν.prod ν))=
      ∫p,Real.exp (H p) ∂μ.prod ν := by
  rw [integral_prod (fun p => Real.exp (sharedReplicaLogWeight ν H p)) (integrable_continuous (μ.prod (ν.prod ν))
    ⟨_,(continuous_sharedReplicaLogWeight ν H hH).rexp⟩)]
  simp_rw [sharedReplica_partition_fiber ν H hH]
  exact (integral_prod _ (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩)).symm

lemma isProbabilityMeasure_sharedReplicaLaw (H : X × Y → ℝ) (hH : Continuous H) :
    IsProbabilityMeasure (sharedReplicaLaw μ ν H) :=
  isProbabilityMeasure_tilted (integrable_continuous (μ.prod (ν.prod ν))
    ⟨_,(continuous_sharedReplicaLogWeight ν H hH).rexp⟩)

/-- The two replica weights are divided by the fiber and full partition functions. -/
lemma sharedReplicaLaw_eq_withDensity (H : X × Y → ℝ) (hH : Continuous H) :
    sharedReplicaLaw μ ν H=(μ.prod (ν.prod ν)).withDensity
      (fun p => ENNReal.ofReal (Real.exp (H (p.1,p.2.1))*Real.exp (H (p.1,p.2.2))/
        ((∫y,Real.exp (H (p.1,y)) ∂ν)*(∫q,Real.exp (H q) ∂μ.prod ν)))) := by
  unfold sharedReplicaLaw Measure.tilted
  rw [sharedReplica_partition μ ν H hH]
  congr 1
  funext p
  simp only [sharedReplicaLogWeight,Real.exp_sub,Real.exp_add,exp_fiberLogPartition ν H hH]
  rw [div_div]

omit [CompactSpace X] [SecondCountableTopology X] [CompactSpace Y] in
lemma sharedReplica_fiber (H : X × Y → ℝ) (hH : Continuous H) (x : X) :
    (ν.prod ν).tilted (fun p => sharedReplicaLogWeight ν H (x,p))=
      (ν.tilted (fun y => H (x,y))).prod (ν.tilted (fun y => H (x,y))) := by
  change (ν.prod ν).tilted (fun p => (H (x,p.1)+H (x,p.2))+(-fiberLogPartition ν H x))=_
  rw [tilted_add_const]
  simp only [Measure.tilted,Real.exp_add]
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  rw [integral_prod_mul (fun y => Real.exp (H (x,y))) (fun y => Real.exp (H (x,y))),
    ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_mul_div_comm]

lemma integral_sharedReplicaLaw_bounded (H : X × Y → ℝ) (hH : Continuous H)
    (F : X × (Y × Y) → ℝ) (hF : Measurable F) (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (∫p,F p ∂sharedReplicaLaw μ ν H)=
      ∫x,∫p,F (x,p) ∂(ν.tilted (fun y => H (x,y))).prod (ν.tilted (fun y => H (x,y)))
        ∂fiberMarginal μ ν H := by
  unfold sharedReplicaLaw
  rw [integral_tilted_disintegration_bounded μ (ν.prod ν) _ _
    (continuous_sharedReplicaLogWeight ν H hH) hF C hFC]
  simp_rw [sharedReplica_fiber ν H hH]
  unfold fiberMarginal
  rw [fiberLogPartition_sharedReplica ν H hH]


lemma integral_sharedReplica_left (H : X × Y → ℝ) (hH : Continuous H)
    (F : X × Y → ℝ) (hF : Measurable F) (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (∫p,F (p.1,p.2.1) ∂sharedReplicaLaw μ ν H)=∫p,F p ∂(μ.prod ν).tilted H := by
  rw [integral_sharedReplicaLaw_bounded μ ν H hH (fun p : X × (Y × Y) => F (p.1,p.2.1))
    (hF.comp (measurable_fst.prodMk measurable_snd.fst)) C (fun p => hFC (p.1,p.2.1)),
    integral_tilted_disintegration_bounded μ ν H F hH hF C hFC]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    dsimp only
    have : IsProbabilityMeasure (ν.tilted (fun y => H (x,y))) := isProbabilityMeasure_tilted
      (integrable_continuous ν ⟨fun y => Real.exp (H (x,y)),hH.rexp.comp (continuous_const.prodMk continuous_id)⟩)
    have hi : Integrable (fun p : Y × Y => F (x,p.1))
        ((ν.tilted (fun y => H (x,y))).prod (ν.tilted (fun y => H (x,y)))) :=
      (MemLp.of_bound (hF.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable C
        (ae_of_all _ (fun p => hFC (x,p.1))) : MemLp _ 1 _).integrable le_rfl
    rw [integral_prod _ hi]
    simp)

lemma integral_sharedReplica_right (H : X × Y → ℝ) (hH : Continuous H)
    (F : X × Y → ℝ) (hF : Measurable F) (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (∫p,F (p.1,p.2.2) ∂sharedReplicaLaw μ ν H)=∫p,F p ∂(μ.prod ν).tilted H := by
  rw [integral_sharedReplicaLaw_bounded μ ν H hH (fun p : X × (Y × Y) => F (p.1,p.2.2))
    (hF.comp (measurable_fst.prodMk measurable_snd.snd)) C (fun p => hFC (p.1,p.2.2)),
    integral_tilted_disintegration_bounded μ ν H F hH hF C hFC]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    dsimp only
    have : IsProbabilityMeasure (ν.tilted (fun y => H (x,y))) := isProbabilityMeasure_tilted
      (integrable_continuous ν ⟨fun y => Real.exp (H (x,y)),hH.rexp.comp (continuous_const.prodMk continuous_id)⟩)
    have hi : Integrable (fun p : Y × Y => F (x,p.2))
        ((ν.tilted (fun y => H (x,y))).prod (ν.tilted (fun y => H (x,y)))) :=
      (MemLp.of_bound (hF.comp (measurable_const.prodMk measurable_snd)).aestronglyMeasurable C
        (ae_of_all _ (fun p => hFC (x,p.2))) : MemLp _ 1 _).integrable le_rfl
    rw [integral_prod _ hi]
    simp)

lemma measurePreserving_sharedReplica_left (H : X × Y → ℝ) (hH : Continuous H) :
    MeasurePreserving (fun p : X × (Y × Y) => (p.1,p.2.1))
      (sharedReplicaLaw μ ν H) ((μ.prod ν).tilted H) := by
  have := isProbabilityMeasure_sharedReplicaLaw μ ν H hH
  have : IsProbabilityMeasure ((μ.prod ν).tilted H) :=
    isProbabilityMeasure_tilted (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩)
  exact measurePreserving_of_integral_bounded _ _ _
    (measurable_fst.prodMk measurable_snd.fst) (integral_sharedReplica_left μ ν H hH)

lemma measurePreserving_sharedReplica_right (H : X × Y → ℝ) (hH : Continuous H) :
    MeasurePreserving (fun p : X × (Y × Y) => (p.1,p.2.2))
      (sharedReplicaLaw μ ν H) ((μ.prod ν).tilted H) := by
  have := isProbabilityMeasure_sharedReplicaLaw μ ν H hH
  have : IsProbabilityMeasure ((μ.prod ν).tilted H) :=
    isProbabilityMeasure_tilted (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩)
  exact measurePreserving_of_integral_bounded _ _ _
    (measurable_fst.prodMk measurable_snd.snd) (integral_sharedReplica_right μ ν H hH)


omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y] in
lemma continuous_covariance_tilted_fiber (H F G : X × Y → ℝ)
    (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun x => _root_.ProbabilityTheory.covariance
      (fun y => F (x,y)) (fun y => G (x,y)) (ν.tilted (fun y => H (x,y)))) := by
  have he (x : X) : _root_.ProbabilityTheory.covariance
      (fun y => F (x,y)) (fun y => G (x,y)) (ν.tilted (fun y => H (x,y)))=
      (∫y,F (x,y)*G (x,y) ∂ν.tilted (fun y => H (x,y)))-
      (∫y,F (x,y) ∂ν.tilted (fun y => H (x,y)))*(∫y,G (x,y) ∂ν.tilted (fun y => H (x,y))) := by
    have : IsProbabilityMeasure (ν.tilted (fun y => H (x,y))) := isProbabilityMeasure_tilted
      (integrable_continuous ν ⟨fun y => Real.exp (H (x,y)),hH.rexp.comp (continuous_const.prodMk continuous_id)⟩)
    exact _root_.ProbabilityTheory.covariance_eq_sub
      (ContinuousMap.memLp (p:=2) (ν.tilted (fun y => H (x,y))) ℝ
        (⟨_,hF.comp (continuous_const.prodMk continuous_id)⟩ : C(Y,ℝ)))
      (ContinuousMap.memLp (p:=2) (ν.tilted (fun y => H (x,y))) ℝ
        (⟨_,hG.comp (continuous_const.prodMk continuous_id)⟩ : C(Y,ℝ)))
  simp_rw [he]
  exact (continuous_integral_tilted_fiber ν H _ hH (hF.mul hG)).sub
    ((continuous_integral_tilted_fiber ν H F hH hF).mul (continuous_integral_tilted_fiber ν H G hH hG))

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
lemma covariance_tilted_fiber_eq_replica (H F G : X × Y → ℝ)
    (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) (x : X) :
    _root_.ProbabilityTheory.covariance (fun y => F (x,y)) (fun y => G (x,y))
      (ν.tilted (fun y => H (x,y)))=
      (1/2:ℝ)*(∫p : Y×Y,(F (x,p.1)-F (x,p.2))*(G (x,p.1)-G (x,p.2))
        ∂(ν.tilted (fun y => H (x,y))).prod (ν.tilted (fun y => H (x,y)))) := by
  have : IsProbabilityMeasure (ν.tilted (fun y => H (x,y))) := isProbabilityMeasure_tilted
    (integrable_continuous ν ⟨fun y => Real.exp (H (x,y)),hH.rexp.comp (continuous_const.prodMk continuous_id)⟩)
  exact covariance_eq_replica_integral _
    (ContinuousMap.memLp (p:=2) (ν.tilted (fun y => H (x,y))) ℝ
        (⟨_,hF.comp (continuous_const.prodMk continuous_id)⟩ : C(Y,ℝ)))
    (ContinuousMap.memLp (p:=2) (ν.tilted (fun y => H (x,y))) ℝ
        (⟨_,hG.comp (continuous_const.prodMk continuous_id)⟩ : C(Y,ℝ)))

lemma integral_covariance_eq_sharedReplica (H F G : X × Y → ℝ)
    (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) :
    (∫x,_root_.ProbabilityTheory.covariance (fun y => F (x,y)) (fun y => G (x,y))
      (ν.tilted (fun y => H (x,y))) ∂fiberMarginal μ ν H)=
      (1/2:ℝ)*(∫p,(F (p.1,p.2.1)-F (p.1,p.2.2))*(G (p.1,p.2.1)-G (p.1,p.2.2))
        ∂sharedReplicaLaw μ ν H) := by
  let N : C(X × (Y × Y),ℝ) := ⟨fun p =>
    (F (p.1,p.2.1)-F (p.1,p.2.2))*(G (p.1,p.2.1)-G (p.1,p.2.2)),by fun_prop⟩
  change _=(1/2:ℝ)*(∫p,N p ∂sharedReplicaLaw μ ν H)
  rw [integral_sharedReplicaLaw_bounded μ ν H hH N N.continuous.measurable ‖N‖ N.norm_coe_le_norm]
  simp_rw [covariance_tilted_fiber_eq_replica ν H F G hH hF hG]
  rw [integral_const_mul]
  rfl

omit [IsProbabilityMeasure μ] in
/-- Absolute covariance is taken separately in every fiber before averaging. -/
lemma integral_abs_covariance_replica (H F G : X × Y → ℝ)
    (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) :
    (∫x,|_root_.ProbabilityTheory.covariance (fun y => F (x,y)) (fun y => G (x,y))
      (ν.tilted (fun y => H (x,y)))| ∂fiberMarginal μ ν H)=
      (1/2:ℝ)*(∫x,|∫p : Y×Y,(F (x,p.1)-F (x,p.2))*(G (x,p.1)-G (x,p.2))
        ∂(ν.tilted (fun y => H (x,y))).prod (ν.tilted (fun y => H (x,y)))|
        ∂fiberMarginal μ ν H) := by
  simp_rw [covariance_tilted_fiber_eq_replica ν H F G hH hF hG,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  rw [integral_const_mul]

end SharedFibers

section SharedReplicaTransport
variable {X Y Z : Type*}
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  (μ : Measure X) (ν : Measure Y) (ξ : Measure Z)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]

omit [CompactSpace Y] [BorelSpace Y] in
/-- A measurable family of exact fiber maps transports the shared replica
law, including its inverse fiber partition. No injectivity is required. -/
theorem measurePreserving_sharedReplica_fiber_map
    (f : X → Y → Z) (hf : Measurable (Function.uncurry f))
    (hfm : ∀x,MeasurePreserving (f x) ν ξ)
    (H : X × Z → ℝ) (hH : Continuous H) :
    MeasurePreserving (fun p : X × (Y × Y) => (p.1,(f p.1 p.2.1,f p.1 p.2.2)))
      (sharedReplicaLaw μ ν (fun p => H (p.1,f p.1 p.2))) (sharedReplicaLaw μ ξ H) := by
  let K := fun p : X × Y => H (p.1,f p.1 p.2)
  have hpart (x : X) : fiberLogPartition ν K x=fiberLogPartition ξ H x := by
    unfold fiberLogPartition
    congr 1
    have hg : Measurable (fun z => Real.exp (H (x,z))) :=
      hH.measurable.exp.comp (measurable_const.prodMk measurable_id)
    have he := integral_map (μ:=ν) (hfm x).measurable.aemeasurable hg.aestronglyMeasurable
    rw [(hfm x).map_eq] at he
    exact he.symm
  have hp : MeasurePreserving (fun p : X × (Y × Y) => (p.1,(f p.1 p.2.1,f p.1 p.2.2)))
      (μ.prod (ν.prod ν)) (μ.prod (ξ.prod ξ)) := by
    apply (MeasurePreserving.id μ).skew_product (g:=fun x (p : Y × Y) => (f x p.1,f x p.2))
    · exact (hf.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        (hf.comp (measurable_fst.prodMk measurable_snd.snd))
    · exact ae_of_all _ (fun x => ((hfm x).prod (hfm x)).map_eq)
  have he : (sharedReplicaLogWeight ξ H) ∘
      (fun p : X × (Y × Y) => (p.1,(f p.1 p.2.1,f p.1 p.2.2)))=
      sharedReplicaLogWeight ν K := by
    funext p
    simp only [Function.comp_apply,sharedReplicaLogWeight,hpart,K]
  have h:=measurePreserving_tilted_measurable hp (sharedReplicaLogWeight ξ H)
    (continuous_sharedReplicaLogWeight ξ H hH).measurable
  rw [he] at h
  exact h
end SharedReplicaTransport

end Mettapedia.ProbabilityTheory.ConditionalMoments

section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.ProbabilityTheory.ConditionalMoments

lemma exp_add_le_half_exp_double (a b : ℝ) :
    Real.exp (a+b) ≤ (Real.exp (2*a)+Real.exp (2*b))/2 := by
  have ha : Real.exp (2*a)=Real.exp a^2 := by rw [two_mul,Real.exp_add,pow_two]
  have hb : Real.exp (2*b)=Real.exp b^2 := by rw [two_mul,Real.exp_add,pow_two]
  rw [Real.exp_add,ha,hb]
  nlinarith [sq_nonneg (Real.exp a-Real.exp b)]

lemma integrable_exp_add_of_exp_double {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F G : Ω → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hiF : Integrable (fun x => Real.exp (2*F x)) μ)
    (hiG : Integrable (fun x => Real.exp (2*G x)) μ) :
    Integrable (fun x => Real.exp (F x+G x)) μ := by
  apply ((hiF.add hiG).div_const 2).mono' (hF.add hG).exp.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact exp_add_le_half_exp_double _ _

lemma integral_exp_add_le_of_sources {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F G : Ω → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hiF : Integrable (fun x => Real.exp (2*F x)) μ)
    (hiG : Integrable (fun x => Real.exp (2*G x)) μ)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hbF : (∫x,Real.exp (2*F x) ∂μ)≤Real.exp A)
    (hbG : (∫x,Real.exp (2*G x) ∂μ)≤Real.exp B) :
    (∫x,Real.exp (F x+G x) ∂μ)≤Real.exp (A+B) := by
  have h:=integral_mono (integrable_exp_add_of_exp_double μ F G hF hG hiF hiG)
    ((hiF.add hiG).div_const 2) (fun x => exp_add_le_half_exp_double (F x) (G x))
  simp only [Pi.add_apply] at h
  rw [integral_div,integral_add hiF hiG] at h
  have ha:=Real.exp_le_exp.mpr (le_add_of_nonneg_right hB : A≤A+B)
  have hb:=Real.exp_le_exp.mpr (le_add_of_nonneg_left hA : B≤A+B)
  linarith

/-- Two exact marginals pay a joint exponential source without independence. -/
theorem integral_exp_pair_le_of_marginals {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure Ω) (μ : Measure X) (ν : Measure Y)
    (a : Ω → X) (b : Ω → Y) (ha : MeasurePreserving a π μ) (hb : MeasurePreserving b π ν)
    (F : X → ℝ) (G : Y → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hiF : Integrable (fun x => Real.exp (2*F x)) μ)
    (hiG : Integrable (fun y => Real.exp (2*G y)) ν) :
    (∫p,Real.exp (F (a p)+G (b p)) ∂π) ≤
      ((∫x,Real.exp (2*F x) ∂μ)+(∫y,Real.exp (2*G y) ∂ν))/2 := by
  have hiA : Integrable (fun p => Real.exp (2*F (a p))) π := ha.integrable_comp_of_integrable hiF
  have hiB : Integrable (fun p => Real.exp (2*G (b p))) π := hb.integrable_comp_of_integrable hiG
  have hiAB : Integrable (fun p => (Real.exp (2*F (a p))+Real.exp (2*G (b p)))/2) π :=
    (hiA.add hiB).div_const 2
  have hi : Integrable (fun p => Real.exp (F (a p)+G (b p))) π :=
    integrable_exp_add_of_exp_double π (fun p => F (a p)) (fun p => G (b p))
      (hF.comp ha.measurable) (hG.comp hb.measurable) hiA hiB
  have h:=integral_mono hi hiAB (fun p => exp_add_le_half_exp_double (F (a p)) (G (b p)))
  rw [integral_div,integral_add hiA hiB] at h
  have hA : (∫p,Real.exp (2*F (a p)) ∂π)=∫x,Real.exp (2*F x) ∂μ := by
    rw [←ha.map_eq]
    exact (integral_map (μ:=π) (f:=fun x => Real.exp (2*F x)) ha.measurable.aemeasurable (by simpa only [ha.map_eq] using hiF.aestronglyMeasurable)).symm
  have hB : (∫p,Real.exp (2*G (b p)) ∂π)=∫y,Real.exp (2*G y) ∂ν := by
    rw [←hb.map_eq]
    exact (integral_map (μ:=π) (f:=fun y => Real.exp (2*G y)) hb.measurable.aemeasurable (by simpa only [hb.map_eq] using hiG.aestronglyMeasurable)).symm
  rwa [hA,hB] at h

end Mettapedia.ProbabilityTheory.ConditionalMoments

end


noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open MeasureTheory Finset
open scoped Classical BigOperators

namespace Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Convexity combines exponential source bounds for color classes, without
an independence assumption. The source strength pays the number of colors. -/
theorem integral_exp_sum_le_of_color {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype J] [Nonempty J] [DecidableEq J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset I) (color : I → J) (H : I → Ω → ℝ) (hH : ∀i,Measurable (H i))
    (t K : ℝ) (hK : 0≤K)
    (hi : ∀j,Integrable (fun ω => Real.exp (t*∑i∈s.filter (fun i => color i=j),H i ω)) μ)
    (hbound : ∀j,(∫ω,Real.exp (t*∑i∈s.filter (fun i => color i=j),H i ω) ∂μ)≤
      Real.exp (K*(s.filter (fun i => color i=j)).card)) :
    (∫ω,Real.exp ((t/Fintype.card J)*∑i∈s,H i ω) ∂μ)≤Real.exp (K*s.card) := by
  let N : ℝ:=Fintype.card J
  have hN : 0<N := by dsimp [N];exact_mod_cast Fintype.card_pos
  let X (j : J) (ω : Ω) := t*∑i∈s.filter (fun i => color i=j),H i ω
  have hsum (ω : Ω) : (t/N)*∑i∈s,H i ω=∑j : J,(1/N)•X j ω := by
    simp only [X,smul_eq_mul,←mul_sum]
    have hp:=sum_fiberwise_of_maps_to (s:=s) (t:=univ) (g:=color)
      (fun _ _ => mem_univ _) (fun i => H i ω)
    rw [hp]
    ring
  have hj (ω : Ω) : Real.exp ((t/N)*∑i∈s,H i ω)≤∑j : J,(1/N)*Real.exp (X j ω) := by
    rw [hsum]
    apply convexOn_exp.map_sum_le (fun _ _ => by positivity)
    · simp only [sum_const,card_univ,nsmul_eq_mul]
      change N*(1/N)=1
      exact mul_one_div_cancel hN.ne'
    · exact fun _ _ => Set.mem_univ _
  have hid : Integrable (fun ω => ∑j : J,(1/N)*Real.exp (X j ω)) μ :=
    integrable_finsetSum _ (fun j _ => (hi j).const_mul (1/N))
  have hit : Integrable (fun ω => Real.exp ((t/N)*∑i∈s,H i ω)) μ := by
    apply hid.mono' (by fun_prop)
    filter_upwards [] with ω
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hj ω
  have hb (j : J) : (∫ω,Real.exp (X j ω) ∂μ)≤Real.exp (K*s.card) := by
    apply (hbound j).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hK
  have h:=integral_mono hit hid hj
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (1/N))] at h
  simp_rw [integral_const_mul] at h
  apply h.trans
  calc
    _ ≤ ∑j : J,(1/N)*Real.exp (K*s.card) :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j) (by positivity))
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      change N*((1/N)*Real.exp (K*s.card))=Real.exp (K*s.card)
      field_simp

end Mettapedia.ProbabilityTheory.ConditionalMoments

end
