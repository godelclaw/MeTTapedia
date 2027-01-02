import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.Prod
import Mettapedia.Analysis.LogDetVariation

/-!
# Periodic trace corrections with an isolated singular momentum

A first variation can translate two charged channels in opposite
directions. The momentum derivative has a third-order pole in four
dimensions. Integrate along complete period lines off the singular
fiber and use absolute integrability to pass to the full momentum box.
The determinant comparison extracts the fourth coefficient pointwise
before this integration.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric Matrix
open scoped Matrix.Norms.Elementwise

namespace Mettapedia.Analysis.SingularPeriod

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A local majorant, with no restriction on the assigned value at the origin. -/
theorem integrable {μ : Measure X} [μ.IsAddHaarMeasure] {K : Set X} (hK : IsCompact K)
    {g : X → E} (hm : AEStronglyMeasurable g μ)
    {C α : ℝ} (hα : 0 ≤ α) (hd : α < Module.finrank ℝ X)
    (h : ∀ p ∈ K, p ≠ 0 → ‖g p‖ ≤ C * ‖p‖ ^ (-α)) :
    IntegrableOn g K μ := by
  have hdim : 1 ≤ Module.finrank ℝ X := by
    have hpos : (0 : ℝ) < Module.finrank ℝ X := hα.trans_lt hd
    exact_mod_cast hpos
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
  have hloc : LocallyIntegrable (K.indicator g) μ := by
    refine locallyIntegrable_of_norm_le_rpow hdim hd (C := |C|) ?_ (hm.indicator hK.measurableSet)
    filter_upwards [μ.ae_ne 0] with p hp
    by_cases hmem : p ∈ K
    · rw [indicator_of_mem hmem]
      exact (h p hmem hp).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    · rw [indicator_of_notMem hmem, norm_zero]
      positivity
  exact (hloc.integrableOn_isCompact hK).congr_fun
    (fun p hp => indicator_of_mem hp g) hK.measurableSet

/-- The excluded line has zero transverse measure. The primitive need only
match at the two ends of the interval on the other lines. -/
theorem period [Nontrivial X] [CompleteSpace E] {μ : Measure X} [μ.IsAddHaarMeasure]
    {K : Set X} (hK : MeasurableSet K) {a b : ℝ} (hab : a ≤ b)
    {g : X × ℝ → E} (hint : IntegrableOn g (K ×ˢ Icc a b) (μ.prod volume))
    (F : X → ℝ → E)
    (hd : ∀ x ∈ K, x ≠ 0 → ∀ r ∈ Icc a b, HasDerivAt (F x) (g (x,r)) r)
    (hper : ∀ x ∈ K, x ≠ 0 → F x b = F x a) :
    ∫ p in K ×ˢ Icc a b, g p ∂μ.prod volume = 0 := by
  rw [setIntegral_prod g hint]
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  apply integral_eq_zero_of_ae
  filter_upwards [hint.prod_right_ae, ae_restrict_mem hK,
    ae_restrict_of_ae (μ.ae_ne 0)] with x hx hxK hx0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hline : IntervalIntegrable (fun r => g (x,r)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hx
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rw [uIcc_of_le hab]; exact hd x hxK hx0) hline).trans (sub_eq_zero.mpr (hper x hxK hx0))

abbrev Transverse := Fin 3 → ℝ
abbrev Momentum := Transverse × ℝ

/-- A complex variation of size at most a double pole on a momentum-sized
disc has an integrable first derivative in four dimensions. -/
theorem derivative {K : Set Momentum} (hK : IsCompact K)
    {C c : ℝ} (hc : 0 < c) {g : Momentum → ℝ}
    (hm : AEStronglyMeasurable g volume)
    (F : Momentum → ℂ → ℂ)
    (h : ∀ p ∈ K, p ≠ 0 →
      DiffContOnCl ℂ (F p) (ball 0 (c * ‖p‖)) ∧
      (∀ z ∈ sphere (0 : ℂ) (c * ‖p‖), ‖F p z‖ ≤ C / ‖p‖ ^ 2) ∧
      ‖g p‖ ≤ ‖deriv (F p) 0‖) :
    IntegrableOn g K volume := by
  rw [Measure.volume_eq_prod] at hm ⊢
  refine integrable hK hm (C := C / c) (α := 3) (by norm_num) ?_ ?_
  · norm_num [Momentum, Transverse, Module.finrank_prod, Module.finrank_pi]
  intro p hp hp0
  have hw := norm_pos_iff.mpr hp0
  obtain ⟨hd,hb,hg⟩ := h p hp hp0
  refine (hg.trans (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (mul_pos hc hw) hd hb)).trans_eq ?_
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]
  field_simp

open LogDetVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Comparison with an invertible, moving reference. The trace acts on
the derivative of the complete relative error. -/
theorem relative_fourth {H U : ℝ → Mat ι} {D : Mat ι}
    (hu : ∀ᶠ t in 𝓝 0, (H t).det ≠ 0)
    (hd : HasDerivAt (fun t => (H t)⁻¹ * U t) D 0) :
    HasFourth (fun t => cost (H t + t ^ 3 • U t) - cost (H t)) D.trace := by
  let A (t : ℝ) : Mat ι := 1 + t ^ 3 • ((H t)⁻¹ * U t)
  have hc : ContinuousAt A 0 :=
    (continuousAt_const.add ((continuousAt_id.pow 3).smul hd.continuousAt))
  have hone : A 0 = 1 := by simp [A]
  have hdet : ∀ᶠ t in 𝓝 0, (A t).det ≠ 0 :=
    ((det_smooth.continuous.tendsto _).comp hc.tendsto).eventually
      (eventually_ne_nhds (by rw [hone, det_one]; exact one_ne_zero))
  apply (cubic_fourth hd).congr
  filter_upwards [hu, hdet] with t ht ht'
  have he : H t + t ^ 3 • U t = H t * A t := by
    unfold A
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht), Matrix.one_mul]
  change cost (A t) = cost (H t + t ^ 3 • U t) - cost (H t)
  rw [he, cost, cost, cost, det_mul, Real.log_mul ht ht', add_sub_cancel_left]

lemma trace_deriv {V : ℝ → Mat ι} {D : Mat ι} (hd : HasDerivAt V D 0) :
    HasDerivAt (fun t => (V t).trace) D.trace 0 := by
  have H := (fderiv ℝ cost (1 : Mat ι)).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun x => fderiv ℝ cost (1 : Mat ι) (V x))
    (fderiv ℝ cost (1 : Mat ι) D) 0 at H
  simpa only [cost_fderiv] using H

/-- A trace with oppositely shifted momentum channels. An added term
stationary to first order is harmless even when its value is nonzero. -/
theorem charges {V : ℝ → Mat ι} {D : Mat ι} (hd : HasDerivAt V D 0)
    {f g e : ℝ → ℝ} {a r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (he : HasDerivAt e 0 0)
    (htr : ∀ᶠ t in 𝓝 0, (V t).trace = f (r + a*t) + g (r - a*t) + e t) :
    HasDerivAt (fun x => a * (f x - g x)) D.trace r := by
  have ht := trace_deriv hd
  have hp : HasDerivAt (fun t : ℝ => r + a*t) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul a).const_add r
  have hn : HasDerivAt (fun t : ℝ => r - a*t) (-a) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul a).const_sub r
  have hf' : HasDerivAt f (deriv f r) (r + a*0) := by simpa using hf.hasDerivAt
  have hg' : HasDerivAt g (deriv g r) (r - a*0) := by simpa using hg.hasDerivAt
  have hf'' := hf'.comp (h := fun t => r + a*t) 0 hp
  have hg'' := hg'.comp (h := fun t => r - a*t) 0 hn
  have hsum := (hf''.add hg'').add he
  have heq : D.trace = deriv f r * a + deriv g r * -a + 0 :=
    ht.unique (hsum.congr_of_eventuallyEq htr)
  rw [heq,
    mul_neg, add_zero, ← sub_eq_add_neg, ← sub_mul, mul_comm]
  exact (hf.hasDerivAt.sub hg.hasDerivAt).const_mul a

/-- The quartic coefficient of the logarithmic determinant difference is
integrable with integral zero. Use a complex bound on the relative trace
and a real momentum primitive, for example the one given by `charges`. -/
theorem comparison {K : Set Transverse} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b)
    {H U : Momentum → ℝ → Mat ι} {D : Momentum → Mat ι}
    (hm : AEStronglyMeasurable (fun p => (D p).trace) volume)
    {C c : ℝ} (hc : 0 < c) (F : Momentum → ℂ → ℂ)
    (h : ∀ p ∈ K ×ˢ Icc a b, p ≠ 0 →
      (∀ᶠ t in 𝓝 0, (H p t).det ≠ 0) ∧
      HasDerivAt (fun t => (H p t)⁻¹ * U p t) (D p) 0 ∧
      DiffContOnCl ℂ (F p) (ball 0 (c * ‖p‖)) ∧
      (∀ z ∈ sphere (0 : ℂ) (c * ‖p‖), ‖F p z‖ ≤ C / ‖p‖ ^ 2) ∧
      (∀ᶠ t : ℝ in 𝓝 0, ((H p t)⁻¹ * U p t).trace = (F p t).re))
    (G : Transverse → ℝ → ℝ)
    (hd : ∀ x ∈ K, x ≠ 0 → ∀ r ∈ Icc a b, HasDerivAt (G x) (D (x,r)).trace r)
    (hper : ∀ x ∈ K, x ≠ 0 → G x b = G x a) :
    (∀ p ∈ K ×ˢ Icc a b, p ≠ 0 →
      HasFourth (fun t => cost (H p t + t ^ 3 • U p t) - cost (H p t)) (D p).trace) ∧
    IntegrableOn (fun p => (D p).trace) (K ×ˢ Icc a b) volume ∧
    (∫ p in K ×ˢ Icc a b, (D p).trace) = 0 := by
  refine ⟨fun p hp hp0 => relative_fourth (h p hp hp0).1 (h p hp hp0).2.1, ?_⟩
  have hint : IntegrableOn (fun p => (D p).trace) (K ×ˢ Icc a b) volume := by
    refine derivative (hK.prod isCompact_Icc) hc hm (C := C) F ?_
    intro p hp hp0
    obtain ⟨_,hD,hF,hb,hrep⟩ := h p hp hp0
    refine ⟨hF,hb,?_⟩
    have hc' : HasDerivAt (F p) (deriv (F p) 0) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact (hF.differentiableAt isOpen_ball
        (mem_ball_self (mul_pos hc (norm_pos_iff.mpr hp0)))).hasDerivAt
    have he := (trace_deriv hD).unique (hc'.real_of_complex.congr_of_eventuallyEq hrep)
    rw [he, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod] at hint ⊢
  exact period hK.measurableSet hab hint G hd hper

end Mettapedia.Analysis.SingularPeriod
