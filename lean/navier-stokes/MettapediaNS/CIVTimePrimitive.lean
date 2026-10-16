import MettapediaNS.CIVTimeRegularization
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Identifying the derivative of the CIV time representative

The actual time convolutions obey the classical fundamental theorem.
Their right-hand sides converge almost everywhere and are uniformly
bounded, so dominated convergence identifies the primitive of the weak
right-hand side. Continuity extends the identity to all interior times.
This identifies the time derivative used by the energy argument; it is
stronger than a bound on an otherwise unspecified derivative.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVTimePrimitive

open Set Filter Function MeasureTheory ContinuousLinearMap Metric
open CIVMollifier CIVTimeRegularization
open scoped Topology ContDiff Convolution NNReal

/-- Actual normalized time convolutions converge under every finite
interval integral when the original scalar is bounded. -/
theorem tendsto_intervalIntegral_convolution
    {g : ℝ → ℝ} (hg : LocallyIntegrable g) {C : ℝ≥0} (hb : ∀ t, |g t| ≤ C)
    {r : ℕ → ℝ} (hrpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) (s t : ℝ) :
    Tendsto (fun n => ∫ u in s..t, (g ⋆[lsmul ℝ ℝ] kernel volume (r n) (hrpos n)) u)
      atTop (𝓝 (∫ u in s..t, g u)) := by
  have hcont (n : ℕ) : Continuous (g ⋆[lsmul ℝ ℝ] kernel volume (r n) (hrpos n)) :=
    (bump (r n) (hrpos n)).hasCompactSupport_normed.continuous_convolution_right
      (lsmul ℝ ℝ) hg (kernel_smooth (r n) (hrpos n)).continuous
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (C : ℝ))
  · exact Eventually.of_forall fun n => (hcont n).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun u _ => by
      simpa only [Real.norm_eq_abs] using
        convolution_bound (r n) (hrpos n) hg C.coe_nonneg hb u
  · exact intervalIntegrable_const
  · filter_upwards [ae_tendsto_convolution hrpos hr hg] with u hu
    exact fun _ => hu

private theorem time_kernel_support {a b δ ε t : ℝ}
    (hε : 0 < ε) (hsmall : 2 * ε < δ) (ht : t ∈ Icc a b) :
    tsupport (fun s => kernel (volume : Measure ℝ) ε hε (t - s)) ⊆
      Ioo (a - δ) (b + δ) := by
  intro s hs
  have h := tsupport_comp_subset_preimage (kernel (volume : Measure ℝ) ε hε)
    (continuous_const.sub continuous_id) hs
  rw [kernel_tsupport] at h
  change dist (t - s) 0 ≤ 2 * ε at h
  have hd : |t - s| ≤ 2 * ε := by simpa only [Real.dist_eq, sub_zero] using h
  rcases abs_le.mp hd with ⟨hl, hu⟩
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The primitive identity holds for any continuous representative of a
weak solution with bounded right-hand side, on a strictly interior,
nondegenerate interval. No derivative of that representative is assumed. -/
theorem continuous_representative_eq_primitive
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {f g F : ℝ → ℝ} {C : ℝ≥0}
    (hweak : HasWeakDerivativeOn (Ioo (a - δ) (b + δ)) f g)
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (hgb : ∀ t, |g t| ≤ C)
    (hF : Continuous F) (hFeq : f =ᵐ[volume.restrict (Icc a b)] F) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t - F s = ∫ u in s..t, g u := by
  let r : ℕ → ℝ := fun n => (δ / 4) * (1 / ((n : ℝ) + 1))
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 4)
  have hsmall (n : ℕ) : 2 * r n < δ := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hn
    dsimp [r]
    nlinarith
  let fn : ℕ → ℝ → ℝ := fun n => f ⋆[lsmul ℝ ℝ] kernel volume (r n) (hrpos n)
  let gn : ℕ → ℝ → ℝ := fun n => g ⋆[lsmul ℝ ℝ] kernel volume (r n) (hrpos n)
  have hgn (n : ℕ) : Continuous (gn n) :=
    (bump (r n) (hrpos n)).hasCompactSupport_normed.continuous_convolution_right
      (lsmul ℝ ℝ) hg (kernel_smooth (r n) (hrpos n)).continuous
  have hd (n : ℕ) (u : ℝ) (hu : u ∈ Icc a b) : HasDerivAt (fn n) (gn n u) u :=
    hasDerivAt_convolution_of_weak hweak hf hg (kernel_smooth _ _)
      (bump (r n) (hrpos n)).hasCompactSupport_normed u
      (time_kernel_support (hrpos n) (hsmall n) hu)
  have hFTC (n : ℕ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      (∫ u in s..t, gn n u) = fn n t - fn n s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hd n u (uIcc_subset_Icc hs ht hu)) ((hgn n).intervalIntegrable s t)
  have hgood : ∀ᵐ t ∂volume.restrict (Icc a b),
      Tendsto (fun n => fn n t) atTop (𝓝 (F t)) := by
    filter_upwards [ae_restrict_of_ae (ae_tendsto_convolution hrpos hr hf), hFeq] with t ht he
    simpa only [he] using ht
  have hpair {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
      (hsl : Tendsto (fun n => fn n s) atTop (𝓝 (F s)))
      (htl : Tendsto (fun n => fn n t) atTop (𝓝 (F t))) :
      F t - F s = ∫ u in s..t, g u := by
    have hint := tendsto_intervalIntegral_convolution hg hgb hrpos hr s t
    have hsub := htl.sub hsl
    simp_rw [← hFTC _ hs ht] at hsub
    exact tendsto_nhds_unique hsub hint
  have hmass : volume (Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
  obtain ⟨s₀, hs₀, hs₀lim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmass hgood
  have hgi (s t : ℝ) : IntervalIntegrable g volume s t :=
    intervalIntegrable_iff.mpr
      ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hprim : Continuous (fun t => F s₀ + ∫ u in s₀..t, g u) :=
    continuous_const.add (intervalIntegral.continuous_primitive hgi s₀)
  have heq : F =ᵐ[volume.restrict (Icc a b)] (fun t => F s₀ + ∫ u in s₀..t, g u) := by
    filter_upwards [hgood, ae_restrict_mem measurableSet_Icc] with t ht htJ
    linarith [hpair hs₀ htJ hs₀lim ht]
  have hall := Measure.eqOn_Icc_of_ae_eq volume hab.ne heq hF.continuousOn hprim.continuousOn
  intro s hs t ht
  rw [hall hs, hall ht]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hgi s₀ s) (hgi s t)
  linarith

/-- The actual weak right-hand side is the derivative almost everywhere
in the interior, not merely a bound on the derivative. -/
theorem ae_hasDerivAt_continuous_representative
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {f g F : ℝ → ℝ} {C : ℝ≥0}
    (hweak : HasWeakDerivativeOn (Ioo (a - δ) (b + δ)) f g)
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (hgb : ∀ t, |g t| ≤ C)
    (hF : Continuous F) (hFeq : f =ᵐ[volume.restrict (Icc a b)] F) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt F (g t) t := by
  have hid := continuous_representative_eq_primitive hab hδ hweak hf hg hgb hF hFeq
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hg),
    ae_restrict_mem measurableSet_Ioo] with t ht htJ
  apply ((ht a).const_add (F a)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htJ.1 htJ.2] with s hs
  have he := hid a ha s ⟨hs.1.le, hs.2.le⟩
  linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVTimePrimitive
