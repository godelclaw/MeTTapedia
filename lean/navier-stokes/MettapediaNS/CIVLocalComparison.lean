import MettapediaNS.CIVComparisonLimit

/-!
# Local time hypotheses for partial-diffusion comparison

The comparison in Constantin--Ignatova--Vicol, arXiv:2609.20803v2,
Lemma 3.3 uses bounds on compact time intervals. Extending the fields
by zero outside the working interval supplies the global chosen-field
hypotheses of `CIVComparisonLimit` without changing the equation inside.
The locality of the full adjoint test operator is proved explicitly.

Spatially Lipschitz chosen drift representatives remain hypotheses.
Their construction from almost-everywhere Sobolev data is separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalComparison

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVPartialDiffusion CIVTransportCommutator CIVWeakTimeEquation CIVComparisonLimit
open scoped Topology ContDiff NNReal

section Locality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every term of the adjoint operator vanishes outside the time support
of its space-time test, including the time derivative. -/
theorem testOperator_eq_zero_outside {n : ℕ} {V : Fin n → E}
    {B : ℝ → E → E} {d : ℝ → E → ℝ} {φ : ℝ → E → ℝ} {I : Set ℝ}
    (hφ : tsupport (uncurry φ) ⊆ I ×ˢ univ) {t : ℝ} (ht : t ∉ I) (x : E) :
    testOperator V B d φ t x = 0 := by
  have hn (y : E) : (t, y) ∉ tsupport (uncurry φ) := fun h => ht (hφ h).1
  have hspace : φ t = fun _ => 0 := by
    funext y
    exact image_eq_zero_of_notMem_tsupport (f := uncurry φ) (hn y)
  have hz : uncurry φ =ᶠ[𝓝 (t, x)] 0 := notMem_tsupport_iff_eventuallyEq.mp (hn x)
  have hztime : (fun s => φ s x) =ᶠ[𝓝 t] (fun _ => 0) :=
    hz.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt.tendsto)
  have hd : deriv (fun s => φ s x) t = 0 := by simpa using hztime.deriv_eq
  have hd0 (v : E) : directional v (fun _ : E => (0 : ℝ)) = fun _ => 0 := by
    funext y
    simp [directional]
  simp [testOperator, hd, hspace, partialLaplacian, hd0]

variable [MeasurableSpace E] {μ : Measure E}

/-- Restricting the time domain preserves the same distributional
equation and the same scalar, flux and divergence correction. -/
theorem weak_solution_restrict {n : ℕ} {V : Fin n → E} {I J : Set ℝ}
    {B : ℝ → E → E} {d q : ℝ → E → ℝ}
    (hweak : WeakSolutionOn I V B d q μ) (hJI : J ⊆ I) :
    WeakSolutionOn J V B d q μ := by
  have hsub := Set.prod_mono hJI (subset_refl (univ : Set E))
  exact ⟨fun t ht => hweak.divergence t (hJI ht),
    hweak.scalar_locallyIntegrable.mono_set hsub,
    hweak.flux_locallyIntegrable.mono_set hsub,
    hweak.correction_locallyIntegrable.mono_set hsub,
    fun φ hφ hc hs => hweak.equation φ hφ hc (hs.trans hsub)⟩

private def timeCut {F : Type*} [Zero F] (I : Set ℝ) (f : ℝ → E → F) : ℝ → E → F := by
  classical
  exact fun t x => if t ∈ I then f t x else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
private theorem timeCut_of_mem {F : Type*} [Zero F] {I : Set ℝ} {f : ℝ → E → F}
    {t : ℝ} (ht : t ∈ I) : timeCut I f t = f t := by
  funext x
  simp [timeCut, ht]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
private theorem timeCut_of_not_mem {F : Type*} [Zero F] {I : Set ℝ} {f : ℝ → E → F}
    {t : ℝ} (ht : t ∉ I) : timeCut I f t = fun _ => 0 := by
  funext x
  simp [timeCut, ht]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem measurable_timeCut {F : Type*} [MeasurableSpace F] [Zero F]
    {I : Set ℝ} (hI : MeasurableSet I) {f : ℝ → E → F}
    (hf : Measurable (uncurry f)) : Measurable (uncurry (timeCut I f)) :=
  hf.ite (hI.preimage measurable_fst) measurable_const

private theorem weak_solution_timeCut {n : ℕ} {V : Fin n → E} {I : Set ℝ}
    (hI : MeasurableSet I) {B : ℝ → E → E} {d q : ℝ → E → ℝ}
    (hweak : WeakSolutionOn I V B d q μ) :
    WeakSolutionOn I V (timeCut I B) (timeCut I d) (timeCut I q) μ := by
  have hm := ae_restrict_mem (hI.prod MeasurableSet.univ) (μ := volume.prod μ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simpa only [timeCut_of_mem ht] using hweak.divergence t ht
  · apply hweak.scalar_locallyIntegrable.congr
    filter_upwards [hm] with p hp
    simp [uncurry, timeCut, hp.1]
  · apply hweak.flux_locallyIntegrable.congr
    filter_upwards [hm] with p hp
    simp [timeCut, hp.1]
  · apply hweak.correction_locallyIntegrable.congr
    filter_upwards [hm] with p hp
    simp [timeCut, hp.1]
  · intro φ hφ hc hs
    have he (t : ℝ) (x : E) :
        timeCut I q t x * testOperator V (timeCut I B) (timeCut I d) φ t x =
        q t x * testOperator V B d φ t x := by
      by_cases ht : t ∈ I
      · simp only [timeCut, ite_eq_left ht, testOperator]
      · rw [testOperator_eq_zero_outside (B := B) (d := d) hs ht x]
        simp [timeCut, ht]
    simp_rw [he]
    exact hweak.equation φ hφ hc hs

end Locality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
private theorem locallyIntegrable_of_bound {f : E → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) : LocallyIntegrable f μ := by
  rw [locallyIntegrable_iff]
  intro S hS
  apply (integrableOn_const (C := C) hS.measure_ne_top).mono' hf.aestronglyMeasurable.restrict
  exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x

/-- The scalar comparison requires bounds only on the working interval.
No drift, divergence or scalar bound outside that interval is assumed.
Spatial integrability of the scalar and correction is derived. -/
theorem weak_solution_abs_comparison_local
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {L : ℝ≥0} {U P D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q))
    (hB : ∀ u ∈ Ioo (a - δ) (b + δ), LipschitzWith L (B u))
    (hBb : ∀ u ∈ Ioo (a - δ) (b + δ), ∀ y, ‖B u y‖ ≤ P)
    (hdb : ∀ u ∈ Ioo (a - δ) (b + δ), ∀ y, |d u y| ≤ D)
    (hqb : ∀ u ∈ Ioo (a - δ) (b + δ), ∀ y, |q u y| ≤ U)
    (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M := by
  let I := Ioo (a - δ) (b + δ)
  have hd (u : ℝ) (hu : u ∈ I) : LocallyIntegrable (d u) μ :=
    locallyIntegrable_of_bound (hdm.comp (measurable_const.prodMk measurable_id)) (hdb u hu)
  have hq (u : ℝ) (hu : u ∈ I) : LocallyIntegrable (q u) μ :=
    locallyIntegrable_of_bound (hqm.comp (measurable_const.prodMk measurable_id)) (hqb u hu)
  have hqd (u : ℝ) (hu : u ∈ I) : LocallyIntegrable (fun y => q u y * d u y) μ := by
    apply locallyIntegrable_of_bound
      ((hqm.comp (measurable_const.prodMk measurable_id)).mul
        (hdm.comp (measurable_const.prodMk measurable_id))) (C := U * D)
    intro y
    change |q u y * d u y| ≤ U * D
    rw [abs_mul]
    exact mul_le_mul (hqb u hu y) (hdb u hu y) (abs_nonneg _) hU
  have hIa : a ∈ I := ⟨by linarith, by linarith⟩
  have hP : 0 ≤ P := (norm_nonneg (B a 0)).trans (hBb a hIa 0)
  have hB' (u : ℝ) : LipschitzWith L (timeCut I B u) := by
    by_cases hu : u ∈ I
    · simpa only [timeCut_of_mem hu] using hB u hu
    · simpa only [timeCut_of_not_mem hu] using
        (LipschitzWith.const (0 : E)).weaken (show 0 ≤ L from zero_le)
  have hd' (u : ℝ) : LocallyIntegrable (timeCut I d u) μ := by
    by_cases hu : u ∈ I
    · simpa only [timeCut_of_mem hu] using hd u hu
    · simpa only [timeCut_of_not_mem hu] using
        (locallyIntegrable_zero : LocallyIntegrable (fun _ : E => (0 : ℝ)) μ)
  have hq' (u : ℝ) : LocallyIntegrable (timeCut I q u) μ := by
    by_cases hu : u ∈ I
    · simpa only [timeCut_of_mem hu] using hq u hu
    · simpa only [timeCut_of_not_mem hu] using
        (locallyIntegrable_zero : LocallyIntegrable (fun _ : E => (0 : ℝ)) μ)
  have hqd' (u : ℝ) : LocallyIntegrable (fun y => timeCut I q u y * timeCut I d u y) μ := by
    by_cases hu : u ∈ I
    · simpa only [timeCut, ite_eq_left hu] using hqd u hu
    · simpa only [timeCut, ite_eq_right hu, zero_mul] using (locallyIntegrable_zero : LocallyIntegrable (fun _ : E => (0 : ℝ)) μ)
  have hBb' (u : ℝ) (y : E) : ‖timeCut I B u y‖ ≤ P := by
    by_cases hu : u ∈ I
    · simpa only [timeCut, ite_eq_left hu] using hBb u hu y
    · simpa only [timeCut, ite_eq_right hu, norm_zero] using hP
  have hdb' (u : ℝ) (y : E) : |timeCut I d u y| ≤ D := by
    by_cases hu : u ∈ I
    · simpa only [timeCut, ite_eq_left hu] using hdb u hu y
    · simpa only [timeCut, ite_eq_right hu, abs_zero] using hD
  have hqb' (u : ℝ) (y : E) : |timeCut I q u y| ≤ U := by
    by_cases hu : u ∈ I
    · simpa only [timeCut, ite_eq_left hu] using hqb u hu y
    · simpa only [timeCut, ite_eq_right hu, abs_zero] using hU
  have hh := weak_solution_abs_comparison hab hδ (weak_solution_timeCut measurableSet_Ioo hweak)
    (measurable_timeCut measurableSet_Ioo hBm) (measurable_timeCut measurableSet_Ioo hdm)
    (measurable_timeCut measurableSet_Ioo hqm) hB' hd' hq' hqd' hBb' hdb' hqb' hD hU
  filter_upwards [hh, ae_restrict_mem measurableSet_Icc] with s hs hsab
  have hsI : s ∈ I := ⟨by linarith [hsab.1], by linarith [hsab.2]⟩
  intro M hM hsM
  have hsM' : ∀ᵐ x ∂μ, |timeCut I q s x| ≤ M := by
    simpa only [timeCut, ite_eq_left hsI] using hsM
  filter_upwards [hs M hM hsM', ae_restrict_mem measurableSet_Icc] with t ht htsb
  have htI : t ∈ I := ⟨by linarith [hsab.1, htsb.1], by linarith [htsb.2]⟩
  change ∀ᵐ x ∂μ, |timeCut I q t x| ≤ M at ht
  rw [timeCut_of_mem htI] at ht
  exact ht

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalComparison
