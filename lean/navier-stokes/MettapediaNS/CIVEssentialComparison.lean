import MettapediaNS.CIVSobolevDivergence

/-!
# Comparison from essential spatial bounds at almost every time

Exceptional times and exceptional spatial values must be repaired without
changing the distributional equation. This module constructs bounded
chosen fields from weak spatial derivative data, proves the same weak
equation for them, and transports sharp comparison back to the original
scalar. The nonzero weak divergence is retained throughout.

The final consumer derives weak divergence as the trace of the supplied
weak derivative. Its fields are jointly measurable, its bounds are local
in time, and its conclusion concerns the original scalar.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVEssentialComparison

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVWeakTimeEquation CIVLocalComparison CIVSobolevRepresentative
  CIVSobolevComparison CIVSobolevDivergence CIVTransportCommutator
open scoped Topology NNReal ContDiff

private def clip (M z : ℝ) : ℝ := max (-M) (min M z)

private theorem clip_eq {M z : ℝ} (h : |z| ≤ M) : clip M z = z := by
  rcases abs_le.mp h with ⟨hl, hu⟩
  simp [clip, min_eq_right hu, max_eq_right hl]

private theorem abs_clip_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |clip M z| ≤ M := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem bounded_locallyIntegrable
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [LocallyCompactSpace X] [NormedAddCommGroup Y]
    {ρ : Measure X} [IsLocallyFiniteMeasure ρ] {f : X → Y} {M : ℝ}
    (hm : StronglyMeasurable f) (hb : ∀ x, ‖f x‖ ≤ M) : LocallyIntegrable f ρ := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (integrableOn_const (C := M) hK.measure_ne_top).mono'
    hm.aestronglyMeasurable.restrict (Eventually.of_forall hb)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Essential slice data for the weak comparison equation. These are
weak derivative identities and finite bounds, not comparison premises. -/
structure EssentialSlice (B : E → E) (g : E → E →L[ℝ] E) (d q : E → ℝ)
    (μ : Measure E) (L : ℝ≥0) (P D U : ℝ) : Prop where
  gradient : HasWeakFDeriv B g μ
  divergence : HasWeakDivergence B d μ
  drift_locallyIntegrable : LocallyIntegrable B μ
  gradient_locallyIntegrable : LocallyIntegrable g μ
  gradient_bound : ∀ᵐ x ∂μ, ‖g x‖ ≤ L
  drift_bound : ∀ᵐ x ∂μ, ‖B x‖ ≤ P
  divergence_bound : ∀ᵐ x ∂μ, |d x| ≤ D
  scalar_bound : ∀ᵐ x ∂μ, |q x| ≤ U

/-- The weak divergence and its bound are derived from the same Sobolev
derivative that controls the drift's Lipschitz representative. -/
theorem EssentialSlice.of_weak_fderiv
    {B : E → E} {g : E → E →L[ℝ] E} {q : E → ℝ}
    {L : ℝ≥0} {P U : ℝ}
    (hw : HasWeakFDeriv B g μ) (hBi : LocallyIntegrable B μ)
    (hgi : LocallyIntegrable g μ) (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ L)
    (hBb : ∀ᵐ x ∂μ, ‖B x‖ ≤ P) (hqb : ∀ᵐ x ∂μ, |q x| ≤ U) :
    EssentialSlice B g (fun x => LinearMap.trace ℝ E (g x).toLinearMap) q μ L P
      ((Module.finrank ℝ E : ℝ) * L) U := by
  refine ⟨hw, hasWeakDivergence_trace hw hBi hgi hBb hgb, hBi, hgi, hgb, hBb, ?_, hqb⟩
  filter_upwards [hgb] with x hx
  exact (abs_trace_le_finrank_mul_norm (g x)).trans
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))

/-- Repair exceptional times and values while preserving the complete
distributional PDE. The resulting drift is jointly measurable, bounded
and Lipschitz; the scalar and divergence have pointwise bounds. -/
theorem exists_bounded_weak_representatives
    {n : ℕ} {V : Fin n → E} {I : Set ℝ}
    {B : ℝ → E → E} {g : ℝ → E → E →L[ℝ] E} {d q : ℝ → E → ℝ}
    {L : ℝ≥0} {P D U : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q))
    (hgood : ∀ᵐ t ∂volume.restrict I, EssentialSlice (B t) (g t) (d t) (q t) μ L P D U)
    (heq : ∀ φ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ I ×ˢ univ →
      (∫ t, ∫ x, q t x * testOperator V B d φ t x ∂μ) = 0) :
    ∃ B' : ℝ → E → E, ∃ d' q' : ℝ → E → ℝ,
      WeakSolutionOn I V B' d' q' μ ∧
      Measurable (uncurry B') ∧ Measurable (uncurry d') ∧ Measurable (uncurry q') ∧
      (∀ t, LipschitzWith L (B' t)) ∧
      (∀ t x, ‖B' t x‖ ≤ P) ∧ (∀ t x, |d' t x| ≤ D) ∧ (∀ t x, |q' t x| ≤ U) ∧
      ∀ᵐ t ∂volume.restrict I, q t =ᵐ[μ] q' t := by
  classical
  obtain ⟨B₁, hB₁m, hB₁L, hB₁b, hB₁eq⟩ :=
    exists_bounded_measurable_lipschitz_representatives_ae hP hBm.stronglyMeasurable
      (hgood.mono fun t ht => ⟨ht.gradient, ht.drift_locallyIntegrable,
        ht.gradient_locallyIntegrable, ht.gradient_bound⟩)
      (hgood.mono fun t ht => ht.drift_bound)
  obtain ⟨S, hSae, hSm, hS⟩ := (hgood.and hB₁eq).exists_measurable_mem
  let B' : ℝ → E → E := fun t x => if t ∈ S then B₁ t x else 0
  let d' : ℝ → E → ℝ := fun t x => if t ∈ S then clip D (d t x) else 0
  let q' : ℝ → E → ℝ := fun t x => if t ∈ S then clip U (q t x) else 0
  have hB'm : Measurable (uncurry B') :=
    hB₁m.measurable.ite (hSm.preimage measurable_fst) measurable_const
  have hd'm : Measurable (uncurry d') :=
    (measurable_const.max (measurable_const.min hdm)).ite
      (hSm.preimage measurable_fst) measurable_const
  have hq'm : Measurable (uncurry q') :=
    (measurable_const.max (measurable_const.min hqm)).ite
      (hSm.preimage measurable_fst) measurable_const
  have hBb (t : ℝ) (x : E) : ‖B' t x‖ ≤ P := by
    by_cases ht : t ∈ S
    · simpa only [B', ite_eq_left ht] using hB₁b t x
    · simpa only [B', ite_eq_right ht, norm_zero] using hP
  have hdb (t : ℝ) (x : E) : |d' t x| ≤ D := by
    by_cases ht : t ∈ S
    · simpa only [d', ite_eq_left ht] using abs_clip_le hD (d t x)
    · simpa only [d', ite_eq_right ht, abs_zero] using hD
  have hqb (t : ℝ) (x : E) : |q' t x| ≤ U := by
    by_cases ht : t ∈ S
    · simpa only [q', ite_eq_left ht] using abs_clip_le hU (q t x)
    · simpa only [q', ite_eq_right ht, abs_zero] using hU
  have hBe (t : ℝ) (ht : t ∈ S) : B t =ᵐ[μ] B' t := by
    simpa only [B', ite_eq_left ht] using (hS t ht).2.1
  have hde (t : ℝ) (ht : t ∈ S) : d t =ᵐ[μ] d' t := by
    filter_upwards [(hS t ht).1.divergence_bound] with x hx
    simp only [d', ite_eq_left ht, clip_eq hx]
  have hqe (t : ℝ) (ht : t ∈ S) : q t =ᵐ[μ] q' t := by
    filter_upwards [(hS t ht).1.scalar_bound] with x hx
    simp only [q', ite_eq_left ht, clip_eq hx]
  have hBL (t : ℝ) : LipschitzWith L (B' t) := by
    by_cases ht : t ∈ S
    · have he : B' t = B₁ t := by funext x; simp [B', ht]
      rw [he]; exact hB₁L t
    · have he : B' t = fun _ => 0 := by funext x; simp [B', ht]
      rw [he]; exact (LipschitzWith.const (0 : E)).weaken zero_le
  have hdiv (t : ℝ) : HasWeakDivergence (B' t) (d' t) μ := by
    by_cases ht : t ∈ S
    · exact hasWeakDivergence_congr (hS t ht).1.divergence (hBe t ht) (hde t ht)
    · intro φ hφ hc
      simp [B', d', ht]
  have hqi : LocallyIntegrable (uncurry q') (volume.prod μ) :=
    bounded_locallyIntegrable hq'm.stronglyMeasurable
      (fun p => by simpa only [uncurry, Real.norm_eq_abs] using hqb p.1 p.2)
  have hflux : LocallyIntegrable
      (fun p : ℝ × E => q' p.1 p.2 • B' p.1 p.2) (volume.prod μ) := by
    apply bounded_locallyIntegrable (hq'm.smul hB'm).stronglyMeasurable (M := U * P)
    intro p
    change ‖q' p.1 p.2 • B' p.1 p.2‖ ≤ U * P
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hqb p.1 p.2) (hBb p.1 p.2) (norm_nonneg _) hU
  have hcorr : LocallyIntegrable
      (fun p : ℝ × E => q' p.1 p.2 * d' p.1 p.2) (volume.prod μ) := by
    apply bounded_locallyIntegrable (hq'm.mul hd'm).stronglyMeasurable (M := U * D)
    intro p
    change ‖q' p.1 p.2 * d' p.1 p.2‖ ≤ U * D
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hqb p.1 p.2) (hdb p.1 p.2) (abs_nonneg _) hU
  have hw : WeakSolutionOn I V B' d' q' μ := by
    refine ⟨fun t _ => hdiv t, hqi.locallyIntegrableOn _,
      hflux.locallyIntegrableOn _, hcorr.locallyIntegrableOn _, ?_⟩
    intro φ hφ hc hs
    rw [← heq φ hφ hc hs]
    apply integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict hSae] with t ht
    by_cases hti : t ∈ I
    · have hts := ht hti
      apply integral_congr_ae
      filter_upwards [hBe t hts, hde t hts, hqe t hts] with x hxB hxd hxq
      simp only [testOperator, hxB, hxd, hxq]
    · simp only [testOperator_eq_zero_outside hs hti, mul_zero, integral_zero]
  refine ⟨B', d', q', hw, hB'm, hd'm, hq'm, hBL, hBb, hdb, hqb, ?_⟩
  filter_upwards [hSae] with t ht
  exact hqe t ht

/-- Sharp scalar comparison with essential bounds and weak spatial
derivatives only at almost every time. All normalization fields are
constructed, and the conclusion concerns the original scalar. -/
theorem weak_solution_abs_comparison_of_essential_data
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {g : ℝ → E → E →L[ℝ] E} {d q : ℝ → E → ℝ}
    {L : ℝ≥0} {P D U : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q))
    (hgood : ∀ᵐ t ∂volume.restrict (Ioo (a - δ) (b + δ)),
      EssentialSlice (B t) (g t) (d t) (q t) μ L P D U)
    (heq : ∀ φ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) →
      tsupport (uncurry φ) ⊆ Ioo (a - δ) (b + δ) ×ˢ univ →
      (∫ t, ∫ x, q t x * testOperator V B d φ t x ∂μ) = 0) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M := by
  obtain ⟨B', d', q', hw, hB'm, hd'm, hq'm, hBL, hBb, hdb, hqb, hqe⟩ :=
    exists_bounded_weak_representatives hP hD hU hBm hdm hqm hgood heq
  have hh := weak_solution_abs_comparison_local hab hδ hw hB'm hd'm hq'm
    (fun t _ => hBL t) (fun t _ => hBb t) (fun t _ => hdb t)
    (fun t _ => hqb t) hD hU
  have hsub : Icc a b ⊆ Ioo (a - δ) (b + δ) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [hh, ae_restrict_of_ae_restrict_of_subset hsub hqe,
    ae_restrict_mem measurableSet_Icc] with s hs hseq hsab
  intro M hM hsM
  have hsq : ∀ᵐ x ∂μ, |q' s x| ≤ M := by
    filter_upwards [hseq, hsM] with x hx hbx
    rwa [← hx]
  have htsub : Icc s b ⊆ Ioo (a - δ) (b + δ) :=
    (Icc_subset_Icc_left hsab.1).trans hsub
  filter_upwards [hs M hM hsq,
    ae_restrict_of_ae_restrict_of_subset htsub hqe] with t ht hte
  filter_upwards [ht, hte] with x hbx hx
  rwa [hx]

/-- Comparison on a compact interval directly from measurable Sobolev
data and the actual distributional equation. Neither a Lipschitz drift
representative nor an independent divergence identity is assumed. -/
theorem weak_solution_abs_comparison_of_sobolev_data
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {g : ℝ → E → E →L[ℝ] E} {q : ℝ → E → ℝ}
    {L : ℝ≥0} {P U : ℝ} (hP : 0 ≤ P) (hU : 0 ≤ U)
    (hBm : Measurable (uncurry B)) (hgm : Measurable (uncurry g))
    (hqm : Measurable (uncurry q))
    (hgood : ∀ᵐ t ∂volume.restrict (Ioo (a - δ) (b + δ)),
      HasWeakFDeriv (B t) (g t) μ ∧ LocallyIntegrable (B t) μ ∧
      LocallyIntegrable (g t) μ ∧ (∀ᵐ x ∂μ, ‖g t x‖ ≤ L) ∧
      (∀ᵐ x ∂μ, ‖B t x‖ ≤ P) ∧ (∀ᵐ x ∂μ, |q t x| ≤ U))
    (heq : ∀ φ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) →
      tsupport (uncurry φ) ⊆ Ioo (a - δ) (b + δ) ×ˢ univ →
      (∫ t, ∫ x, q t x * testOperator V B
        (fun t x => LinearMap.trace ℝ E (g t x).toLinearMap) φ t x ∂μ) = 0) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M := by
  have hdm : Measurable (uncurry (fun t x => LinearMap.trace ℝ E (g t x).toLinearMap)) := by
    change Measurable (fun p : ℝ × E => LinearMap.trace ℝ E (g p.1 p.2).toLinearMap)
    simpa only [uncurry] using measurable_trace hgm
  apply weak_solution_abs_comparison_of_essential_data (g := g) (L := L) hab hδ hP
    (mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) L.coe_nonneg) hU hBm
    hdm hqm _ heq
  filter_upwards [hgood] with t ht
  exact EssentialSlice.of_weak_fderiv ht.1 ht.2.1 ht.2.2.1
    ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2

end Mettapedia.FluidDynamics.NavierStokes.CIVEssentialComparison
