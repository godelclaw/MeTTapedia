import MettapediaNS.CIVSmoothedTimeBound
import MettapediaNS.CIVTimePrimitive
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# One compatible space-time representative for spatial smoothing

Separate time representatives at each spatial point have separate null
sets. Uniform spatial Lipschitz bounds make them compatible: first pass
the spatial bound through two observations' common good times, then use
a countable dense spatial set to obtain one good-time set for every
spatial observation. The last theorem applies this construction to the
actual CIV weak equation and derives the spatial bound from the kernel.

This establishes a jointly continuous fixed-kernel representative and
identifies its actual time evolution. A countable kernel family has one
common set of good times. Higher spatial regularity, localization to the
paper's almost-everywhere hypotheses and positive-part energy remain
separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCommonTimeRepresentative

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVPartialDiffusion CIVSmoothedTimeBound CIVWeakTimeEquation
open scoped Topology ContDiff Convolution NNReal

/-- Separate continuous time representatives retain a uniform spatial
Lipschitz bound at every time of a nondegenerate interval. -/
theorem spatial_lipschitz_of_time_representatives
    {E : Type*} [PseudoMetricSpace E] {a b : ℝ} (hab : a < b) {C D : ℝ≥0}
    {f F : ℝ → E → ℝ} (hf : ∀ t, LipschitzWith D (f t))
    (hF : ∀ x, LipschitzWith C (fun t => F t x))
    (hae : ∀ x, (fun t => f t x) =ᵐ[volume.restrict (Icc a b)] (fun t => F t x)) :
    ∀ t ∈ Icc a b, LipschitzWith D (F t) := by
  intro t ht
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : (fun s => max (dist (F s x) (F s y)) (D * dist x y)) =ᵐ[
      volume.restrict (Icc a b)] (fun _ => D * dist x y) := by
    filter_upwards [hae x, hae y] with s hx hy
    rw [← hx, ← hy]
    exact max_eq_right ((hf s).dist_le_mul x y)
  have hc : ContinuousOn (fun s => max (dist (F s x) (F s y)) (D * dist x y)) (Icc a b) :=
    (((hF x).continuous.dist (hF y).continuous).max continuous_const).continuousOn
  have hh := Measure.eqOn_Icc_of_ae_eq volume hab.ne he hc continuous_const.continuousOn
  exact max_eq_right_iff.mp (hh ht)

/-- A countable dense set and spatial continuity turn point-dependent
exceptional times into one exceptional set for the entire spatial field. -/
theorem ae_all_space_of_time_representatives
    {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    {a b : ℝ} (hab : a < b) {C D : ℝ≥0}
    {f F : ℝ → E → ℝ} (hf : ∀ t, LipschitzWith D (f t))
    (hF : ∀ x, LipschitzWith C (fun t => F t x))
    (hae : ∀ x, (fun t => f t x) =ᵐ[volume.restrict (Icc a b)] (fun t => F t x)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, f t x = F t x := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense E
  have hg : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x ∈ S, f t x = F t x :=
    (ae_ball_iff hSc).2 (fun x _ => hae x)
  have hspace := spatial_lipschitz_of_time_representatives hab hf hF hae
  filter_upwards [hg, ae_restrict_mem measurableSet_Icc] with t ht htJ
  have he := Continuous.ext_on hSd (hf t).continuous (hspace t htJ).continuous ht
  exact fun x => congrFun he x

/-- Uniform Lipschitz bounds in both variables give a genuine joint
Lipschitz bound on the space-time cylinder. -/
theorem jointly_lipschitz_of_separate_bounds
    {E : Type*} [PseudoMetricSpace E] {J : Set ℝ} {C D : ℝ≥0}
    {F : ℝ → E → ℝ}
    (htime : ∀ x, LipschitzWith C (fun t => F t x))
    (hspace : ∀ t ∈ J, LipschitzWith D (F t)) :
    LipschitzOnWith (C + D) (uncurry F) (J ×ˢ univ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have hfst : dist p.1 q.1 ≤ dist p q := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hsnd : dist p.2 q.2 ≤ dist p q := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  calc
    _ ≤ dist (F p.1 p.2) (F q.1 p.2) + dist (F q.1 p.2) (F q.1 q.2) :=
      dist_triangle _ _ _
    _ ≤ C * dist p.1 q.1 + D * dist p.2 q.2 :=
      add_le_add ((htime p.2).dist_le_mul _ _) ((hspace q.1 hq.1).dist_le_mul _ _)
    _ ≤ C * dist p q + D * dist p q :=
      add_le_add (mul_le_mul_of_nonneg_left hfst C.coe_nonneg)
        (mul_le_mul_of_nonneg_left hsnd D.coe_nonneg)
    _ = _ := by push_cast; ring

/-- A countable family of actual spatial convolutions has one common set
of good times. This suffices for a sequential smoothing limit; no
intersection over an uncountable family of exceptional sets is used. -/
theorem common_traces_for_countable_kernels
    {E : Type*} [Sub E] [MeasurableSpace E] {μ : Measure E} {a b : ℝ}
    {q : ℝ → E → ℝ} {η : ℕ → E → ℝ} {F : ℕ → ℝ → E → ℝ}
    (h : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
      (q t ⋆[lsmul ℝ ℝ, μ] η n) x = F n t x) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ n x,
      (q t ⋆[lsmul ℝ ℝ, μ] η n) x = F n t x :=
  ae_all_iff.2 h

private theorem bounded_time_locallyIntegrable {f : ℝ → ℝ} {C : ℝ}
    (hf : StronglyMeasurable f) (hb : ∀ t, |f t| ≤ C) : LocallyIntegrable f := by
  rw [locallyIntegrable_iff]
  intro K hK
  apply (integrableOn_const (C := C) hK.measure_ne_top).mono' hf.aestronglyMeasurable.restrict
  exact Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hb t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The bounded scalar supplies spatial regularity of its actual
convolution. Every derivative falls on the compact smooth kernel. -/
theorem convolution_lipschitz {q η : E → ℝ} {M : ℝ}
    (hq : LocallyIntegrable q μ) (hqb : ∀ y, |q y| ≤ M)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    LipschitzWith (Real.toNNReal (M * ∫ z, ‖fderiv ℝ η z‖ ∂μ))
      (q ⋆[lsmul ℝ ℝ, μ] η) := by
  have hM : 0 ≤ M := (abs_nonneg (q 0)).trans (hqb 0)
  have hi : Integrable (fun z => ‖fderiv ℝ η z‖) μ :=
    ((hη.fderiv_right (m := ∞) (by simp)).continuous.integrable_of_hasCompactSupport
      (hc.fderiv ℝ)).norm
  apply lipschitzWith_of_nnnorm_fderiv_le
    (fun x => (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hq
      (hη.of_le (by simp)) x).differentiableAt)
  intro x
  have hn : ‖fderiv ℝ (q ⋆[lsmul ℝ ℝ, μ] η) x‖ ≤ M * ∫ z, ‖fderiv ℝ η z‖ ∂μ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (integral_nonneg fun _ => norm_nonneg _))
    intro v
    have hiV := (directional_smooth hη v).continuous.integrable_of_hasCompactSupport
      (directional_compact hc v) (μ := μ)
    have hv := convolution_abs_le hiV hqb x
    rw [← directional_convolution hq hη hc v] at hv
    have hI : (∫ z, |directional v η z| ∂μ) ≤ (∫ z, ‖fderiv ℝ η z‖ ∂μ) * ‖v‖ := by
      rw [← integral_mul_const]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hi.mul_const ‖v‖)
      exact Eventually.of_forall fun z => by
        simpa only [directional, Real.norm_eq_abs] using (fderiv ℝ η z).le_opNorm v
    calc
      _ = |directional v (q ⋆[lsmul ℝ ℝ, μ] η) x| := Real.norm_eq_abs _
      _ ≤ M * ∫ z, |directional v η z| ∂μ := hv
      _ ≤ M * ((∫ z, ‖fderiv ℝ η z‖ ∂μ) * ‖v‖) := mul_le_mul_of_nonneg_left hI hM
      _ = _ := by ring
  exact_mod_cast hn.trans (Real.le_coe_toNNReal _)

/-- The actual weak PDE admits one compatible representative of each
fixed spatial convolution. One null set in time suffices for all spatial
observations, and the representative is jointly Lipschitz on the cylinder. -/
theorem spatial_convolution_has_common_representative
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {η : E → ℝ} {M L D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hBc : ∀ t, Continuous (B t))
    (hqloc : ∀ t, LocallyIntegrable (q t) μ)
    (hqd : ∀ t, LocallyIntegrable (fun y => q t y * d t y) μ)
    (hBb : ∀ t y, ‖B t y‖ ≤ L) (hdb : ∀ t y, |d t y| ≤ D)
    (hqb : ∀ t y, |q t y| ≤ M)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ C A : ℝ≥0, ∃ F : ℝ → E → ℝ,
      (∀ x, LipschitzWith C (fun t => F t x)) ∧
      (∀ t ∈ Icc a b, LipschitzWith A (F t)) ∧
      LipschitzOnWith (C + A) (uncurry F) (Icc a b ×ˢ univ) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
        (q t ⋆[lsmul ℝ ℝ, μ] η) x = F t x := by
  obtain ⟨C, hC⟩ := spatial_convolution_has_time_representatives hδ hweak
    hBm hdm hqm hBc hqloc hqd hBb hdb hqb hη hc
  choose F hF he using hC
  let A := Real.toNNReal (M * ∫ z, ‖fderiv ℝ η z‖ ∂μ)
  have hf (t : ℝ) : LipschitzWith A (q t ⋆[lsmul ℝ ℝ, μ] η) :=
    convolution_lipschitz (hqloc t) (hqb t) hη hc
  have hs := spatial_lipschitz_of_time_representatives hab hf hF he
  exact ⟨C, A, (fun t x => F x t), hF, hs,
    jointly_lipschitz_of_separate_bounds hF hs,
    ae_all_space_of_time_representatives hab hf hF he⟩

/-- The compatible representative obeys the actual smoothed PDE in
integrated time and almost everywhere in differential time. Neither
identity is an assumption on the supplied weak solution. -/
theorem spatial_convolution_has_identified_evolution
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {η : E → ℝ} {M L D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hBc : ∀ t, Continuous (B t))
    (hqloc : ∀ t, LocallyIntegrable (q t) μ)
    (hqd : ∀ t, LocallyIntegrable (fun y => q t y * d t y) μ)
    (hBb : ∀ t y, ‖B t y‖ ≤ L) (hdb : ∀ t y, |d t y| ≤ D)
    (hqb : ∀ t y, |q t y| ≤ M)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ C A : ℝ≥0, ∃ F : ℝ → E → ℝ,
      (∀ x, LipschitzWith C (fun t => F t x)) ∧
      LipschitzOnWith (C + A) (uncurry F) (Icc a b ×ˢ univ) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
        (q t ⋆[lsmul ℝ ℝ, μ] η) x = F t x) ∧
      ∀ x,
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t x - F s x =
          ∫ u in s..t, partialLaplacian V (q u ⋆[lsmul ℝ ℝ, μ] η) x -
            CIVTransportCommutator.smoothedTransport (μ := μ) (B u) (d u) η (q u) x) ∧
        ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt (fun u => F u x)
          (partialLaplacian V (q t ⋆[lsmul ℝ ℝ, μ] η) x -
            CIVTransportCommutator.smoothedTransport (μ := μ) (B t) (d t) η (q t) x) t := by
  obtain ⟨C, A, F, hFt, _, hFjoint, hFeq⟩ :=
    spatial_convolution_has_common_representative hab hδ hweak hBm hdm hqm hBc
      hqloc hqd hBb hdb hqb hη hc
  refine ⟨C, A, F, hFt, hFjoint, hFeq, fun x => ?_⟩
  let f : ℝ → ℝ := fun t => (q t ⋆[lsmul ℝ ℝ, μ] η) x
  let g : ℝ → ℝ := fun t => partialLaplacian V (q t ⋆[lsmul ℝ ℝ, μ] η) x -
    CIVTransportCommutator.smoothedTransport (μ := μ) (B t) (d t) η (q t) x
  let K : ℝ≥0 := Real.toNNReal (M * ((∫ z, |partialLaplacian V η z| ∂μ) +
    L * (∫ z, ‖fderiv ℝ η z‖ ∂μ) + D * (∫ z, |η z| ∂μ)))
  have hfm : StronglyMeasurable f := by
    simpa only [f, Function.comp_def, id_eq] using
      (CIVSpaceTimeSmoothing.stronglyMeasurable_convolution (μ := μ) hqm hη.continuous).comp_measurable
        (measurable_id.prodMk (measurable_const (a := x)))
  have hgm : StronglyMeasurable g :=
    stronglyMeasurable_smoothed_rhs V hBm hdm hqm hqloc hη hc x
  have hfb (t : ℝ) : |f t| ≤ M * ∫ z, |η z| ∂μ :=
    convolution_abs_le (hη.continuous.integrable_of_hasCompactSupport hc) (hqb t) x
  have hgb (t : ℝ) : |g t| ≤ K :=
    (smoothed_rhs_abs_le V (hBb t) (hdb t) (hqb t) (hqloc t) hη hc x).trans
      (Real.le_coe_toNNReal _)
  have hfloc := bounded_time_locallyIntegrable hfm hfb
  have hgloc := bounded_time_locallyIntegrable hgm hgb
  have he : f =ᵐ[volume.restrict (Icc a b)] (fun t => F t x) :=
    hFeq.mono fun _ ht => ht x
  have hw := CIVTimeRegularization.weakDerivative_spatial_convolution
    hweak hBc hqloc hqd hη hc x
  exact ⟨CIVTimePrimitive.continuous_representative_eq_primitive hab hδ hw hfloc hgloc
      hgb (hFt x).continuous he,
    CIVTimePrimitive.ae_hasDerivAt_continuous_representative hab hδ hw hfloc hgloc
      hgb (hFt x).continuous he⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVCommonTimeRepresentative
