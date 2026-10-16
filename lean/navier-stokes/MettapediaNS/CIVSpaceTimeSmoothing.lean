import MettapediaNS.CIVMollifier

/-!
# Spatial smoothing along measurable time histories

The transport error in Constantin--Ignatova--Vicol, arXiv:2609.20803v2,
Lemma 3.3, must vanish on finite space-time cylinders. The drift, its
weak divergence and the transported scalar may vary measurably in time.
Uniform spatial Lipschitz and scalar bounds on the time interval suffice;
no time derivative or spatial derivative of the scalar is assumed.

This module derives joint measurability from the actual commutator kernel
and promotes the spatial estimate to an iterated space-time squared
integral. The weak evolution equation and comparison are separate steps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSpaceTimeSmoothing

open Set Filter Function MeasureTheory ContinuousLinearMap Metric
open CIVTransportCommutator CIVMollifier
open scoped Topology Convolution NNReal ContDiff

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace T] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
private theorem cylinder_convergence {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → T → E → ℝ} {K : ℝ}
    {ρ : Measure T} {J : Set T} {s : Set E}
    (hFm : ∀ i, StronglyMeasurable (uncurry (F i)))
    (hFb : ∀ i t x, |F i t x| ≤ K)
    (hlim : ∀ᵐ t ∂ρ.restrict J,
      Tendsto (fun i => ∫ x in s, (F i t x)^2 ∂μ) l (𝓝 0))
    (hJ : ρ J ≠ ⊤) (hs : μ s ≠ ⊤) :
    Tendsto (fun i => ∫ t in J, ∫ x in s, (F i t x)^2 ∂μ ∂ρ) l (𝓝 0) := by
  have hGm : ∀ i, StronglyMeasurable (fun t => ∫ x in s, (F i t x)^2 ∂μ) :=
    fun i => ((hFm i).pow 2).integral_prod_right
  have hGb : ∀ i t, ‖∫ x in s, (F i t x)^2 ∂μ‖ ≤ μ.real s * K^2 := by
    intro i t
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    calc
      (∫ x in s, (F i t x)^2 ∂μ) ≤ ∫ _ in s, K^2 ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (integrableOn_const (C := K^2) hs)
        exact Eventually.of_forall fun x => by
          change (F i t x)^2 ≤ K^2
          calc
            (F i t x)^2 = |F i t x|^2 := (sq_abs _).symm
            _ ≤ K^2 := pow_le_pow_left₀ (abs_nonneg _) (hFb i t x) 2
      _ = μ.real s * K^2 := by rw [setIntegral_const, smul_eq_mul]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ρ.restrict J) (l := l)
    (F := fun i t => ∫ x in s, (F i t x)^2 ∂μ) (f := fun _ => (0 : ℝ))
    (fun _ => μ.real s * K^2)
    (Eventually.of_forall fun i => (hGm i).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall (hGb i))
    (integrableOn_const (C := μ.real s * K^2) hJ) hlim
  simpa only [integral_zero] using h

/-- Spatial smoothing preserves joint measurability of a scalar history. -/
theorem stronglyMeasurable_convolution {q : T → E → ℝ} {η : E → ℝ}
    (hq : Measurable (uncurry q)) (hη : Continuous η) :
    StronglyMeasurable (fun p : T × E => (q p.1 ⋆[lsmul ℝ ℝ, μ] η) p.2) := by
  have hm : Measurable (fun p : (T × E) × E => q p.1.1 p.2 * η (p.1.2 - p.2)) :=
    (hq.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hη.measurable.comp (measurable_fst.snd.sub measurable_snd))
  simpa only [convolution_def, lsmul_apply, smul_eq_mul] using
    hm.stronglyMeasurable.integral_prod_right' (ν := μ)

/-- Concrete normalized mollification recovers a bounded scalar history
on every finite cylinder. Joint measurability is derived, not assumed for
the convolutions. -/
theorem tendsto_cylinder_integral_sq_convolution_sub
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {q : T → E → ℝ} {M : ℝ} {ρ : Measure T} {J : Set T} {s : Set E}
    (hqm : Measurable (uncurry q)) (hq : ∀ t, LocallyIntegrable (q t) μ)
    (hM : 0 ≤ M) (hqb : ∀ t x, |q t x| ≤ M)
    (hJ : ρ J ≠ ⊤) (hs : μ s ≠ ⊤) :
    Tendsto (fun i => ∫ t in J, ∫ x in s,
      ((q t ⋆[lsmul ℝ ℝ, μ] kernel μ (r i) (hrpos i)) x - q t x)^2 ∂μ ∂ρ)
      l (𝓝 0) := by
  apply cylinder_convergence (K := 2 * M)
  · intro i
    exact (stronglyMeasurable_convolution hqm (kernel_smooth (r i) (hrpos i)).continuous).sub
      hqm.stronglyMeasurable
  · intro i t x
    exact (abs_sub _ _).trans (by
      have hk := convolution_bound (r i) (hrpos i) (hq t) hM (hqb t) x
      linarith [hqb t x])
  · exact Eventually.of_forall fun t =>
      tendsto_integral_sq_convolution_sub hrpos hr (hq t) hM (hqb t) hs
  · exact hJ
  · exact hs

/-- The integral formula retains measurability jointly in time and the
observation point, including measurable weak divergence and scalar fields. -/
theorem stronglyMeasurable_kernel_pairing
    {B : T → E → E} {d q : T → E → ℝ} {η : E → ℝ}
    (hB : Measurable (uncurry B)) (hd : Measurable (uncurry d))
    (hq : Measurable (uncurry q)) (hη : ContDiff ℝ 1 η) :
    StronglyMeasurable (fun p : T × E =>
      ∫ y, transportKernel (B p.1) (d p.1) η p.2 y * q p.1 y ∂μ) := by
  have heval : Continuous (fun p : E × E => fderiv ℝ η p.1 p.2) :=
    ((hη.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  have hBx : Measurable (fun p : (T × E) × E => B p.1.1 p.1.2) :=
    hB.comp measurable_fst
  have hBy : Measurable (fun p : (T × E) × E => B p.1.1 p.2) :=
    hB.comp (measurable_fst.fst.prodMk measurable_snd)
  have hdy : Measurable (fun p : (T × E) × E => d p.1.1 p.2) :=
    hd.comp (measurable_fst.fst.prodMk measurable_snd)
  have hqy : Measurable (fun p : (T × E) × E => q p.1.1 p.2) :=
    hq.comp (measurable_fst.fst.prodMk measurable_snd)
  have hsub : Measurable (fun p : (T × E) × E => p.1.2 - p.2) :=
    measurable_fst.snd.sub measurable_snd
  have hm : Measurable (fun p : (T × E) × E =>
      transportKernel (B p.1.1) (d p.1.1) η p.1.2 p.2 * q p.1.1 p.2) :=
    ((heval.measurable.comp (hsub.prodMk (hBx.sub hBy))).add
      ((hη.continuous.measurable.comp hsub).mul hdy)).mul hqy
  exact hm.stronglyMeasurable.integral_prod_right'

omit [BorelSpace E] [μ.IsAddHaarMeasure] [MeasurableSpace T] in
private theorem locallyIntegrable_product {q d : E → ℝ} {D : ℝ}
    (hq : LocallyIntegrable q μ) (hd : LocallyIntegrable d μ)
    (hdb : ∀ y, |d y| ≤ D) : LocallyIntegrable (fun y => q y * d y) μ := by
  intro x
  obtain ⟨s, hs, hi⟩ := hq x
  refine ⟨s, hs, hi.mul_bdd (c := D) hd.aestronglyMeasurable.restrict ?_⟩
  exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hdb y

/-- Measurability belongs to the actual derivative/weak-transport
commutator, not just to an unrelated measurable representative. -/
theorem stronglyMeasurable_commutator
    {B : T → E → E} {d q : T → E → ℝ} {η : E → ℝ} {D : ℝ}
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hB : ∀ t, Continuous (B t))
    (hd : ∀ t, LocallyIntegrable (d t) μ) (hq : ∀ t, LocallyIntegrable (q t) μ)
    (hdb : ∀ t y, |d t y| ≤ D)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    StronglyMeasurable (fun p : T × E =>
      transportCommutator (μ := μ) (B p.1) (d p.1) η (q p.1) p.2) := by
  have he : (fun p : T × E =>
      transportCommutator (μ := μ) (B p.1) (d p.1) η (q p.1) p.2) =
      (fun p : T × E => ∫ y,
        transportKernel (B p.1) (d p.1) η p.2 y * q p.1 y ∂μ) := by
    funext p
    exact transportCommutator_eq_integral (hB p.1) hη hc (hq p.1)
      (locallyIntegrable_product (hq p.1) (hd p.1) (hdb p.1)) p.2
  rw [he]
  exact stronglyMeasurable_kernel_pairing hBm hdm hqm hη

/-- The concrete commutator vanishes on a finite cylinder when the weak
divergence identity holds almost everywhere on its time domain. No
divergence identity outside that time domain is required. -/
theorem tendsto_cylinder_integral_sq_commutator_of_ae_divergence
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {B : T → E → E} {d q : T → E → ℝ} {L : ℝ≥0} {D M : ℝ}
    {ρ : Measure T} {J : Set T} {s : Set E}
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q))
    (hB : ∀ t, LipschitzWith L (B t)) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hd : ∀ t, LocallyIntegrable (d t) μ) (hdb : ∀ t y, |d t y| ≤ D)
    (hdiv : ∀ᵐ t ∂ρ.restrict J, HasWeakDivergence (B t) (d t) μ)
    (hq : ∀ t, LocallyIntegrable (q t) μ) (hqb : ∀ t y, |q t y| ≤ M)
    (hJ : ρ J ≠ ⊤) (hs : μ s ≠ ⊤) :
    Tendsto (fun i => ∫ t in J, ∫ x in s,
      (transportCommutator (μ := μ) (B t) (d t)
        (kernel μ (r i) (hrpos i)) (q t) x)^2 ∂μ ∂ρ) l (𝓝 0) := by
  obtain ⟨A, hA, ha⟩ := exists_scaled_bounds (μ := μ)
  let K := A * ((L : ℝ) + D) * M
  let F : ι → T → E → ℝ := fun i t x =>
    transportCommutator (μ := μ) (B t) (d t) (kernel μ (r i) (hrpos i)) (q t) x
  have hFm : ∀ i, StronglyMeasurable (uncurry (F i)) := fun i =>
    stronglyMeasurable_commutator hBm hdm hqm (fun t => (hB t).continuous)
      hd hq hdb (bump (r i) (hrpos i)).contDiff_normed
      (bump (r i) (hrpos i)).hasCompactSupport_normed
  have hFb : ∀ i t x, |F i t x| ≤ K := by
    intro i t x
    exact transportCommutator_bound (hB t) hD hA hM (hd t) (hdb t) (hq t) (hqb t)
      (bump (r i) (hrpos i)).contDiff_normed
      (kernel_tsupport (μ := μ) (r i) (hrpos i)).subset
      (fun x z => (ha (r i) (hrpos i) x z).1)
      (fun x z => (ha (r i) (hrpos i) x z).2) x
  have hlim : ∀ᵐ t ∂ρ.restrict J,
      Tendsto (fun i => ∫ x in s, (F i t x)^2 ∂μ) l (𝓝 0) :=
    hdiv.mono fun t ht => tendsto_integral_sq_commutator hrpos hr (hB t) hD hM
      (hd t) (hdb t) ht (hq t) (hqb t) hs
  exact cylinder_convergence hFm hFb hlim hJ hs

/-- The global-divergence formulation is a specialization of the local
time-domain result. Existing callers retain their interface. -/
theorem tendsto_cylinder_integral_sq_commutator
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {B : T → E → E} {d q : T → E → ℝ} {L : ℝ≥0} {D M : ℝ}
    {ρ : Measure T} {J : Set T} {s : Set E}
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q))
    (hB : ∀ t, LipschitzWith L (B t)) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hd : ∀ t, LocallyIntegrable (d t) μ) (hdb : ∀ t y, |d t y| ≤ D)
    (hdiv : ∀ t, HasWeakDivergence (B t) (d t) μ)
    (hq : ∀ t, LocallyIntegrable (q t) μ) (hqb : ∀ t y, |q t y| ≤ M)
    (hJ : ρ J ≠ ⊤) (hs : μ s ≠ ⊤) :
    Tendsto (fun i => ∫ t in J, ∫ x in s,
      (transportCommutator (μ := μ) (B t) (d t)
        (kernel μ (r i) (hrpos i)) (q t) x)^2 ∂μ ∂ρ) l (𝓝 0) :=
  tendsto_cylinder_integral_sq_commutator_of_ae_divergence hrpos hr hBm hdm hqm
    hB hD hM hd hdb (Eventually.of_forall hdiv) hq hqb hJ hs

end Mettapedia.FluidDynamics.NavierStokes.CIVSpaceTimeSmoothing
