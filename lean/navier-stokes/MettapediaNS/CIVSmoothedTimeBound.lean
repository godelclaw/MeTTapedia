import MettapediaNS.CIVTimeRegularization

/-!
# The time derivative bound from the actual smoothed PDE

For each fixed compact smooth spatial kernel, bounded scalar, drift and
weak divergence give a finite bound on the complete smoothed right-hand
side. The bound contains both kernel derivatives and the divergence term.
It is uniform in the observation point, but need not be uniform as the
kernel radius tends to zero. Its role is time regularity in CIV Lemma 3.3,
not an original-data Navier--Stokes reserve.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSmoothedTimeBound

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVPartialDiffusion CIVTransportCommutator CIVTimeRegularization CIVWeakTimeEquation
open scoped Topology ContDiff Convolution NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem integral_bound_by_translate {F K : E → ℝ} {M : ℝ}
    (hK : Integrable K μ) (x : E)
    (hb : ∀ y, |F y| ≤ M * K (x - y)) :
    |∫ y, F y ∂μ| ≤ M * ∫ z, K z ∂μ := by
  calc
    _ ≤ ∫ y, |F y| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ ≤ ∫ y, M * K (x - y) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        ((hK.comp_sub_left x).const_mul M) (Eventually.of_forall hb)
    _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self K μ x]

/-- Absolute convolution estimate with a bounded scalar and an integrable
kernel. It applies to the differentiated kernels as well. -/
theorem convolution_abs_le {q η : E → ℝ} {M : ℝ}
    (hη : Integrable η μ) (hq : ∀ y, |q y| ≤ M) (x : E) :
    |(q ⋆[lsmul ℝ ℝ, μ] η) x| ≤ M * ∫ z, |η z| ∂μ := by
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  apply integral_bound_by_translate hη.abs x
  intro y
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hq y) (abs_nonneg _)

/-- The complete weak transport term is bounded using the drift and its
weak divergence, with no derivative of the transported scalar. -/
theorem smoothedTransport_abs_le {B : E → E} {d q η : E → ℝ} {M L D : ℝ}
    (hB : ∀ y, ‖B y‖ ≤ L) (hd : ∀ y, |d y| ≤ D) (hq : ∀ y, |q y| ≤ M)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : E) :
    |smoothedTransport (μ := μ) B d η q x| ≤
      M * (L * ∫ z, ‖fderiv ℝ η z‖ ∂μ + D * ∫ z, |η z| ∂μ) := by
  have hM : 0 ≤ M := (abs_nonneg (q 0)).trans (hq 0)
  have hiD : Integrable (fun z => ‖fderiv ℝ η z‖) μ :=
    ((hη.fderiv_right (m := ∞) (by simp)).continuous.integrable_of_hasCompactSupport
      (hc.fderiv ℝ)).norm
  have hiη : Integrable (fun z => |η z|) μ :=
    (hη.continuous.integrable_of_hasCompactSupport hc).abs
  have hiK : Integrable (fun z => L * ‖fderiv ℝ η z‖ + D * |η z|) μ :=
    (hiD.const_mul L).add (hiη.const_mul D)
  have hb := integral_bound_by_translate hiK x (F := fun y =>
    q y * (fderiv ℝ η (x - y) (B y) - η (x - y) * d y)) (M := M) (by
      intro y
      have hfirst : |fderiv ℝ η (x - y) (B y)| ≤ L * ‖fderiv ℝ η (x - y)‖ := by
        calc
          _ = ‖fderiv ℝ η (x - y) (B y)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ η (x - y)‖ * ‖B y‖ := (fderiv ℝ η (x - y)).le_opNorm _
          _ ≤ ‖fderiv ℝ η (x - y)‖ * L := mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
          _ = _ := mul_comm _ _
      have hsecond : |η (x - y) * d y| ≤ D * |η (x - y)| := by
        rw [abs_mul, mul_comm D]
        exact mul_le_mul_of_nonneg_left (hd y) (abs_nonneg _)
      rw [abs_mul]
      exact mul_le_mul (hq y) ((abs_sub _ _).trans (add_le_add hfirst hsecond))
        (abs_nonneg _) (by positivity))
  simpa only [smoothedTransport, integral_add (hiD.const_mul L) (hiη.const_mul D),
    integral_const_mul] using hb

/-- The partial diffusion and complete transport supply the bound on the
actual weak time derivative of spatial smoothing. -/
theorem smoothed_rhs_abs_le {n : ℕ} (V : Fin n → E)
    {B : E → E} {d q η : E → ℝ} {M L D : ℝ}
    (hB : ∀ y, ‖B y‖ ≤ L) (hd : ∀ y, |d y| ≤ D) (hqb : ∀ y, |q y| ≤ M)
    (hq : LocallyIntegrable q μ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : E) :
    |partialLaplacian V (q ⋆[lsmul ℝ ℝ, μ] η) x -
        smoothedTransport (μ := μ) B d η q x| ≤
      M * ((∫ z, |partialLaplacian V η z| ∂μ) +
        L * (∫ z, ‖fderiv ℝ η z‖ ∂μ) + D * (∫ z, |η z| ∂μ)) := by
  have hiΔ := (partialLaplacian_smooth hη V).continuous.integrable_of_hasCompactSupport
    (partialLaplacian_compact hc V) (μ := μ)
  have hdiff := convolution_abs_le hiΔ hqb x
  rw [← partialLaplacian_convolution V hq hη hc] at hdiff
  have htrans := smoothedTransport_abs_le (μ := μ) hB hd hqb hη hc x
  calc
    _ ≤ |partialLaplacian V (q ⋆[lsmul ℝ ℝ, μ] η) x| +
        |smoothedTransport (μ := μ) B d η q x| := abs_sub _ _
    _ ≤ _ := by linarith

/-- Measurability of the complete smoothed transport at a fixed spatial
observation follows from the actual product integral. -/
theorem stronglyMeasurable_smoothedTransport
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {η : E → ℝ}
    (hB : Measurable (uncurry B)) (hd : Measurable (uncurry d))
    (hq : Measurable (uncurry q)) (hη : ContDiff ℝ ∞ η) (x : E) :
    StronglyMeasurable (fun t => smoothedTransport (μ := μ) (B t) (d t) η (q t) x) := by
  have heval : Continuous (fun p : E × E => fderiv ℝ η p.1 p.2) :=
    ((hη.fderiv_right (m := ∞) (by simp)).continuous.comp continuous_fst).clm_apply
      continuous_snd
  have hsub : Measurable (fun p : ℝ × E => x - p.2) :=
    measurable_const.sub measurable_snd
  have hfirst : Measurable (fun p : ℝ × E => fderiv ℝ η (x - p.2) (B p.1 p.2)) := by
    simpa only [Function.comp_def, uncurry] using heval.measurable.comp (hsub.prodMk hB)
  have hkernel : Measurable (fun p : ℝ × E => η (x - p.2)) := by
    simpa only [Function.comp_def] using hη.continuous.measurable.comp hsub
  have hm := hq.mul (hfirst.sub (hkernel.mul hd))
  simpa only [smoothedTransport, Pi.mul_apply, Pi.sub_apply, uncurry] using
    hm.stronglyMeasurable.integral_prod_right' (ν := μ)

/-- Both terms of the actual smoothed weak time derivative are measurable
in time, including the retained divergence correction. -/
theorem stronglyMeasurable_smoothed_rhs {n : ℕ} (V : Fin n → E)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {η : E → ℝ}
    (hB : Measurable (uncurry B)) (hd : Measurable (uncurry d))
    (hq : Measurable (uncurry q)) (hqloc : ∀ t, LocallyIntegrable (q t) μ)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : E) :
    StronglyMeasurable (fun t => partialLaplacian V (q t ⋆[lsmul ℝ ℝ, μ] η) x -
      smoothedTransport (μ := μ) (B t) (d t) η (q t) x) := by
  have hm := CIVSpaceTimeSmoothing.stronglyMeasurable_convolution (μ := μ) hq
    (partialLaplacian_smooth hη V).continuous
  have hmx : StronglyMeasurable (fun t => (q t ⋆[lsmul ℝ ℝ, μ] partialLaplacian V η) x) :=
    by simpa only [Function.comp_def, id_eq] using
      hm.comp_measurable (measurable_id.prodMk (measurable_const (a := x)))
  simp_rw [partialLaplacian_convolution V (hqloc _) hη hc]
  exact hmx.sub (stronglyMeasurable_smoothedTransport hB hd hq hη x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem bounded_time_locallyIntegrable {f : ℝ → ℝ} {C : ℝ}
    (hf : StronglyMeasurable f) (hb : ∀ t, |f t| ≤ C) : LocallyIntegrable f := by
  rw [locallyIntegrable_iff]
  intro K hK
  apply (integrableOn_const (C := C) hK.measure_ne_top).mono' hf.aestronglyMeasurable.restrict
  exact Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hb t

/-- Bounded measurable representatives of the actual PDE give time-
Lipschitz representatives for every smoothed observation, with one
constant independent of the observation point. The weak equation is
needed only on the larger time interval. -/
theorem spatial_convolution_has_time_representatives
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hδ : 0 < δ)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {η : E → ℝ} {M L D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hBc : ∀ t, Continuous (B t))
    (hqloc : ∀ t, LocallyIntegrable (q t) μ)
    (hqd : ∀ t, LocallyIntegrable (fun y => q t y * d t y) μ)
    (hBb : ∀ t y, ‖B t y‖ ≤ L) (hdb : ∀ t y, |d t y| ≤ D)
    (hqb : ∀ t y, |q t y| ≤ M)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ C : ℝ≥0, ∀ x : E, ∃ F : ℝ → ℝ, LipschitzWith C F ∧
      (fun t => (q t ⋆[lsmul ℝ ℝ, μ] η) x) =ᵐ[volume.restrict (Icc a b)] F := by
  let C : ℝ≥0 := Real.toNNReal (M * ((∫ z, |partialLaplacian V η z| ∂μ) +
    L * (∫ z, ‖fderiv ℝ η z‖ ∂μ) + D * (∫ z, |η z| ∂μ)))
  refine ⟨C, fun x => ?_⟩
  let f : ℝ → ℝ := fun t => (q t ⋆[lsmul ℝ ℝ, μ] η) x
  let g : ℝ → ℝ := fun t => partialLaplacian V (q t ⋆[lsmul ℝ ℝ, μ] η) x -
    smoothedTransport (μ := μ) (B t) (d t) η (q t) x
  have hfm : StronglyMeasurable f := by
    simpa only [f, Function.comp_def, id_eq] using
      (CIVSpaceTimeSmoothing.stronglyMeasurable_convolution (μ := μ) hqm hη.continuous).comp_measurable
        (measurable_id.prodMk (measurable_const (a := x)))
  have hgm : StronglyMeasurable g :=
    stronglyMeasurable_smoothed_rhs V hBm hdm hqm hqloc hη hc x
  have hfb (t : ℝ) : |f t| ≤ M * ∫ z, |η z| ∂μ :=
    convolution_abs_le (hη.continuous.integrable_of_hasCompactSupport hc) (hqb t) x
  have hgb (t : ℝ) : |g t| ≤ C :=
    (smoothed_rhs_abs_le V (hBb t) (hdb t) (hqb t) (hqloc t) hη hc x).trans
      (Real.le_coe_toNNReal _)
  exact exists_lipschitz_representative_of_weak hδ
    (weakDerivative_spatial_convolution hweak hBc hqloc hqd hη hc x)
    (bounded_time_locallyIntegrable hfm hfb) (bounded_time_locallyIntegrable hgm hgb) hgb

end Mettapedia.FluidDynamics.NavierStokes.CIVSmoothedTimeBound
