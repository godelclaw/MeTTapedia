import MettapediaNS.CIVPotentialRescaling
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The four-dimensional radial lift of the potential-vorticity equation

For the potential vorticity in CIV, arXiv:2609.20803v2, Section 4, write
`s = ‖X‖²/2` with `X ∈ ℝ⁴`. The drift is `(-X B,U)` and its divergence
is the physical three-dimensional divergence minus `2 B`. In particular,
physical incompressibility does not make this lifted drift solenoidal.

The derivatives and partial Laplacian below are derivatives of the actual
lifted fields. Smooth profile representation is an explicit hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPotentialLift

open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint partialS partialZ)
open _root_.NavierStokes.AxisymmetricResidual (partialT)
open CIVAxisymmetricVorticity CIVPotentialRescaling CIVPartialDiffusion
open CIVTransportCommutator
open MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace

attribute [local fun_prop] directional_smooth

/-- Four radial coordinates and one axial coordinate. -/
abbrev LiftSpace := EuclideanSpace ℝ (Fin 4) × ℝ

private abbrev ds : ProfilePoint := (0, (1, 0))
private abbrev dz : ProfilePoint := (0, (0, 1))

/-- Squared radial coordinate, with its axis value included. -/
def radialEnergy (X : EuclideanSpace ℝ (Fin 4)) : ℝ := ‖X‖ ^ 2 / 2

/-- A point of the smooth profile domain corresponding to the lifted field. -/
def profileAt (t : ℝ) (y : LiftSpace) : ProfilePoint := (t, (radialEnergy y.1, y.2))

/-- The actual radial lift, without division at the axis. -/
def lift (Q : Profile) (t : ℝ) (y : LiftSpace) : ℝ := Q (profileAt t y)

/-- The four physical radial diffusion directions in the lifted space. -/
def radialDirection (j : Fin 4) : LiftSpace := (EuclideanSpace.basisFun (Fin 4) ℝ j, 0)

/-- The axial direction, whose diffusion coefficient is reduced by the zoom. -/
def axialDirection : LiftSpace := (0, 1)

private theorem radialEnergy_smooth : ContDiff ℝ ∞ radialEnergy :=
  (contDiff_norm_sq ℝ).div_const 2

private theorem profileAt_smooth : ContDiff ℝ ∞ (uncurry profileAt) :=
  contDiff_fst.prodMk ((radialEnergy_smooth.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

/-- Smooth profiles give jointly smooth lifted fields. -/
theorem lift_smooth {Q : Profile} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (uncurry (lift Q)) := hQ.comp profileAt_smooth

/-- Smoothness on each actual spatial slice. -/
theorem lift_slice_smooth {Q : Profile} (hQ : ContDiff ℝ ∞ Q) (t : ℝ) :
    ContDiff ℝ ∞ (lift Q t) :=
  hQ.comp (contDiff_const.prodMk ((radialEnergy_smooth.comp contDiff_fst).prodMk contDiff_snd))

private theorem radialEnergy_hasFDerivAt (X : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt radialEnergy (innerSL ℝ X) X := by
  have h := (hasStrictFDerivAt_norm_sq X).hasFDerivAt.const_mul (1 / 2 : ℝ)
  convert! h using 1
  · funext y; dsimp [radialEnergy]; ring
  · ext v
    simp [smul_apply, smul_eq_mul, two_smul]
    ring

private def profileDerivative (y : LiftSpace) : LiftSpace →L[ℝ] ProfilePoint :=
  (0 : LiftSpace →L[ℝ] ℝ).prod
    (((innerSL ℝ y.1).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
      (ContinuousLinearMap.snd ℝ _ ℝ))

private theorem profileAt_hasFDerivAt (t : ℝ) (y : LiftSpace) :
    HasFDerivAt (profileAt t) (profileDerivative y) y :=
  (hasFDerivAt_const t y).prodMk
    (((radialEnergy_hasFDerivAt y.1).comp y hasFDerivAt_fst).prodMk hasFDerivAt_snd)

/-- The complete spatial derivative of the actual lift. -/
theorem fderiv_lift {Q : Profile} (hQ : ContDiff ℝ ∞ Q) (t : ℝ) (y v : LiftSpace) :
    fderiv ℝ (lift Q t) y v =
      partialS Q (profileAt t y) * ⟪y.1, v.1⟫ + partialZ Q (profileAt t y) * v.2 := by
  have h := ((hQ.differentiable (by simp) (profileAt t y)).hasFDerivAt).comp y
    (profileAt_hasFDerivAt t y)
  have he := congrArg (fun L => L v) h.fderiv
  change fderiv ℝ (lift Q t) y v =
    fderiv ℝ Q (profileAt t y) (profileDerivative y v) at he
  rw [he]
  have hv : profileDerivative y v = ⟪y.1, v.1⟫ • ds + v.2 • dz := by
    simp [profileDerivative, ds, dz, Prod.smul_mk, smul_eq_mul]
  rw [hv, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, partialS, partialZ, ds, dz]
  ring

/-- One radial derivative. -/
theorem radial_directional_lift {Q : Profile} (hQ : ContDiff ℝ ∞ Q) (t : ℝ) (j : Fin 4) :
    directional (radialDirection j) (lift Q t) =
      fun y => y.1 j * lift (partialS Q) t y := by
  funext y
  rw [directional, fderiv_lift hQ]
  simp only [radialDirection, EuclideanSpace.inner_basisFun_real, mul_zero, add_zero, lift]
  ring

/-- One axial derivative. -/
theorem axial_directional_lift {Q : Profile} (hQ : ContDiff ℝ ∞ Q) (t : ℝ) :
    directional axialDirection (lift Q t) = lift (partialZ Q) t := by
  funext y
  rw [directional, fderiv_lift hQ]
  simp [axialDirection, lift]

/-- The time derivative uses the same smooth profile as the spatial lift. -/
theorem deriv_lift {Q : Profile} (hQ : ContDiff ℝ ∞ Q) (t : ℝ) (y : LiftSpace) :
    deriv (fun a => lift Q a y) t = partialT Q (profileAt t y) := by
  have hp : HasDerivAt (fun a : ℝ => profileAt a y) (1, (0, 0)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (radialEnergy y.1, y.2))
  have h := (hQ.differentiable (by simp) (profileAt t y)).hasFDerivAt.comp_hasDerivAt t hp
  exact h.deriv

private def radialProjection (j : Fin 4) : LiftSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ ℝ)

/-- A second radial derivative, retaining the first-derivative curvature term. -/
theorem radial_second_lift {Q : Profile} (hQ : ContDiff ℝ ∞ Q) (t : ℝ)
    (j : Fin 4) (y : LiftSpace) :
    directional (radialDirection j) (directional (radialDirection j) (lift Q t)) y =
      lift (partialS Q) t y + (y.1 j) ^ 2 * lift (partialS (partialS Q)) t y := by
  rw [radial_directional_lift hQ]
  have hsQ : ContDiff ℝ ∞ (partialS Q) := directional_smooth hQ ds
  have h := ((radialProjection j).hasFDerivAt (x := y)).mul
    ((lift_slice_smooth hsQ t).differentiable (by simp) y).hasFDerivAt
  have he := congrArg (fun L => L (radialDirection j)) h.fderiv
  change fderiv ℝ (⇑(radialProjection j) * lift (partialS Q) t) y (radialDirection j) = _
  have hd : fderiv ℝ (lift (partialS Q) t) y (radialDirection j) =
      y.1 j * lift (partialS (partialS Q)) t y :=
    congrFun (radial_directional_lift hsQ t j) y
  rw [he]
  simp only [add_apply, smul_apply, smul_eq_mul, hd]
  simp [radialProjection, radialDirection, EuclideanSpace.basisFun_apply]
  ring

/-- The partial Laplacian in four radial dimensions equals the weighted
radial diffusion in the physical potential-vorticity equation. -/
theorem radial_laplacian_lift {Q : Profile} (hQ : ContDiff ℝ ∞ Q) (t : ℝ) (y : LiftSpace) :
    partialLaplacian radialDirection (lift Q t) y =
      2 * radialEnergy y.1 * lift (partialS (partialS Q)) t y +
        4 * lift (partialS Q) t y := by
  simp only [partialLaplacian, radial_second_lift hQ, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul]
  rw [← EuclideanSpace.real_norm_sq_eq]
  dsimp [radialEnergy]
  ring

/-- The drift transported by the lifted scalar. -/
def drift (B U : Profile) (t : ℝ) (y : LiftSpace) : LiftSpace :=
  (-(lift B t y) • y.1, lift U t y)

/-- The actual lifted drift is jointly smooth when its profiles are. -/
theorem drift_smooth {B U : Profile} (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (uncurry (drift B U)) :=
  ((lift_smooth hB).neg.smul contDiff_snd.fst).prodMk (lift_smooth hU)

/-- Actual transport of the lifted scalar agrees with the profile transport. -/
theorem drift_transport_lift {Q : Profile} (hQ : ContDiff ℝ ∞ Q)
    (B U : Profile) (t : ℝ) (y : LiftSpace) :
    fderiv ℝ (lift Q t) y (drift B U t y) =
      -2 * radialEnergy y.1 * lift B t y * lift (partialS Q) t y +
        lift U t y * lift (partialZ Q) t y := by
  rw [fderiv_lift hQ]
  simp [drift, real_inner_smul_right, radialEnergy, lift]
  ring

/-- The equation residual before any weak limit. -/
theorem lifted_residual_eq {Q : Profile} (hQ : ContDiff ℝ ∞ Q)
    {F : Profile} (hF : ContDiff ℝ ∞ F) (B U : Profile) (δ t : ℝ) (y : LiftSpace) :
    deriv (fun a => lift Q a y) t + fderiv ℝ (lift Q t) y (drift B U t y) -
      partialLaplacian radialDirection (lift Q t) y -
      δ ^ 2 * directional axialDirection (directional axialDirection (lift Q t)) y -
      directional axialDirection (fun x => (lift F t x) ^ 2) y =
        anisotropicResidual δ B F U Q (profileAt t y) := by
  have hzQ : ContDiff ℝ ∞ (partialZ Q) := directional_smooth hQ dz
  rw [deriv_lift hQ, drift_transport_lift hQ, radial_laplacian_lift hQ,
    axial_directional_lift hQ, axial_directional_lift hzQ]
  have hsource : (fun x => (lift F t x) ^ 2) = lift (fun p => F p ^ 2) t := rfl
  rw [hsource, axial_directional_lift (hF.pow 2)]
  dsimp [anisotropicResidual, lift, profileAt]
  ring

private theorem radial_drift_derivative {B : Profile} (hB : ContDiff ℝ ∞ B)
    (U : Profile) (t : ℝ) (j : Fin 4) (y : LiftSpace) :
    directional (radialDirection j) (fun x => (drift B U t x).1 j) y =
      -lift B t y - (y.1 j) ^ 2 * lift (partialS B) t y := by
  have hf : (fun x => (drift B U t x).1 j) =
      (fun x => -(lift B t x)) * ⇑(radialProjection j) := by
    funext x
    simp [drift, radialProjection]
  rw [hf]
  have h := (((lift_slice_smooth hB t).neg.differentiable (by simp) y).hasFDerivAt).mul
    ((radialProjection j).hasFDerivAt (x := y))
  have he := congrArg (fun L => L (radialDirection j)) h.fderiv
  change fderiv ℝ ((fun x => -(lift B t x)) * ⇑(radialProjection j)) y (radialDirection j) = _
  rw [he]
  have hd : fderiv ℝ (lift B t) y (radialDirection j) = y.1 j * lift (partialS B) t y :=
    congrFun (radial_directional_lift hB t j) y
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_fun_neg, neg_apply, hd]
  simp [radialProjection, radialDirection, EuclideanSpace.basisFun_apply]
  ring

/-- Summing the actual diagonal derivatives gives the lifted divergence.
The four radial coordinates contribute `-4 B`, whereas physical
three-dimensional incompressibility contains `-2 B`. -/
theorem drift_divergence {B U : Profile} (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    (t : ℝ) (y : LiftSpace) :
    (∑ j : Fin 4, directional (radialDirection j) (fun x => (drift B U t x).1 j) y) +
      directional axialDirection (fun x => (drift B U t x).2) y =
        lift (profileDivergence B U) t y - 2 * lift B t y := by
  have hz : (fun x => (drift B U t x).2) = lift U t := rfl
  rw [hz, axial_directional_lift hU]
  simp only [radial_drift_derivative hB, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
  rw [← EuclideanSpace.real_norm_sq_eq]
  dsimp [lift, profileAt, profileDivergence, radialEnergy]
  ring

private theorem vector_decomposition (y : LiftSpace) :
    y = (∑ j : Fin 4, y.1 j • radialDirection j) + y.2 • axialDirection := by
  ext i
  · simp [radialDirection, axialDirection, EuclideanSpace.basisFun_apply, Prod.fst_sum,
      Pi.single_apply, mul_ite]
  · simp [radialDirection, axialDirection, Prod.snd_sum]

private theorem apply_decomposition (L : LiftSpace →L[ℝ] ℝ) (v : LiftSpace) :
    L v = (∑ j : Fin 4, v.1 j * L (radialDirection j)) + v.2 * L axialDirection := by
  conv_lhs => rw [vector_decomposition v]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- Compact scalar tests justify integration by parts for an actual smooth
field, without a global bound on that field or its derivative. -/
theorem compact_product_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ f : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hf : ContDiff ℝ 1 f) (v : E) :
    (∫ x, fderiv ℝ φ x v * f x + φ x * fderiv ℝ f x v ∂μ) = 0 := by
  have h1 : Integrable (fun x => fderiv ℝ φ x v * f x) μ :=
    (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hf.continuous).integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ v).mul_right
  have h2 : Integrable (fun x => φ x * fderiv ℝ f x v) μ :=
    (hφ.continuous.mul ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hφc.mul_right
  have h3 : Integrable (fun x => φ x * f x) μ :=
    (hφ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hφc.mul_right
  rw [integral_add h1 h2,
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun _ _ => hφ.differentiable one_ne_zero |>.differentiableAt)
      (fun _ _ => hf.differentiable one_ne_zero |>.differentiableAt), add_neg_cancel]

/-- The computed divergence is the actual weak divergence against all
compact C1 spatial tests, including tests with angular dependence. -/
theorem hasWeakDivergence_drift {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (t : ℝ)
    (μ : Measure LiftSpace) [μ.IsAddHaarMeasure] :
    HasWeakDivergence (drift B U t)
      (fun y => lift (profileDivergence B U) t y - 2 * lift B t y) μ := by
  intro φ hφ hc
  have hb : ContDiff ℝ 1 (drift B U t) :=
    ((drift_smooth hB hU).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  let gr (j : Fin 4) (x : LiftSpace) : ℝ :=
    fderiv ℝ φ x (radialDirection j) * (drift B U t x).1 j +
      φ x * fderiv ℝ (fun y => (drift B U t y).1 j) x (radialDirection j)
  let gz (x : LiftSpace) : ℝ := fderiv ℝ φ x axialDirection * (drift B U t x).2 +
    φ x * fderiv ℝ (fun y => (drift B U t y).2) x axialDirection
  have hrc (j : Fin 4) : ContDiff ℝ 1 (fun x => (drift B U t x).1 j) := by
    simpa [radialProjection, Function.comp_def] using (radialProjection j).contDiff.comp hb
  have hgi (j : Fin 4) : Integrable (gr j) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        (hrc j).continuous).add (hφ.continuous.mul
          (((hrc j).continuous_fderiv one_ne_zero).clm_apply continuous_const))
    · exact ((hc.fderiv_apply ℝ (radialDirection j)).mul_right).add hc.mul_right
  have hzi : Integrable gz μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hb.snd.continuous).add (hφ.continuous.mul
          ((hb.snd.continuous_fderiv one_ne_zero).clm_apply continuous_const))
    · exact ((hc.fderiv_apply ℝ axialDirection).mul_right).add hc.mul_right
  have he (x : LiftSpace) :
      fderiv ℝ φ x (drift B U t x) +
        φ x * (lift (profileDivergence B U) t x - 2 * lift B t x) =
      (∑ j : Fin 4, gr j x) + gz x := by
    rw [apply_decomposition, ← drift_divergence hB hU]
    simp only [gr, gz, directional, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    simp only [mul_comm]
    ring
  simp_rw [he]
  rw [integral_add (integrable_finsetSum _ (fun j _ => hgi j)) hzi,
    integral_finsetSum _ (fun j _ => hgi j)]
  have hr (j : Fin 4) : (∫ x, gr j x ∂μ) = 0 := compact_product_ibp hφ hc (hrc j) _
  have hz : (∫ x, gz x ∂μ) = 0 := compact_product_ibp hφ hc hb.snd _
  simp [hr, hz]

end Mettapedia.FluidDynamics.NavierStokes.CIVPotentialLift
