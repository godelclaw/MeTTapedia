import MettapediaNS.CIVLiftedWeakEquation

/-!
# The actual angular momentum equation for the anisotropic circulation

The cylindrical angular residual comes from the Cartesian momentum
equation with an axisymmetric pressure. Its normalization retains the
force as `lambda^4 delta F_force`. The circulation is `R^2 F`, since the
angular velocity itself is `R F`. No incompressibility or derivative of
the force is needed to identify this torque equation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCirculation

open Set Filter Function MeasureTheory
open CIVPotentialRescaling CIVPartialDiffusion
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint partialS partialZ profilePoint)
open _root_.NavierStokes.AxisymmetricResidual
open _root_.NavierStokes.ProblemStatement
open scoped Topology ContDiff

/-- Radial and axial coordinates in the actual circulation comparison. -/
abbrev Plane := ℝ × ℝ

/-- Smooth profiles are sampled at radial energy `R^2/2`. -/
def planePoint (t : ℝ) (x : Plane) : ProfilePoint := (t, (x.1 ^ 2 / 2, x.2))

/-- The same smooth profile, pulled back to radial--axial coordinates. -/
def planeLift (F : Profile) (t : ℝ) (x : Plane) : ℝ := F (planePoint t x)

theorem planeLift_smooth {F : Profile} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (uncurry (planeLift F)) := by
  apply hF.comp
  exact contDiff_fst.prodMk
    (((contDiff_snd.fst.pow 2).div_const 2).prodMk contDiff_snd.snd)

theorem planeLift_slice_smooth {F : Profile} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    ContDiff ℝ ∞ (planeLift F t) := by
  apply hF.comp
  exact contDiff_const.prodMk (((contDiff_fst.pow 2).div_const 2).prodMk contDiff_snd)

private def planeDerivative (x : Plane) : Plane →L[ℝ] ProfilePoint :=
  (0 : Plane →L[ℝ] ℝ).prod
    ((x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem planePoint_hasFDerivAt (t : ℝ) (x : Plane) :
    HasFDerivAt (planePoint t) (planeDerivative x) x := by
  have hr := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).const_mul (1 / 2 : ℝ)
  convert! (hasFDerivAt_const t x).prodMk (hr.prodMk hasFDerivAt_snd) using 1
  · funext y; simp [planePoint]; ring
  · simp [planeDerivative, smul_smul]

/-- The derivative of the actual pullback retains both physical directions. -/
theorem fderiv_planeLift {F : Profile} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x v : Plane) :
    fderiv ℝ (planeLift F t) x v =
      partialS F (planePoint t x) * (x.1 * v.1) + partialZ F (planePoint t x) * v.2 := by
  have h := ((hF.differentiable (by simp) (planePoint t x)).hasFDerivAt).comp x
    (planePoint_hasFDerivAt t x)
  have he := congrArg (fun L => L v) h.fderiv
  change fderiv ℝ (planeLift F t) x v = fderiv ℝ F (planePoint t x) (planeDerivative x v) at he
  rw [he]
  have hv : planeDerivative x v = (x.1 * v.1) • (0, (1, 0)) + v.2 • (0, (0, 1)) := by
    simp [planeDerivative, Prod.smul_mk, smul_eq_mul]
  rw [hv, map_add, map_smul, map_smul]
  simp only [partialS, partialZ, smul_eq_mul]
  ring

theorem deriv_planeLift {F : Profile} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : Plane) :
    deriv (fun a => planeLift F a x) t = partialT F (planePoint t x) := by
  have hp : HasDerivAt (fun a : ℝ => planePoint a x) (1, (0, 0)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (x.1 ^ 2 / 2, x.2))
  exact ((hF.differentiable (by simp) (planePoint t x)).hasFDerivAt.comp_hasDerivAt t hp).deriv

/-- The actual Cartesian sample for a radial--axial point. -/
def physicalSample (ℓ δ c : ℝ) (x : Plane) : Space :=
  pack (ℓ * x.1) 0 (c + ℓ / δ * x.2)

theorem profilePoint_physicalSample (ℓ δ c t : ℝ) (x : Plane) :
    profilePoint (ℓ ^ 2 * t) (physicalSample ℓ δ c x) = sample ℓ δ c (planePoint t x) := by
  simp [profilePoint, physicalSample, sample, planePoint,
    _root_.NavierStokes.AxisymmetricFields.radialEnergy]
  ring

/-- The positive-sign scalar angular equation before multiplication by
`R^2`. Its axial viscosity has the actual anisotropic coefficient. -/
def angularResidual (δ : ℝ) (B F U : Profile) (p : ProfilePoint) : ℝ :=
  partialT F p - 2 * p.2.1 * B p * partialS F p + U p * partialZ F p -
    (2 * p.2.1 * partialS (partialS F) p + 4 * partialS F p +
      δ ^ 2 * partialZ (partialZ F) p) - 2 * B p * F p

theorem angularResidual_one (B F U : Profile) (p : ProfilePoint) :
    angularResidual 1 B F U p = -residualAngular B F U p := by
  unfold angularResidual residualAngular advectionAngular laplaceWeighted
  ring

/-- Angular projection of the literal Cartesian momentum equation
identifies the actual force profile, with pressure cancelling exactly. -/
theorem angularResidual_eq_force {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (Bf Ff Uf : Profile) (t : ℝ) (x : Space)
    (haxis : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0)
    (heq : navierStokesResidual (velocity B F U) (pressure P) t x = velocity Bf Ff Uf (t, x)) :
    angularResidual 1 B F U (profilePoint t x) = Ff (profilePoint t x) := by
  have hr := navierStokesResidual_velocity (t := t)
    (fun _ => (hB.of_le (by simp)).contDiffAt)
    (fun _ => (hF.of_le (by simp)).contDiffAt)
    (fun _ => (hU.of_le (by simp)).contDiffAt)
    (fun y => hP.differentiable (by simp) (profilePoint t y)) x
  rw [hr] at heq
  have hh := congrArg (fun q : Space => x 0 * q 1 - x 1 * q 0) heq
  simp only [pack_one, pack_zero, velocity, componentY, componentX, lift] at hh
  have ha : ((x 0) ^ 2 + (x 1) ^ 2) * (-residualAngular B F U (profilePoint t x)) =
      ((x 0) ^ 2 + (x 1) ^ 2) * Ff (profilePoint t x) := by
    convert hh using 1 <;> first | rfl | ring
  rw [angularResidual_one]
  exact mul_left_cancel₀ haxis ha

/-- The actual anisotropic normalization of the angular residual. -/
theorem rescaled_angularResidual {F : Profile} (hF : ContDiff ℝ ∞ F)
    (B U : Profile) (ℓ δ c : ℝ) (hδ : δ ≠ 0) (p : ProfilePoint) :
    angularResidual δ (scaledProfile ℓ δ c (ℓ ^ 2) B)
      (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F) (scaledProfile ℓ δ c (ℓ * δ) U) p =
      ℓ ^ 4 * δ * angularResidual 1 B F U (sample ℓ δ c p) := by
  have hsF : ContDiff ℝ ∞ (partialS F) := directional_smooth hF (0, (1, 0))
  have hzF : ContDiff ℝ ∞ (partialZ F) := directional_smooth hF (0, (0, 1))
  unfold angularResidual
  rw [dt_scaled hF, ds_scaled hF, dz_scaled hF, ds_scaled hsF, dz_scaled hzF]
  dsimp [scaledProfile, sample]
  field_simp

/-- The original Cartesian equation at the constructed sampled point
supplies the normalized angular source. -/
theorem rescaled_angularResidual_eq_force {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (Bf Ff Uf : Profile) (ℓ δ c : ℝ) (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0)
    (t : ℝ) (x : Plane) (hx : x.1 ≠ 0)
    (heq : navierStokesResidual (velocity B F U) (pressure P)
      (ℓ ^ 2 * t) (physicalSample ℓ δ c x) =
        velocity Bf Ff Uf (ℓ ^ 2 * t, physicalSample ℓ δ c x)) :
    angularResidual δ (scaledProfile ℓ δ c (ℓ ^ 2) B)
      (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F) (scaledProfile ℓ δ c (ℓ * δ) U) (planePoint t x) =
      scaledProfile ℓ δ c (ℓ ^ 4 * δ) Ff (planePoint t x) := by
  rw [rescaled_angularResidual hF B U ℓ δ c hδ]
  have haxis : ((physicalSample ℓ δ c x) 0) ^ 2 + ((physicalSample ℓ δ c x) 1) ^ 2 ≠ 0 := by
    simpa only [physicalSample, pack_zero, pack_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using
      pow_ne_zero 2 (mul_ne_zero hℓ hx)
  have ha := angularResidual_eq_force hB hF hU hP Bf Ff Uf _ _ haxis heq
  rw [profilePoint_physicalSample] at ha
  rw [ha]
  rfl

/-- The normalized circulation, with its genuine zero axis value. -/
def circulation (F : Profile) (p : ℝ × Plane) : ℝ := p.2.1 ^ 2 * F (planePoint p.1 p.2)

theorem circulation_axis (F : Profile) (t z : ℝ) : circulation F (t, (0, z)) = 0 := by
  simp [circulation]

/-- The normalized plane circulation is precisely `delta` times the
original Cartesian angular momentum at the constructed physical point. -/
theorem rescaled_circulation_eq_original (B F U : Profile) (ℓ δ c t : ℝ) (x : Plane) :
    circulation (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F) (t, x) =
      δ * ((physicalSample ℓ δ c x) 0 *
        (velocity B F U (ℓ ^ 2 * t, physicalSample ℓ δ c x)) 1 -
      (physicalSample ℓ δ c x) 1 *
        (velocity B F U (ℓ ^ 2 * t, physicalSample ℓ δ c x)) 0) := by
  simp only [velocity, pack_one, pack_zero, componentX, componentY, lift,
    profilePoint_physicalSample]
  simp [physicalSample, circulation, scaledProfile]
  ring

theorem circulation_smooth {F : Profile} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (circulation F) :=
  (contDiff_snd.fst.pow 2).mul (planeLift_smooth hF)

/-- The time derivative of the actual circulation, including its radial weight. -/
theorem deriv_circulation {F : Profile} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : Plane) :
    deriv (fun a => circulation F (a, x)) t = x.1 ^ 2 * partialT F (planePoint t x) := by
  have hd : DifferentiableAt ℝ (fun a => planeLift F a x) t :=
    ((planeLift_smooth hF).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
  change deriv (fun a => x.1 ^ 2 * planeLift F a x) t = _
  rw [deriv_const_mul _ hd, deriv_planeLift hF]

/-- The complete spatial derivative of the actual circulation. -/
theorem fderiv_circulation {F : Profile} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x v : Plane) :
    fderiv ℝ (fun y => circulation F (t, y)) x v =
      2 * x.1 * v.1 * planeLift F t x + x.1 ^ 2 *
        (x.1 * v.1 * planeLift (partialS F) t x + v.2 * planeLift (partialZ F) t x) := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).mul
    ((planeLift_slice_smooth hF t).differentiable (by simp) x).hasFDerivAt
  have he := congrArg (fun L => L v) h.fderiv
  change fderiv ℝ (fun y => circulation F (t, y)) x v = _ at he
  rw [he]
  simp [fderiv_planeLift hF, planeLift, smul_eq_mul]
  ring

theorem radial_second_circulation {F : Profile} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => circulation F (t, z)) y (1, 0)) x (1, 0) =
      2 * planeLift F t x + 5 * x.1 ^ 2 * planeLift (partialS F) t x +
        x.1 ^ 4 * planeLift (partialS (partialS F)) t x := by
  have hsF : ContDiff ℝ ∞ (partialS F) := directional_smooth hF (0, (1, 0))
  have he : (fun y => fderiv ℝ (fun z => circulation F (t, z)) y (1, 0)) =
      fun y => 2 * y.1 * planeLift F t y + y.1 ^ 3 * planeLift (partialS F) t y := by
    funext y
    rw [fderiv_circulation hF]
    dsimp
    ring
  rw [he]
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul 2).mul
      ((planeLift_slice_smooth hF t).differentiable (by simp) x).hasFDerivAt).add
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 3).mul
      ((planeLift_slice_smooth hsF t).differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (((fun y : Plane => 2 * y.1) * planeLift F t) +
    ((fun y : Plane => y.1 ^ 3) * planeLift (partialS F) t)) x (1, 0) = _
  rw [h.fderiv]
  simp [fderiv_planeLift hF, fderiv_planeLift hsF, planeLift, smul_eq_mul]
  ring

theorem axial_second_circulation {F : Profile} (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => circulation F (t, z)) y (0, 1)) x (0, 1) =
      x.1 ^ 2 * planeLift (partialZ (partialZ F)) t x := by
  have hzF : ContDiff ℝ ∞ (partialZ F) := directional_smooth hF (0, (0, 1))
  have he : (fun y => fderiv ℝ (fun z => circulation F (t, z)) y (0, 1)) =
      fun y => y.1 ^ 2 * planeLift (partialZ F) t y := by
    funext y
    rw [fderiv_circulation hF]
    simp
  rw [he]
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).mul
    ((planeLift_slice_smooth hzF t).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ ((fun y : Plane => y.1 ^ 2) * planeLift (partialZ F) t) x (0, 1) = _
  rw [h.fderiv]
  simp [fderiv_planeLift hzF, planeLift, smul_eq_mul]

/-- The actual radial transport velocity is `-R B`. -/
def radialVelocity (B : Profile) (p : ℝ × Plane) : ℝ := -p.2.1 * B (planePoint p.1 p.2)

def axialVelocity (U : Profile) (p : ℝ × Plane) : ℝ := U (planePoint p.1 p.2)

/-- The finite-radius circulation operator. At the axis its value is
not used by comparison; the actual circulation has a separate zero trace. -/
def operator (δ : ℝ) (V W J : ℝ × Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  deriv (fun a => J (a, x)) t +
    (V (t, x) + 1 / x.1) * fderiv ℝ (fun y => J (t, y)) x (1, 0) +
    W (t, x) * fderiv ℝ (fun y => J (t, y)) x (0, 1) -
    fderiv ℝ (fun y => fderiv ℝ (fun z => J (t, z)) y (1, 0)) x (1, 0) -
    δ ^ 2 * fderiv ℝ (fun y => fderiv ℝ (fun z => J (t, z)) y (0, 1)) x (0, 1)

/-- The finite circulation operator is identified with the same actual
angular residual, rather than an independently supplied scalar equation. -/
theorem operator_circulation {F : Profile} (hF : ContDiff ℝ ∞ F)
    (δ : ℝ) (B U : Profile) (t : ℝ) (x : Plane) (hx : x.1 ≠ 0) :
    operator δ (radialVelocity B) (axialVelocity U) (circulation F) t x =
      x.1 ^ 2 * angularResidual δ B F U (planePoint t x) := by
  unfold operator
  rw [deriv_circulation hF, fderiv_circulation hF, fderiv_circulation hF,
    radial_second_circulation hF, axial_second_circulation hF]
  dsimp [radialVelocity, axialVelocity, angularResidual, planeLift, planePoint]
  field_simp
  ring

/-- The literal sampled Cartesian equation supplies the actual torque
in the finite-radius circulation equation. -/
theorem operator_rescaled_circulation_eq_force {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (Bf Ff Uf : Profile) (ℓ δ c : ℝ) (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0)
    (t : ℝ) (x : Plane) (hx : x.1 ≠ 0)
    (heq : navierStokesResidual (velocity B F U) (pressure P)
      (ℓ ^ 2 * t) (physicalSample ℓ δ c x) =
        velocity Bf Ff Uf (ℓ ^ 2 * t, physicalSample ℓ δ c x)) :
    operator δ (radialVelocity (scaledProfile ℓ δ c (ℓ ^ 2) B))
      (axialVelocity (scaledProfile ℓ δ c (ℓ * δ) U))
      (circulation (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F)) t x =
        x.1 ^ 2 * scaledProfile ℓ δ c (ℓ ^ 4 * δ) Ff (planePoint t x) := by
  rw [operator_circulation (CIVLiftedWeakEquation.scaledProfile_smooth hF _ _ _ _) δ _ _ t x hx,
    rescaled_angularResidual_eq_force hB hF hU hP Bf Ff Uf ℓ δ c hℓ hδ t x hx heq]

/-- An amplitude bound on the actual Cartesian force bounds its
circulation source. The angular profile itself may be large near the
axis; no division by the radius and no force derivative bound is used. -/
theorem rescaled_torque_bound (Bf Ff Uf : Profile) {ℓ δ c M : ℝ}
    (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) (t : ℝ) (x : Plane) (hx : 0 ≤ x.1)
    (hf : ‖velocity Bf Ff Uf (ℓ ^ 2 * t, physicalSample ℓ δ c x)‖ ≤ M) :
    |x.1 ^ 2 * scaledProfile ℓ δ c (ℓ ^ 4 * δ) Ff (planePoint t x)| ≤
      δ * (ℓ ^ 3 * M) * x.1 := by
  have hy : |(velocity Bf Ff Uf (ℓ ^ 2 * t, physicalSample ℓ δ c x)) 1| ≤ M := by
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (velocity Bf Ff Uf (ℓ ^ 2 * t, physicalSample ℓ δ c x)) 1).trans hf
  simp only [velocity, pack_one, componentY, lift] at hy
  rw [profilePoint_physicalSample] at hy
  simp only [physicalSample, pack_zero, pack_one, zero_mul, sub_zero, abs_mul,
    abs_of_nonneg hℓ, abs_of_nonneg hx] at hy
  have hh := mul_le_mul_of_nonneg_left hy (mul_nonneg (mul_nonneg hδ (pow_nonneg hℓ 3)) hx)
  dsimp only [scaledProfile]
  rw [abs_mul, abs_pow, abs_of_nonneg hx, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg hℓ, abs_of_nonneg hδ]
  convert hh using 1 <;> first | rfl | ring

end Mettapedia.FluidDynamics.NavierStokes.CIVCirculation
