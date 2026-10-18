import NavierStokes.LocalAxisymmetricResidual
import MettapediaNS.CIVPartialDiffusion

/-!
# The potential-vorticity equation from the Cartesian residual

We use the smooth axisymmetric profiles and actual Cartesian residual
already identified by `NavierStokes.AxisymmetricResidual`. Its coordinates
are `(t,s,z)`, with `s = r²/2`, and its velocity is `(-r B,r F,U)` in the
cylindrical frame. Thus the potential vorticity is `Q = -∂z B - ∂s U`.

Taking the meridional curl cancels pressure. The identity retains the
divergence defect before specializing to incompressible flow. This is the
equation used in Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Section 3.
All derivatives below are Fréchet derivatives, not formal jet variables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAxisymmetricVorticity

open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint partialS partialZ profilePoint)
open _root_.NavierStokes.AxisymmetricResidual
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.SpatialCurl
open CIVPartialDiffusion
open scoped ContDiff Topology

attribute [local fun_prop] directional_smooth

private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev ds : ProfilePoint := (0, (1, 0))
private abbrev dz : ProfilePoint := (0, (0, 1))

private theorem partialS_eq (f : Profile) : partialS f = directional ds f := rfl
private theorem partialZ_eq (f : Profile) : partialZ f = directional dz f := rfl
private theorem partialT_eq (f : Profile) : partialT f = directional dt f := rfl

@[fun_prop] private theorem smooth_s {f : Profile} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialS f) := directional_smooth hf ds

@[fun_prop] private theorem smooth_z {f : Profile} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialZ f) := directional_smooth hf dz

@[fun_prop] private theorem smooth_t {f : Profile} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialT f) := directional_smooth hf dt

private theorem d_add {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ProfilePoint) : directional v (fun y => f y + g y) =
      fun p => directional v f p + directional v g p := by
  funext p
  unfold directional
  rw [fderiv_fun_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private theorem d_sub {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ProfilePoint) : directional v (fun y => f y - g y) =
      fun p => directional v f p - directional v g p := by
  funext p
  unfold directional
  rw [fderiv_fun_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private theorem d_mul {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ProfilePoint) : directional v (fun y => f y * g y) =
      fun p => directional v f p * g p + f p * directional v g p := by
  funext p
  unfold directional
  rw [fderiv_fun_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  simp [smul_eq_mul]
  ring

private theorem d_neg {f : Profile} (v : ProfilePoint) :
    directional v (fun y => -f y) = fun p => -directional v f p := by
  funext p
  simp [directional, fderiv_fun_neg]

private theorem d_const (c : ℝ) (v : ProfilePoint) :
    directional v (fun _ => c) = fun _ => 0 := by funext p; simp [directional]

private theorem d_radial (v : ProfilePoint) :
    directional v (fun y : ProfilePoint => y.2.1) = fun _ => v.2.1 := by
  funext p
  have h : HasFDerivAt (fun y : ProfilePoint => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  exact congrArg (fun L => L v) h.fderiv

private theorem d_comm {f : Profile} (hf : ContDiff ℝ ∞ f) (v w : ProfilePoint) :
    directional v (directional w f) = directional w (directional v f) := by
  funext p
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
  have hv := hd.clm_apply (hasFDerivAt_const v p)
  have hw := hd.clm_apply (hasFDerivAt_const w p)
  change fderiv ℝ (fun y => fderiv ℝ f y w) p v =
    fderiv ℝ (fun y => fderiv ℝ f y v) p w
  rw [hw.fderiv, hv.fderiv]
  simpa using ((hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)).eq v w

/-- Potential vorticity for the existing physical velocity convention. -/
def potentialVorticity (B U : Profile) : Profile := fun p => -partialZ B p - partialS U p

/-- The actual incompressibility defect in profile coordinates. -/
def profileDivergence (B U : Profile) : Profile :=
  fun p => partialZ U p - 2 * B p - 2 * p.2.1 * partialS B p

/-- The smooth profile is the azimuthal Cartesian curl divided by radius
away from the axis. The weighted identity remains valid on the axis and
does not assign a value to a singular quotient there. -/
theorem weighted_curl_velocity {B F U : Profile} {t : ℝ} {x : Space}
    (hB : DifferentiableAt ℝ B (profilePoint t x))
    (hF : DifferentiableAt ℝ F (profilePoint t x))
    (hU : DifferentiableAt ℝ U (profilePoint t x)) :
    x 0 * spatialCurl (velocity B F U) (t, x) 1 -
      x 1 * spatialCurl (velocity B F U) (t, x) 0 =
      ((x 0) ^ 2 + (x 1) ^ 2) * potentialVorticity B U (profilePoint t x) := by
  unfold spatialCurl curl
  rw [(_root_.NavierStokes.LocalAxisymmetricResidual.hasFDerivAt_velocity hB hF hU).fderiv]
  simp [velocityJacobian, packDerivative_apply,
    _root_.NavierStokes.AxisymmetricFields.profileDerivative_apply,
    _root_.NavierStokes.AxisymmetricFields.projection,
    lift,
    coordinateVector, potentialVorticity]
  ring

/-- The profile defect is the divergence of the actual Cartesian field. -/
theorem divergence_eq_profile {B F U : Profile} {t : ℝ} {x : Space}
    (hB : DifferentiableAt ℝ B (profilePoint t x))
    (hF : DifferentiableAt ℝ F (profilePoint t x))
    (hU : DifferentiableAt ℝ U (profilePoint t x)) :
    spatialDivergence (velocity B F U) t x = profileDivergence B U (profilePoint t x) :=
  _root_.NavierStokes.LocalAxisymmetricResidual.divergence_velocity hB hF hU

/-- The potential-vorticity left side at viscosity one. The source
`∂z(F²)` is retained, with `F = uθ/r`. -/
def potentialResidual (B F U : Profile) : Profile := fun p =>
  partialT (potentialVorticity B U) p -
    2 * p.2.1 * B p * partialS (potentialVorticity B U) p +
    U p * partialZ (potentialVorticity B U) p -
    laplaceWeighted (potentialVorticity B U) p - partialZ (fun y => (F y) ^ 2) p

/-- The curl of the meridional momentum residual. Pressure cancels by
Schwarz's theorem; incompressibility has not yet been imposed. -/
theorem meridional_residual_identity {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) (p : ProfilePoint) :
    partialZ (residualRadial B F U P) p - partialS (residualAxial B U P) p =
      potentialResidual B F U p + potentialVorticity B U p * profileDivergence B U p := by
  change ProfilePoint → ℝ at B F U P
  have hZT : partialZ (partialT B) = partialT (partialZ B) := d_comm hB dz dt
  have hST : partialS (partialT U) = partialT (partialS U) := d_comm hU ds dt
  have hZS : partialZ (partialS P) = partialS (partialZ P) := d_comm hP dz ds
  have hZSB : partialZ (partialS B) = partialS (partialZ B) := d_comm hB dz ds
  have hZSU : partialZ (partialS U) = partialS (partialZ U) := d_comm hU dz ds
  have hZSZU : partialZ (partialS (partialZ U)) = partialS (partialZ (partialZ U)) :=
    d_comm (smooth_z hU) dz ds
  have hZSS : partialZ (partialS (partialS B)) = partialS (partialS (partialZ B)) := by
    calc
      _ = partialS (partialZ (partialS B)) := d_comm (smooth_s hB) dz ds
      _ = _ := congrArg partialS hZSB
  have hR : residualRadial B F U P = fun y => -partialT B y +
      (B y ^ 2 - F y ^ 2 + 2 * y.2.1 * B y * partialS B y - U y * partialZ B y) +
      (2 * y.2.1 * partialS (partialS B) y + 4 * partialS B y + partialZ (partialZ B) y) +
      partialS P y := rfl
  have hA : residualAxial B U P = fun y => partialT U y +
      (-2 * y.2.1 * B y * partialS U y + U y * partialZ U y) -
      (2 * y.2.1 * partialS (partialS U) y + 2 * partialS U y + partialZ (partialZ U) y) +
      partialZ P y := rfl
  have hQ : potentialVorticity B U = fun y => -partialZ B y - partialS U y := rfl
  rw [hR, hA]
  unfold potentialResidual profileDivergence laplaceWeighted
  rw [hQ]
  simp only [partialS_eq, partialZ_eq, partialT_eq, pow_two] at *
  simp (disch := first | assumption | fun_prop) only [d_add, d_sub, d_mul, d_neg, d_const, d_radial]
  simp only [hZT, hST, hZS, hZSB, hZSU, hZSZU, hZSS]
  ring

private theorem smooth_residual_radial {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (residualRadial B F U P) := by
  change ProfilePoint → ℝ at B F U P
  unfold residualRadial advectionRadial laplaceWeighted
  fun_prop

private theorem smooth_residual_angular {B F U : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (residualAngular B F U) := by
  change ProfilePoint → ℝ at B F U
  unfold residualAngular advectionAngular laplaceWeighted
  fun_prop

private theorem smooth_residual_axial {B U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (residualAxial B U P) := by
  change ProfilePoint → ℝ at B U P
  unfold residualAxial advectionAxial laplaceScalar
  fun_prop

private theorem momentum_residual_eq_velocity {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) :
    (fun w => navierStokesResidual (velocity B F U) (pressure P) w.1 w.2) =
      velocity (fun p => -residualRadial B F U P p)
        (fun p => -residualAngular B F U p) (residualAxial B U P) := by
  funext w
  rw [_root_.NavierStokes.LocalAxisymmetricResidual.navierStokesResidual_velocity
    (hB.contDiffAt.of_le (by simp)) (hF.contDiffAt.of_le (by simp))
    (hU.contDiffAt.of_le (by simp)) (hP.differentiable (by simp) _)]
  simp only [velocity, componentX, componentY, lift]
  congr 1 <;> ring

/-- Taking the actual Cartesian curl of the momentum residual gives
the potential-vorticity equation, with its incompressibility defect.
The weighted identity has no singular quotient at the axis. -/
theorem weighted_curl_momentum_residual {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) (t : ℝ) (x : Space) :
    x 0 * spatialCurl
        (fun w => navierStokesResidual (velocity B F U) (pressure P) w.1 w.2) (t, x) 1 -
      x 1 * spatialCurl
        (fun w => navierStokesResidual (velocity B F U) (pressure P) w.1 w.2) (t, x) 0 =
      ((x 0) ^ 2 + (x 1) ^ 2) *
        (potentialResidual B F U (profilePoint t x) +
          potentialVorticity B U (profilePoint t x) * profileDivergence B U (profilePoint t x)) := by
  rw [momentum_residual_eq_velocity hB hF hU hP]
  rw [weighted_curl_velocity
    ((smooth_residual_radial hB hF hU hP).neg.differentiable (by simp) _)
    ((smooth_residual_angular hB hF hU).neg.differentiable (by simp) _)
    ((smooth_residual_axial hB hU hP).differentiable (by simp) _)]
  have hneg : partialZ (fun p => -residualRadial B F U P p) =
      fun p => -partialZ (residualRadial B F U P) p := d_neg dz
  simp only [potentialVorticity, hneg, neg_neg]
  rw [meridional_residual_identity hB hF hU hP]
  rfl

/-- At an incompressible point away from the axis, the scalar residual
is the azimuthal curl of the actual force divided by radius. The force
is identified through the Cartesian NS equation on a spatial neighborhood. -/
theorem potential_residual_eq_force_curl {B F U P : Profile} {f : VelocityField}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) (t : ℝ) (x : Space)
    (haxis : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0)
    (hdiv : spatialDivergence (velocity B F U) t x = 0)
    (hforce : (fun y => navierStokesResidual (velocity B F U) (pressure P) t y)
      =ᶠ[𝓝 x] (fun y => f (t, y))) :
    potentialResidual B F U (profilePoint t x) =
      (x 0 * spatialCurl f (t, x) 1 - x 1 * spatialCurl f (t, x) 0) /
        ((x 0) ^ 2 + (x 1) ^ 2) := by
  have hd : profileDivergence B U (profilePoint t x) = 0 := by
    rw [← divergence_eq_profile (hB.differentiable (by simp) _)
      (hF.differentiable (by simp) _) (hU.differentiable (by simp) _)]
    exact hdiv
  have h := weighted_curl_momentum_residual hB hF hU hP t x
  have hc : spatialCurl
      (fun w => navierStokesResidual (velocity B F U) (pressure P) w.1 w.2) (t, x) =
        spatialCurl f (t, x) := by
    unfold spatialCurl curl
    rw [hforce.fderiv_eq]
  rw [hc, hd, mul_zero, add_zero] at h
  exact (eq_div_iff haxis).2 (by simpa only [mul_comm] using h.symm)

/-- For the actual unforced momentum equation and actual incompressibility,
the potential-vorticity equation has precisely the swirl source already
included in `potentialResidual`. No independent scalar PDE is assumed. -/
theorem potential_residual_unforced {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) (t : ℝ) (x : Space)
    (haxis : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0)
    (hdiv : spatialDivergence (velocity B F U) t x = 0)
    (heq : ∀ y, navierStokesResidual (velocity B F U) (pressure P) t y = 0) :
    potentialResidual B F U (profilePoint t x) = 0 := by
  have h := potential_residual_eq_force_curl (f := fun _ => 0)
    hB hF hU hP t x haxis hdiv (Filter.Eventually.of_forall heq)
  simpa [spatialCurl, curl] using h

/-- The equation extends to the axis through the smooth profile. The
momentum equation and incompressibility are assumed on the actual spatial
slice; the scalar equation on nonnegative radial energy is derived. -/
theorem potential_residual_unforced_nonneg {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P) (t s z : ℝ) (hs : 0 ≤ s)
    (hdiv : ∀ x, spatialDivergence (velocity B F U) t x = 0)
    (heq : ∀ x, navierStokesResidual (velocity B F U) (pressure P) t x = 0) :
    potentialResidual B F U (t, (s, z)) = 0 := by
  change ProfilePoint → ℝ at B F U P
  have hR : ContDiff ℝ ∞ (potentialResidual B F U) := by
    unfold potentialResidual laplaceWeighted potentialVorticity
    fun_prop
  have hc : Continuous (fun a : ℝ => potentialResidual B F U (t, (a, z))) :=
    hR.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hz : Set.EqOn (fun a : ℝ => potentialResidual B F U (t, (a, z)))
      (fun _ => 0) (Set.Ioi 0) := by
    intro a ha
    have ha2 : 0 < 2 * a := mul_pos (by norm_num) ha
    let x := pack (Real.sqrt (2 * a)) 0 z
    have hx : (x 0) ^ 2 + (x 1) ^ 2 = 2 * a := by
      simp only [x, pack_zero, pack_one]
      rw [Real.sq_sqrt ha2.le]
      ring
    have hp : profilePoint t x = (t, (a, z)) := by
      change (t, (((x 0) ^ 2 + (x 1) ^ 2) / 2, x 2)) = (t, (a, z))
      rw [hx]
      simp [x]
    change potentialResidual B F U (t, (a, z)) = 0
    rw [← hp]
    exact potential_residual_unforced hB hF hU hP t x
      (by rw [hx]; exact ne_of_gt ha2) (hdiv x) heq
  exact hz.closure hc continuous_const
    (by simpa only [closure_Ioi, Set.mem_Ici] using hs)

end Mettapedia.FluidDynamics.NavierStokes.CIVAxisymmetricVorticity
