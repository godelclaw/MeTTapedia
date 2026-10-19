import MettapediaNS.CIVActualMeridianMomentum

/-!
# The genuine meridional curl in smooth signed-radius coefficients

Writing the radial velocity as `r C` and swirl as `r A` removes
singular quotients from the two momentum components. The relation
`partial_r W = r (partial_z C - Q)` fixes the actual potential
vorticity. Differentiating these same smooth functions gives the
weighted scalar equation, including its divergence defect. No PDE
for Q is an input, and pressure cancels by Schwarz's theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawMeridionalCurl

open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVPartialDiffusion CIVComponentRescaling
open scoped ContDiff

attribute [local fun_prop] directional_smooth

private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

private theorem d_add {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ProfilePoint) : directional v (fun q => f q + g q) =
      fun p => directional v f p + directional v g p := by
  funext p
  unfold directional
  rw [fderiv_fun_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private theorem d_sub {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ProfilePoint) : directional v (fun q => f q - g q) =
      fun p => directional v f p - directional v g p := by
  funext p
  unfold directional
  rw [fderiv_fun_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private theorem d_mul {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ProfilePoint) : directional v (fun q => f q * g q) =
      fun p => directional v f p * g p + f p * directional v g p := by
  funext p
  unfold directional
  rw [fderiv_fun_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem d_radial (v : ProfilePoint) :
    directional v (fun q : ProfilePoint => q.2.1) = fun _ => v.2.1 := by
  funext p
  have h : HasFDerivAt (fun q : ProfilePoint => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  exact congrArg (fun L => L v) h.fderiv

private theorem d_const (c : ℝ) (v : ProfilePoint) :
    directional v (fun _ : ProfilePoint => c) = fun _ => 0 := by
  funext p
  simp [directional]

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

theorem radial_product_derivative {f : Profile} (hf : ContDiff ℝ ∞ f) (v : ProfilePoint) :
    directional v (fun q => q.2.1 * f q) =
      fun q => v.2.1 * f q + q.2.1 * directional v f q := by
  rw [d_mul (by fun_prop) hf v, d_radial]

theorem radial_product_second {f : Profile} (hf : ContDiff ℝ ∞ f) (v : ProfilePoint) :
    directional v (directional v (fun q => q.2.1 * f q)) =
      fun q => 2 * v.2.1 * directional v f q + q.2.1 * directional v (directional v f) q := by
  change ProfilePoint → ℝ at f
  rw [radial_product_derivative hf v,
    d_add (contDiff_const.mul hf) (by fun_prop), directional_const_mul hf,
    radial_product_derivative (directional_smooth hf v)]
  funext p
  ring

/-- The smooth radial momentum component, with velocity r C and swirl r A. -/
def radialMomentum (C A W P : Profile) : Profile := fun p =>
  p.2.1 * (directional dt C p + C p ^ 2 + p.2.1 * C p * directional dr C p +
    W p * directional dz C p - A p ^ 2 - directional dr (directional dr C) p -
    directional dz (directional dz C) p) -
      3 * directional dr C p + directional dr P p

/-- The smooth axial component retains its actual potential vorticity
in the radial curvature term. -/
def axialMomentum (C W Q P : Profile) : Profile := fun p =>
  directional dt W p + p.2.1 * C p * directional dr W p + W p * directional dz W p -
    directional dr (directional dr W) p - directional dz C p + Q p -
    directional dz (directional dz W) p + directional dz P p

def coefficientDivergence (C W : Profile) : Profile := fun p =>
  2 * C p + p.2.1 * directional dr C p + directional dz W p

theorem radialMomentum_smooth {C A W P : Profile}
    (hC : ContDiff ℝ ∞ C) (hA : ContDiff ℝ ∞ A) (hW : ContDiff ℝ ∞ W)
    (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (radialMomentum C A W P) := by
  change ProfilePoint → ℝ at C A W P
  unfold radialMomentum
  fun_prop

theorem axialMomentum_smooth {C W Q P : Profile}
    (hC : ContDiff ℝ ∞ C) (hW : ContDiff ℝ ∞ W) (hQ : ContDiff ℝ ∞ Q)
    (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (axialMomentum C W Q P) := by
  change ProfilePoint → ℝ at C W Q P
  unfold axialMomentum
  fun_prop

/-- Multiplication by radius keeps the radial curvature diffusion
without a singular quotient at the axis. -/
def weightedResidual (C A W Q : Profile) : Profile := fun p =>
  p.2.1 * (directional dt Q p + p.2.1 * C p * directional dr Q p +
    W p * directional dz Q p - directional dr (directional dr Q) p -
    directional dz (directional dz Q) p - directional dz (fun q => A q ^ 2) p +
    Q p * coefficientDivergence C W p) - 3 * directional dr Q p

/-- Differentiating actual smooth coefficients gives the scalar curl
identity. The sole reconstruction hypothesis fixes Q from this W and C. -/
theorem curl_momentum {C A W Q P : Profile}
    (hC : ContDiff ℝ ∞ C) (hA : ContDiff ℝ ∞ A) (hW : ContDiff ℝ ∞ W)
    (hQ : ContDiff ℝ ∞ Q) (hP : ContDiff ℝ ∞ P)
    (hrel : directional dr W = fun p => p.2.1 * (directional dz C p - Q p))
    (p : ProfilePoint) :
    directional dz (radialMomentum C A W P) p - directional dr (axialMomentum C W Q P) p =
      weightedResidual C A W Q p := by
  change ProfilePoint → ℝ at C A W Q P
  have hTRW : directional dr (directional dt W) = directional dt (directional dr W) :=
    d_comm hW dr dt
  have hZRW : directional dr (directional dz W) = directional dz (directional dr W) :=
    d_comm hW dr dz
  have hZZRW : directional dr (directional dz (directional dz W)) =
      directional dz (directional dz (directional dr W)) := by
    calc
      _ = directional dz (directional dr (directional dz W)) :=
        d_comm (directional_smooth hW dz) dr dz
      _ = _ := congrArg (directional dz) hZRW
  have hZTC : directional dz (directional dt C) = directional dt (directional dz C) :=
    d_comm hC dz dt
  have hZRC : directional dz (directional dr C) = directional dr (directional dz C) :=
    d_comm hC dz dr
  have hZRRC : directional dz (directional dr (directional dr C)) =
      directional dr (directional dr (directional dz C)) := by
    calc
      _ = directional dr (directional dz (directional dr C)) :=
        d_comm (directional_smooth hC dr) dz dr
      _ = _ := congrArg (directional dr) hZRC
  have hZRP : directional dz (directional dr P) = directional dr (directional dz P) :=
    d_comm hP dz dr
  unfold radialMomentum axialMomentum weightedResidual coefficientDivergence
  simp only [pow_two]
  simp (disch := first | assumption | fun_prop) only [d_add, d_sub, d_mul, d_radial, d_const]
  simp only [hTRW, hZRW, hZZRW, hZTC, hZRC, hZRRC, hZRP, hrel]
  simp (disch := first | assumption | fun_prop) only [d_add, d_sub, d_mul, d_radial, d_const]
  simp only [spaceDirection, dr, dz, dt, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, zero_mul, one_mul, add_zero, zero_add]
  ring

end Mettapedia.FluidDynamics.NavierStokes.CIVRawMeridionalCurl
