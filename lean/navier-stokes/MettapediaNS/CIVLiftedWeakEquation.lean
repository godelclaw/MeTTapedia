import MettapediaNS.CIVPotentialLift
import MettapediaNS.CIVWeakTimeEquation

/-!
# The weak equation of the actual anisotropic potential-vorticity lift

The smooth lifted equation from CIV, arXiv:2609.20803v2, Section 4, is
tested against arbitrary compact smooth functions. Radial diffusion, the
reduced axial diffusion, the quadratic swirl source and the lifted drift
divergence are retained before taking any limit. The final consumer starts
from the original Cartesian unforced momentum and divergence equations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLiftedWeakEquation

open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint partialS partialZ)
open _root_.NavierStokes.AxisymmetricResidual hiding lift
open _root_.NavierStokes.ProblemStatement
open CIVAxisymmetricVorticity CIVPotentialRescaling CIVPotentialLift
open CIVPartialDiffusion CIVTransportCommutator CIVWeakTimeEquation
open MeasureTheory Set Function
open scoped ContDiff Topology

attribute [local fun_prop] directional_smooth

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem compact_ibp {φ f : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) (v : E) :
    (∫ x, f x * directional v φ x ∂μ) =
      -(∫ x, φ x * directional v f x ∂μ) := by
  have h1 : Integrable (fun x => fderiv ℝ f x v * φ x) μ :=
    ((directional_smooth hf v).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have h2 : Integrable (fun x => f x * fderiv ℝ φ x v) μ :=
    (hf.continuous.mul (directional_smooth hφ v).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  have h3 : Integrable (fun x => f x * φ x) μ :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun _ _ => hf.differentiable (by simp) |>.differentiableAt)
    (fun _ _ => hφ.differentiable (by simp) |>.differentiableAt)
  simpa only [directional, mul_comm] using h

private theorem compact_second_ibp {φ f : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) (v : E) :
    (∫ x, f x * directional v (directional v φ) x ∂μ) =
      ∫ x, φ x * directional v (directional v f) x ∂μ := by
  rw [compact_ibp (directional_smooth hφ v) (hc.fderiv_apply ℝ v) hf]
  have h := compact_ibp (μ := μ) hφ hc (directional_smooth hf v) v
  simp only [mul_comm] at h
  rw [h, neg_neg]

private theorem compact_laplacian_ibp {φ f : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) {n : ℕ} (V : Fin n → E) :
    (∫ x, f x * partialLaplacian V φ x ∂μ) =
      ∫ x, φ x * partialLaplacian V f x ∂μ := by
  have hi (j : Fin n) : Integrable
      (fun x => f x * directional (V j) (directional (V j) φ) x) μ :=
    (hf.continuous.mul (directional_smooth (directional_smooth hφ _) _).continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _).mul_left
  have hj (j : Fin n) : Integrable
      (fun x => φ x * directional (V j) (directional (V j) f) x) μ :=
    (hφ.continuous.mul (directional_smooth (directional_smooth hf _) _).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  simp only [partialLaplacian, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hi j), integral_finsetSum _ (fun j _ => hj j)]
  congr 1
  funext j
  exact compact_second_ibp hφ hc hf (V j)

omit [FiniteDimensional ℝ E] in
private theorem compact_transport_ibp {φ f d : E → ℝ} {B : E → E}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) (hB : Continuous B) (hd : Continuous d)
    (hdiv : HasWeakDivergence B d μ) :
    (∫ x, f x * (fderiv ℝ φ x (B x) + d x * φ x) ∂μ) =
      -(∫ x, φ x * fderiv ℝ f x (B x) ∂μ) := by
  have hi : Integrable (fun x => f x * (fderiv ℝ φ x (B x) + d x * φ x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hf.continuous.mul
        (((hφ.continuous_fderiv (by simp)).clm_apply hB).add (hd.mul hφ.continuous))
    · apply HasCompactSupport.mul_left
      exact ((hc.fderiv ℝ).mono
        (fun x => mt fun hx : fderiv ℝ φ x = 0 => by simp [hx])).add hc.mul_left
  have hj : Integrable (fun x => φ x * fderiv ℝ f x (B x)) μ :=
    (hφ.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply hB)).integrable_of_hasCompactSupport
      hc.mul_right
  have h := hdiv (φ * f) ((hφ.mul hf).of_le (by simp)) hc.mul_right
  have he (x : E) : fderiv ℝ (φ * f) x (B x) + (φ * f) x * d x =
      f x * (fderiv ℝ φ x (B x) + d x * φ x) + φ x * fderiv ℝ f x (B x) := by
    rw [fderiv_mul (hφ.differentiable (by simp) x) (hf.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  simp_rw [he] at h
  rw [integral_add hi hj] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem adjoint_identity {φ q H d : E → ℝ} {B : E → E}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hq : ContDiff ℝ ∞ q) (hH : ContDiff ℝ ∞ H)
    (hB : Continuous B) (hd : Continuous d) (hdiv : HasWeakDivergence B d μ)
    {n : ℕ} (V : Fin n → E) (vT vZ : E) (δ : ℝ) :
    (∫ x, q x * (directional vT φ x + fderiv ℝ φ x (B x) + d x * φ x +
        partialLaplacian V φ x + δ ^ 2 * directional vZ (directional vZ φ) x) -
      H x * directional vZ φ x ∂μ) =
    -(∫ x, φ x * (directional vT q x + fderiv ℝ q x (B x) -
        partialLaplacian V q x - δ ^ 2 * directional vZ (directional vZ q) x -
        directional vZ H x) ∂μ) := by
  have hweight {f a : E → ℝ} (hf : Continuous f) (ha : Continuous a)
      (hac : HasCompactSupport a) : Integrable (fun x => f x * a x) μ :=
    (hf.mul ha).integrable_of_hasCompactSupport hac.mul_left
  have hweight' {f : E → ℝ} (hf : Continuous f) : Integrable (fun x => φ x * f x) μ :=
    (hφ.continuous.mul hf).integrable_of_hasCompactSupport hc.mul_right
  have hφlap := (partialLaplacian_smooth hφ V).continuous
  have hqlap := (partialLaplacian_smooth hq V).continuous
  have hclap := partialLaplacian_compact hc V
  have htrc : HasCompactSupport (fun x => fderiv ℝ φ x (B x) + d x * φ x) :=
    ((hc.fderiv ℝ).mono
      (fun x => mt fun hx : fderiv ℝ φ x = 0 => by simp [hx])).add hc.mul_left
  have iT := hweight hq.continuous (directional_smooth hφ vT).continuous (hc.fderiv_apply ℝ vT)
  have iB := hweight hq.continuous
    (((hφ.continuous_fderiv (by simp)).clm_apply hB).add (hd.mul hφ.continuous)) htrc
  change Integrable (fun x => q x * (fderiv ℝ φ x (B x) + d x * φ x)) μ at iB
  have iL := hweight hq.continuous hφlap hclap
  have iZ := hweight hq.continuous
    (directional_smooth (directional_smooth hφ vZ) vZ).continuous
    ((hc.fderiv_apply ℝ vZ).fderiv_apply ℝ vZ)
  have iH := hweight hH.continuous (directional_smooth hφ vZ).continuous (hc.fderiv_apply ℝ vZ)
  have jT := hweight' (directional_smooth hq vT).continuous
  have jB := hweight' ((hq.continuous_fderiv (by simp)).clm_apply hB)
  have jL := hweight' hqlap
  have jZ := hweight' (directional_smooth (directional_smooth hq vZ) vZ).continuous
  have jH := hweight' (directional_smooth hH vZ).continuous
  have he (x : E) :
      q x * (directional vT φ x + fderiv ℝ φ x (B x) + d x * φ x +
        partialLaplacian V φ x + δ ^ 2 * directional vZ (directional vZ φ) x) -
        H x * directional vZ φ x =
      ((q x * directional vT φ x + q x * (fderiv ℝ φ x (B x) + d x * φ x)) +
        q x * partialLaplacian V φ x) + δ ^ 2 * (q x * directional vZ (directional vZ φ) x) -
        H x * directional vZ φ x := by ring
  simp_rw [he]
  have hi0 := integral_sub (((iT.add iB).add iL).add (iZ.const_mul (δ ^ 2))) iH
  have hi1 := integral_add ((iT.add iB).add iL) (iZ.const_mul (δ ^ 2))
  have hi2 := integral_add (iT.add iB) iL
  simp only [Pi.add_apply] at hi0 hi1 hi2
  rw [hi0, hi1, hi2, integral_add iT iB, integral_const_mul]
  rw [compact_ibp hφ hc hq, compact_transport_ibp hφ hc hq hB hd hdiv,
    compact_laplacian_ibp hφ hc hq, compact_second_ibp hφ hc hq,
    compact_ibp hφ hc hH]
  have hr (x : E) :
      φ x * (directional vT q x + fderiv ℝ q x (B x) -
        partialLaplacian V q x - δ ^ 2 * directional vZ (directional vZ q) x -
        directional vZ H x) =
      ((φ x * directional vT q x + φ x * fderiv ℝ q x (B x)) -
        φ x * partialLaplacian V q x) - δ ^ 2 * (φ x * directional vZ (directional vZ q) x) -
        φ x * directional vZ H x := by ring
  simp_rw [hr]
  have hj0 := integral_sub (((jT.add jB).sub jL).sub (jZ.const_mul (δ ^ 2))) jH
  have hj1 := integral_sub ((jT.add jB).sub jL) (jZ.const_mul (δ ^ 2))
  have hj2 := integral_sub (jT.add jB) jL
  simp only [Pi.add_apply, Pi.sub_apply] at hj0 hj1 hj2
  rw [hj0, hj1, hj2, integral_add jT jB, integral_const_mul]
  ring

/- The time direction can be suppressed without discarding any spatial
term. This identity is also used for time-dependent spatial observations. -/
theorem spatial_adjoint_identity {φ q H d : E → ℝ} {B : E → E}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hq : ContDiff ℝ ∞ q) (hH : ContDiff ℝ ∞ H)
    (hB : Continuous B) (hd : Continuous d) (hdiv : HasWeakDivergence B d μ)
    {n : ℕ} (V : Fin n → E) (vZ : E) (δ : ℝ) :
    (∫ x, q x * (fderiv ℝ φ x (B x) + d x * φ x +
        partialLaplacian V φ x + δ ^ 2 * directional vZ (directional vZ φ) x) -
      H x * directional vZ φ x ∂μ) =
    ∫ x, φ x * (-fderiv ℝ q x (B x) + partialLaplacian V q x +
      δ ^ 2 * directional vZ (directional vZ q) x + directional vZ H x) ∂μ := by
  have h := adjoint_identity hφ hc hq hH hB hd hdiv V 0 vZ δ
  simp only [directional, map_zero, zero_add] at h
  rw [← integral_neg] at h
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp [directional]
  ring

omit [FiniteDimensional ℝ E] in
private theorem adjoint_integrable {φ q H d : E → ℝ} {B : E → E}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hq : Continuous q) (hH : Continuous H) (hB : Continuous B) (hd : Continuous d)
    {n : ℕ} (V : Fin n → E) (vT vZ : E) (δ : ℝ) :
    Integrable (fun x => q x * (directional vT φ x + fderiv ℝ φ x (B x) + d x * φ x +
        partialLaplacian V φ x + δ ^ 2 * directional vZ (directional vZ φ) x) -
      H x * directional vZ φ x) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hq.mul (((((directional_smooth hφ vT).continuous.add
      ((hφ.continuous_fderiv (by simp)).clm_apply hB)).add (hd.mul hφ.continuous)).add
      (partialLaplacian_smooth hφ V).continuous).add
      ((directional_smooth (directional_smooth hφ vZ) vZ).continuous.const_mul (δ ^ 2)))).sub
      (hH.mul (directional_smooth hφ vZ).continuous)
  · have hb : HasCompactSupport (fun x => fderiv ℝ φ x (B x)) :=
      (hc.fderiv ℝ).mono (fun x => mt fun hx : fderiv ℝ φ x = 0 => by simp [hx])
    exact (((((hc.fderiv_apply ℝ vT).add hb).add hc.mul_left).add
      (partialLaplacian_compact hc V)).add
      ((hc.fderiv_apply ℝ vZ).fderiv_apply ℝ vZ).mul_left).mul_left.sub
      (hc.fderiv_apply ℝ vZ).mul_left

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual joint derivative along a spatial vector equals the slice
derivative used by the weak equation. -/
theorem space_derivative {f : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f)
    (t : ℝ) (x v : E) :
    fderiv ℝ f (t, x) (0, v) = fderiv ℝ (fun y => f (t, y)) x v := by
  have h := ((hf.differentiable one_ne_zero (t, x)).hasFDerivAt).comp x
    (hasFDerivAt_prodMk_right t x)
  exact (congrArg (fun L => L v) h.fderiv).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The joint time-direction derivative is the genuine time derivative
of the corresponding fixed-space observation. -/
theorem time_derivative {f : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f)
    (t : ℝ) (x : E) :
    fderiv ℝ f (t, x) (1, 0) = deriv (fun a => f (a, x)) t := by
  have h := ((hf.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h.deriv.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Repeated joint spatial differentiation preserves the actual slice
second derivative. -/
theorem space_second_derivative {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x v : E) :
    directional (0, v) (directional (0, v) f) (t, x) =
      directional v (directional v (fun y => f (t, y))) x := by
  rw [directional, space_derivative ((directional_smooth hf _).of_le (by simp))]
  have he : (fun y => directional (0, v) f (t, y)) =
      directional v (fun y => f (t, y)) := by
    funext y
    exact space_derivative (hf.of_le (by simp)) t y v
  rw [he]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The joint selected Laplacian is precisely the selected spatial
Laplacian on each time slice. -/
theorem space_laplacian {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (V : Fin n → E) (t : ℝ) (x : E) :
    partialLaplacian (fun j => (0, V j)) f (t, x) =
      partialLaplacian V (fun y => f (t, y)) x := by
  simp only [partialLaplacian, space_second_derivative hf]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem slice_compact {f : ℝ × E → ℝ} (hc : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun x => f (t, x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd)
  intro x hx
  exact ⟨(t, x), subset_tsupport f hx, rfl⟩

private theorem spacetime_divergence {B : ℝ → E → E} {d : ℝ → E → ℝ}
    (hB : Continuous (uncurry B)) (hd : Continuous (uncurry d))
    (hdiv : ∀ t, HasWeakDivergence (B t) (d t) μ) :
    HasWeakDivergence (fun p : ℝ × E => (0, B p.1 p.2)) (uncurry d) (volume.prod μ) := by
  intro ψ hψ hc
  have hi : Integrable (fun p : ℝ × E => fderiv ℝ ψ p (0, B p.1 p.2) + ψ p * d p.1 p.2)
      (volume.prod μ) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hψ.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const.prodMk hB)).add (hψ.continuous.mul hd)
    · exact ((hc.fderiv ℝ).mono
        (fun x => mt fun hx : fderiv ℝ ψ x = 0 => by simp [hx])).add hc.mul_right
  change (∫ p : ℝ × E, fderiv ℝ ψ p (0, B p.1 p.2) + ψ p * d p.1 p.2 ∂volume.prod μ) = 0
  rw [integral_prod _ hi]
  have he (t : ℝ) : (∫ x, fderiv ℝ ψ (t, x) (0, B t x) + ψ (t, x) * d t x ∂μ) = 0 := by
    simp_rw [space_derivative hψ]
    exact hdiv t (fun x => ψ (t, x))
      (hψ.comp (contDiff_const.prodMk contDiff_id)) (slice_compact hc t)
  simp_rw [he]
  simp

end Calculus

/-- The divergence retained in the lifted weak transport equation. -/
def liftedDivergence (B U : Profile) (t : ℝ) (y : LiftSpace) : ℝ :=
  lift (profileDivergence B U) t y - 2 * lift B t y

theorem liftedDivergence_smooth {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (uncurry (liftedDivergence B U)) := by
  have hsB : ContDiff ℝ ∞ (partialS B) := directional_smooth hB (0, (1, 0))
  have hzU : ContDiff ℝ ∞ (partialZ U) := directional_smooth hU (0, (0, 1))
  have hD : ContDiff ℝ ∞ (profileDivergence B U) :=
    (hzU.sub (contDiff_const.mul hB)).sub ((contDiff_const.mul contDiff_snd.fst).mul hsB)
  exact (lift_smooth hD).sub (contDiff_const.mul (lift_smooth hB))

/-- The weak integrand before taking an ancient limit. The source is an
axial derivative, so it falls on the test with a minus sign. -/
def weakIntegrand (δ : ℝ) (B F U Q : Profile)
    (φ : ℝ → LiftSpace → ℝ) (t : ℝ) (y : LiftSpace) : ℝ :=
  lift Q t y * (testOperator radialDirection (drift B U) (liftedDivergence B U) φ t y +
    δ ^ 2 * directional axialDirection (directional axialDirection (φ t)) y) -
    (lift F t y) ^ 2 * directional axialDirection (φ t) y

/-- Exact weak residual identity for arbitrary compact smooth tests.
No radial symmetry of the test and no equation for the scalar are assumed.
A physical force remains in the residual on the right-hand side. -/
theorem weak_residual_identity {B F U Q : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (μ : Measure LiftSpace) [μ.IsAddHaarMeasure] (δ : ℝ)
    (φ : ℝ → LiftSpace → ℝ) (hφ : ContDiff ℝ ∞ (uncurry φ))
    (hc : HasCompactSupport (uncurry φ)) :
    (∫ t, ∫ y, weakIntegrand δ B F U Q φ t y ∂μ) =
      -(∫ p : ℝ × LiftSpace,
        φ p.1 p.2 * anisotropicResidual δ B F U Q (profileAt p.1 p.2) ∂volume.prod μ) := by
  have hb := (drift_smooth hB hU).continuous
  have hd := (liftedDivergence_smooth hB hU).continuous
  have hdiv := spacetime_divergence hb hd
    (fun t => hasWeakDivergence_drift hB hU t μ)
  have hq := lift_smooth hQ
  have hH : ContDiff ℝ ∞ (fun p : ℝ × LiftSpace => (lift F p.1 p.2) ^ 2) :=
    (lift_smooth hF).pow 2
  have hbfull : Continuous (fun p : ℝ × LiftSpace => ((0 : ℝ), drift B U p.1 p.2)) :=
    continuous_const.prodMk hb
  have h := adjoint_identity (μ := volume.prod μ) hφ hc hq hH
    hbfull hd hdiv (fun j => (0, radialDirection j))
    (1, 0) (0, axialDirection) δ
  have hi := adjoint_integrable (μ := volume.prod μ) hφ hc hq.continuous hH.continuous
    hbfull hd (fun j => (0, radialDirection j))
    (1, 0) (0, axialDirection) δ
  have he : (fun p : ℝ × LiftSpace =>
      lift Q p.1 p.2 * (directional (1, 0) (uncurry φ) p +
        fderiv ℝ (uncurry φ) p (0, drift B U p.1 p.2) +
        liftedDivergence B U p.1 p.2 * φ p.1 p.2 +
        partialLaplacian (fun j => (0, radialDirection j)) (uncurry φ) p +
        δ ^ 2 * directional (0, axialDirection) (directional (0, axialDirection) (uncurry φ)) p) -
        (lift F p.1 p.2) ^ 2 * directional (0, axialDirection) (uncurry φ) p) =
      uncurry (weakIntegrand δ B F U Q φ) := by
    funext p
    rcases p with ⟨t, y⟩
    rw [space_laplacian hφ, space_second_derivative hφ]
    change lift Q t y * (fderiv ℝ (uncurry φ) (t, y) (1, 0) +
      fderiv ℝ (uncurry φ) (t, y) (0, drift B U t y) + _ + _ + _) -
      (lift F t y) ^ 2 * fderiv ℝ (uncurry φ) (t, y) (0, axialDirection) = _
    rw [time_derivative (hφ.of_le (by simp)), space_derivative (hφ.of_le (by simp)),
      space_derivative (hφ.of_le (by simp))]
    rfl
  change (∫ p : ℝ × LiftSpace, _ ∂volume.prod μ) = _ at h
  change Integrable (fun p : ℝ × LiftSpace => _ ) (volume.prod μ) at hi
  simp only [uncurry] at h hi he
  rw [he] at h hi
  have hr (p : ℝ × LiftSpace) :
      directional (1, 0) (uncurry (lift Q)) p +
        fderiv ℝ (uncurry (lift Q)) p (0, drift B U p.1 p.2) -
        partialLaplacian (fun j => (0, radialDirection j)) (uncurry (lift Q)) p -
        δ ^ 2 * directional (0, axialDirection) (directional (0, axialDirection) (uncurry (lift Q))) p -
        directional (0, axialDirection) (fun a : ℝ × LiftSpace => (lift F a.1 a.2) ^ 2) p =
      anisotropicResidual δ B F U Q (profileAt p.1 p.2) := by
    rcases p with ⟨t, y⟩
    rw [space_laplacian hq, space_second_derivative hq]
    change fderiv ℝ (uncurry (lift Q)) (t, y) (1, 0) +
      fderiv ℝ (uncurry (lift Q)) (t, y) (0, drift B U t y) - _ - _ -
      fderiv ℝ (fun a : ℝ × LiftSpace => (lift F a.1 a.2) ^ 2) (t, y) (0, axialDirection) = _
    rw [time_derivative (hq.of_le (by simp)), space_derivative (hq.of_le (by simp)),
      space_derivative (hH.of_le (by simp))]
    exact lifted_residual_eq hQ hF B U δ t y
  simp_rw [hr] at h
  rw [integral_prod _ hi] at h
  exact h

theorem scaledProfile_smooth {f : Profile} (hf : ContDiff ℝ ∞ f)
    (ℓ δ c a : ℝ) : ContDiff ℝ ∞ (scaledProfile ℓ δ c a f) := by
  change ProfilePoint → ℝ at f
  unfold scaledProfile sample
  fun_prop

/-- The actual unforced Cartesian equations on a time domain imply the
complete lifted weak equation of the rescaled potential vorticity. Smooth
profiles and viscosity one are explicit; no ancient compactness or
continuation conclusion is part of this statement. -/
theorem rescaled_unforced_weak_equation {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (μ : Measure LiftSpace) [μ.IsAddHaarMeasure] (ℓ δ c : ℝ) (hδ : δ ≠ 0)
    (I : Set ℝ)
    (hdiv : ∀ t ∈ I, ∀ x, spatialDivergence (velocity B F U) (ℓ ^ 2 * t) x = 0)
    (heq : ∀ t ∈ I, ∀ x,
      navierStokesResidual (velocity B F U) (pressure P) (ℓ ^ 2 * t) x = 0)
    (φ : ℝ → LiftSpace → ℝ) (hφ : ContDiff ℝ ∞ (uncurry φ))
    (hc : HasCompactSupport (uncurry φ)) (hI : tsupport (uncurry φ) ⊆ I ×ˢ univ) :
    (∫ t, ∫ y, weakIntegrand δ
      (scaledProfile ℓ δ c (ℓ ^ 2) B) (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F)
      (scaledProfile ℓ δ c (ℓ * δ) U)
      (scaledProfile ℓ δ c (ℓ ^ 3 * δ) (potentialVorticity B U)) φ t y ∂μ) = 0 := by
  have hQ : ContDiff ℝ ∞ (potentialVorticity B U) :=
    (directional_smooth hB (0, (0, 1))).neg.sub (directional_smooth hU (0, (1, 0)))
  rw [weak_residual_identity (scaledProfile_smooth hB _ _ _ _)
    (scaledProfile_smooth hF _ _ _ _) (scaledProfile_smooth hU _ _ _ _)
    (scaledProfile_smooth hQ _ _ _ _) μ δ φ hφ hc]
  have hz : (∫ p : ℝ × LiftSpace, φ p.1 p.2 * anisotropicResidual δ
      (scaledProfile ℓ δ c (ℓ ^ 2) B) (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F)
      (scaledProfile ℓ δ c (ℓ * δ) U)
      (scaledProfile ℓ δ c (ℓ ^ 3 * δ) (potentialVorticity B U))
      (profileAt p.1 p.2) ∂volume.prod μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with p
    by_cases hp : φ p.1 p.2 = 0
    · simp [hp]
    · have ht : p.1 ∈ I := (hI (subset_tsupport (uncurry φ) hp)).1
      rw [show profileAt p.1 p.2 = (p.1, (radialEnergy p.2.1, p.2.2)) from rfl,
        rescaled_unforced_equation hB hF hU hP ℓ δ c p.1 (radialEnergy p.2.1) p.2.2 hδ
          (div_nonneg (sq_nonneg _) (by norm_num)) (hdiv p.1 ht) (heq p.1 ht), mul_zero]
      rfl
  rw [hz, neg_zero]

end Mettapedia.FluidDynamics.NavierStokes.CIVLiftedWeakEquation
