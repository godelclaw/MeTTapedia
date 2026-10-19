import MettapediaNS.CIVAngularEquation
import MettapediaNS.CIVLocalCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Locality of the actual angular-mean equation

Smooth extensions are a device for differentiating orbit integrals. They
need satisfy momentum only on the original local rotation orbit. Values,
derivatives and the full Reynolds force are transferred back to the
original fluid on an open rotation-invariant region.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAngularLocal

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation
open scoped Topology ContDiff

/-- The literal Cartesian residual depends only on the local velocity
and pressure germs, including its second spatial derivatives. -/
theorem residual_congr_of_eventuallyEq {u v : VelocityField} {p q : PressureField} {t : ℝ} {x : Space}
    (hu : u =ᶠ[𝓝 (t, x)] v) (hp : p =ᶠ[𝓝 (t, x)] q) :
    navierStokesResidual u p t x = navierStokesResidual v q t x := by
  have ht : (fun s => u (s, x)) =ᶠ[𝓝 t] (fun s => v (s, x)) :=
    hu.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hs : (fun y => u (t, y)) =ᶠ[𝓝 x] (fun y => v (t, y)) :=
    hu.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hps : (fun y => p (t, y)) =ᶠ[𝓝 x] (fun y => q (t, y)) :=
    hp.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have htime : temporalDerivative u t x = temporalDerivative v t x :=
    congrArg (fun L => L 1) (ht.fderiv_eq (𝕜 := ℝ))
  have hadv : advection u t x = advection v t x := by
    unfold advection spatialDerivative
    rw [hs.fderiv_eq, hs.eq_of_nhds]
  have hlap : spatialLaplacian u t x = spatialLaplacian v t x := by
    apply Finset.sum_congr rfl
    intro i _
    have hh : (fun y => spatialDerivative u t y (coordinateVector i)) =ᶠ[𝓝 x]
        (fun y => spatialDerivative v t y (coordinateVector i)) :=
      (hs.fderiv (𝕜 := ℝ)).mono fun y hy => congrArg (fun L => L (coordinateVector i)) hy
    exact congrArg (fun L => L (coordinateVector i)) (hh.fderiv_eq (𝕜 := ℝ))
  have hgrad : pressureGradient p t x = pressureGradient q t x := by
    unfold pressureGradient
    rw [hps.fderiv_eq]
  simp only [navierStokesResidual, htime, hadv, hlap, hgrad]

theorem meanVelocity_eqOn {Ω : Set SpaceTime} {u v : VelocityField}
    (hrot : ∀ z ∈ Ω, ∀ θ, (z.1, rot θ z.2) ∈ Ω) (hu : EqOn u v Ω) :
    EqOn (meanVelocity u) (meanVelocity v) Ω := by
  intro z hz
  unfold meanVelocity meanVel
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change rot (-θ) (u (z.1, rot θ z.2)) = rot (-θ) (v (z.1, rot θ z.2))
  rw [hu (hrot z hz θ)]

theorem meanPressure_eqOn {Ω : Set SpaceTime} {p q : PressureField}
    (hrot : ∀ z ∈ Ω, ∀ θ, (z.1, rot θ z.2) ∈ Ω) (hp : EqOn p q Ω) :
    EqOn (meanPressure p) (meanPressure q) Ω := by
  intro z hz
  unfold meanPressure circleInt
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact hp (hrot z hz θ)

/-- The internally generated force is also local on a rotation-
invariant open region; its actual fluctuation derivatives are retained. -/
theorem reynoldsForce_eqOn {Ω : Set SpaceTime} (hΩ : IsOpen Ω) {u v : VelocityField}
    (hrot : ∀ z ∈ Ω, ∀ θ, (z.1, rot θ z.2) ∈ Ω) (hu : EqOn u v Ω) :
    EqOn (fun z => reynoldsForce (fun y => u (z.1, y)) z.2)
      (fun z => reynoldsForce (fun y => v (z.1, y)) z.2) Ω := by
  let wu : VelocityField := fun z => u z - meanVelocity u z
  let wv : VelocityField := fun z => v z - meanVelocity v z
  have hm := meanVelocity_eqOn hrot hu
  have hw : EqOn wu wv Ω := fun z hz => congrArg₂ (· - ·) (hu hz) (hm hz)
  have hconv : EqOn (fun z => convection (fun y => wu (z.1, y)) (fun y => wu (z.1, y)) z.2)
      (fun z => convection (fun y => wv (z.1, y)) (fun y => wv (z.1, y)) z.2) Ω := by
    intro z hz
    have hmem := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds hz)
    have hs : (fun y => wu (z.1, y)) =ᶠ[𝓝 z.2] (fun y => wv (z.1, y)) :=
      Filter.mem_of_superset hmem (fun y hy => hw hy)
    change fderiv ℝ (fun y => wu (z.1, y)) z.2 (wu z) =
      fderiv ℝ (fun y => wv (z.1, y)) z.2 (wv z)
    rw [hs.fderiv_eq, hw hz]
  intro z hz
  have hh := meanVelocity_eqOn hrot hconv hz
  simpa only [reynoldsForce, meanVelocity, wu, wv] using congrArg Neg.neg hh

/-- A locally matching smooth extension gives the actual equation of
the original mean. The extension is not required to solve NS outside
the original region. -/
theorem averaged_equation_of_extension {Ω : Set SpaceTime} (hΩ : IsOpen Ω)
    {u v : VelocityField} {p q : PressureField}
    (hrot : ∀ z ∈ Ω, ∀ θ, (z.1, rot θ z.2) ∈ Ω)
    (hv : ContDiff ℝ 2 v) (hq : ContDiff ℝ 1 q) (huv : EqOn u v Ω) (hpq : EqOn p q Ω)
    (z : SpaceTime) (hz : z ∈ Ω)
    (heq : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), navierStokesResidual u p z.1 (rot θ z.2) = 0) :
    navierStokesResidual (meanVelocity u) (meanPressure p) z.1 z.2 =
      reynoldsForce (fun y => u (z.1, y)) z.2 := by
  have huvg (a : SpaceTime) (ha : a ∈ Ω) : u =ᶠ[𝓝 a] v :=
    Filter.mem_of_superset (hΩ.mem_nhds ha) (fun b hb => huv hb)
  have hpqg (a : SpaceTime) (ha : a ∈ Ω) : p =ᶠ[𝓝 a] q :=
    Filter.mem_of_superset (hΩ.mem_nhds ha) (fun b hb => hpq hb)
  have hmeanv : meanVelocity u =ᶠ[𝓝 z] meanVelocity v :=
    Filter.mem_of_superset (hΩ.mem_nhds hz) (fun a ha => meanVelocity_eqOn hrot huv ha)
  have hmeanp : meanPressure p =ᶠ[𝓝 z] meanPressure q :=
    Filter.mem_of_superset (hΩ.mem_nhds hz) (fun a ha => meanPressure_eqOn hrot hpq ha)
  have hforce : reynoldsForce (fun y => u (z.1, y)) z.2 =
      reynoldsForce (fun y => v (z.1, y)) z.2 := reynoldsForce_eqOn hΩ hrot huv hz
  rw [residual_congr_of_eventuallyEq hmeanv hmeanp, hforce]
  apply averaged_equation_of_unforced hv hq
  intro θ hθ'
  have hθ := hrot z hz θ
  rw [← residual_congr_of_eventuallyEq (huvg _ hθ) (hpqg _ hθ)]
  exact heq θ hθ'

/-- The actual equation of a local unforced flow's angular mean.
Velocity smoothness is required only on the original open cylinder;
pressure needs only spatial C1 regularity on this time slice. The smooth
extensions are constructed, not supplied as an extra physical hypothesis. -/
theorem averaged_equation_on_cylinder {u : VelocityField} {p : PressureField}
    {a b r t : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (ht : t ∈ Ioo a b) (hx : ‖x‖ < r)
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0) :
    navierStokesResidual (meanVelocity u) (meanPressure p) t x =
      reynoldsForce (fun y => u (t, y)) x := by
  let p0 : PressureField := fun z => p (t, z.2)
  have hp0 : ContDiffOn ℝ 1 p0 (CIVLocalCutoff.cylinder a b r) :=
    hp.comp contDiff_snd.contDiffOn (fun z hz => hz.2)
  obtain ⟨Ωu, hou, hzu, hsu, hru, v, hv, huv⟩ := CIVLocalCutoff.exists_cylinder_extension 2 hu ht hx
  obtain ⟨Ωp, hop, hzp, hsp, hrp, q, hq, hpq⟩ := CIVLocalCutoff.exists_cylinder_extension 1 hp0 ht hx
  let Ω := Ωu ∩ Ωp
  have ho : IsOpen Ω := hou.inter hop
  have hz : (t, x) ∈ Ω := ⟨hzu, hzp⟩
  have hr : ∀ z ∈ Ω, ∀ θ, (z.1, rot θ z.2) ∈ Ω :=
    fun z h θ => ⟨hru z h.1 θ, hrp z h.2 θ⟩
  have hh := averaged_equation_of_extension ho hr hv hq
    (huv.mono inter_subset_left) (hpq.mono inter_subset_right) (t, x) hz (by
      intro θ _
      change navierStokesResidual u p t (rot θ x) = 0
      exact heq _ (mem_ball_zero_iff.mpr (by simpa only [norm_rot] using hx)))
  exact hh

/-- The original local momentum equation and the exact weighted C1
defect sum bound the residual of that original fluid's mean. No global
regularity, time derivative of pressure or independent force is assumed. -/
theorem norm_mean_residual_on_cylinder {u : VelocityField} {p : PressureField}
    {a b r t ε : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (ht : t ∈ Ioo a b) (ht0 : t < 0) (hx : ‖x‖ < r) (hε : 0 ≤ ε)
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    (hE : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      Real.sqrt (-t) * ‖u (t, rot θ x) - meanVelocity u (t, rot θ x)‖ +
        (-t) * ‖fderiv ℝ (fun y => u (t, y) - meanVelocity u (t, y)) (rot θ x)‖ ≤ ε) :
    ‖navierStokesResidual (meanVelocity u) (meanPressure p) t x‖ ≤
      ε ^ 2 / ((-t) * Real.sqrt (-t)) := by
  rw [averaged_equation_on_cylinder hu hp ht hx heq]
  exact norm_reynoldsForce_le_of_weighted (by linarith) hε x hE

theorem weightedDefect_eqOn {Ω : Set SpaceTime} (hΩ : IsOpen Ω) {u v : VelocityField}
    (hrot : ∀ z ∈ Ω, ∀ θ, (z.1, rot θ z.2) ∈ Ω) (hu : EqOn u v Ω) :
    EqOn (weightedDefect u) (weightedDefect v) Ω := by
  have hm := meanVelocity_eqOn hrot hu
  intro z hz
  have hw : (fun y => u (z.1, y) - meanVelocity u (z.1, y)) =ᶠ[𝓝 z.2]
      (fun y => v (z.1, y) - meanVelocity v (z.1, y)) := by
    have hmem := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds hz)
    filter_upwards [hmem] with y hy
    exact congrArg₂ (· - ·) (hu hy) (hm hy)
  unfold weightedDefect
  rw [hu hz, hm hz, hw.fderiv_eq]

/-- Local preterminal smoothness makes the exact weighted defect
continuous, including the operator norm of the fluctuation derivative. -/
theorem weightedDefect_continuousOn_cylinder {u : VelocityField} {a b r : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r)) :
    ContinuousOn (weightedDefect u) (CIVLocalCutoff.cylinder a b r) := by
  intro z hz
  obtain ⟨Ω, ho, hzo, hs, hr, v, hv, huv⟩ := CIVLocalCutoff.exists_cylinder_extension 1 hu hz.1
    (mem_ball_zero_iff.mp hz.2)
  have he : weightedDefect u =ᶠ[𝓝 z] weightedDefect v :=
    Filter.mem_of_superset (ho.mem_nhds hzo) (fun q hq => weightedDefect_eqOn ho hr huv hq)
  exact ((weightedDefect_continuous hv).continuousAt.congr_of_eventuallyEq he).continuousWithinAt

/-- An almost-everywhere bound on the EXACT weighted C1 sum is a
pointwise bound for a preterminal smooth local flow. This justifies
using an essential-supremum input at the actual sampled orbits. -/
theorem weightedDefect_le_of_ae {u : VelocityField} {a b r ε : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a b r), weightedDefect u z ≤ ε)
    {z : SpaceTime} (hz : z ∈ CIVLocalCutoff.cylinder a b r) : weightedDefect u z ≤ ε := by
  have hc := weightedDefect_continuousOn_cylinder hu
  have he : (fun q => ‖weightedDefect u q - ε‖) =ᵐ[volume.restrict (CIVLocalCutoff.cylinder a b r)]
      (fun q => ε - weightedDefect u q) := hE.mono (fun q hq => by
        change ‖weightedDefect u q - ε‖ = ε - weightedDefect u q
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hq)]; ring)
  have hh := Measure.eqOn_open_of_ae_eq he (CIVLocalCutoff.cylinder_isOpen a b r)
    (hc.sub continuousOn_const).norm (continuousOn_const.sub hc) hz
  linarith [norm_nonneg (weightedDefect u z - ε)]

/-- The original local unforced equation and the essential bound on
the original weighted defect supply the actual mean-force amplitude.
The spatial operator norm and the sum of the two weights are unchanged. -/
theorem norm_mean_residual_on_cylinder_of_ae {u : VelocityField} {p : PressureField}
    {a b r t ε : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (ht : t ∈ Ioo a b) (ht0 : t < 0) (hx : ‖x‖ < r) (hε : 0 ≤ ε)
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a b r), weightedDefect u z ≤ ε) :
    ‖navierStokesResidual (meanVelocity u) (meanPressure p) t x‖ ≤
      ε ^ 2 / ((-t) * Real.sqrt (-t)) := by
  apply norm_mean_residual_on_cylinder hu hp ht ht0 hx hε heq
  intro θ _
  have hθ : (t, rot θ x) ∈ CIVLocalCutoff.cylinder a b r :=
    ⟨ht, mem_ball_zero_iff.mpr (by simpa only [norm_rot] using hx)⟩
  have hh := weightedDefect_le_of_ae (u := u) (a := a) (b := b) (r := r)
    (hu.of_le (by norm_num)) hE hθ
  exact hh

/-- The normalized cubic amplitude of the SAME mean residual at a
parabolically sampled physical time, paid from the original essential
weighted bound. Spatial sample membership remains explicit. -/
theorem scaled_norm_mean_residual_on_cylinder_of_ae {u : VelocityField} {p : PressureField}
    {a b r ℓ s ε : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (hp : ContDiffOn ℝ 1 (fun y : Space => p (-(ℓ ^ 2 * s), y)) (ball (0 : Space) r))
    (hℓ : 0 < ℓ) (hs : 0 < s) (ht : -(ℓ ^ 2 * s) ∈ Ioo a b) (hx : ‖x‖ < r) (hε : 0 ≤ ε)
    (heq : ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p (-(ℓ ^ 2 * s)) y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a b r), weightedDefect u z ≤ ε) :
    ℓ ^ 3 * ‖navierStokesResidual (meanVelocity u) (meanPressure p) (-(ℓ ^ 2 * s)) x‖ ≤
      ε ^ 2 / (s * Real.sqrt s) := by
  rw [averaged_equation_on_cylinder hu hp ht hx heq]
  apply scaled_reynoldsForce_le_of_weighted (U := fun y => u (-(ℓ ^ 2 * s), y)) hℓ hs hε x
  intro θ _
  have hθ : (-(ℓ ^ 2 * s), rot θ x) ∈ CIVLocalCutoff.cylinder a b r :=
    ⟨ht, mem_ball_zero_iff.mpr (by simpa only [norm_rot] using hx)⟩
  have hh := weightedDefect_le_of_ae (u := u) (a := a) (b := b) (r := r)
    (hu.of_le (by norm_num)) hE hθ
  simpa only [weightedDefect, neg_neg, meanVelocity] using hh

theorem divergence_congr_of_eventuallyEq {u v : VelocityField} {t : ℝ} {x : Space}
    (hu : u =ᶠ[𝓝 (t, x)] v) : spatialDivergence u t x = spatialDivergence v t x := by
  have hs : (fun y => u (t, y)) =ᶠ[𝓝 x] (fun y => v (t, y)) :=
    hu.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  unfold spatialDivergence spatialDerivative
  rw [hs.fderiv_eq]

/-- Physical incompressibility of the same original local flow passes
to its mean, with no global smoothness assumption on that flow. -/
theorem mean_incompressible_on_cylinder {u : VelocityField} {a b r t : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hx : ‖x‖ < r)
    (hdiv : ∀ y ∈ ball (0 : Space) r, spatialDivergence u t y = 0) :
    spatialDivergence (meanVelocity u) t x = 0 := by
  obtain ⟨Ω, ho, hzo, hs, hr, v, hv, huv⟩ := CIVLocalCutoff.exists_cylinder_extension 1 hu ht hx
  have hmean : meanVelocity u =ᶠ[𝓝 (t, x)] meanVelocity v :=
    Filter.mem_of_superset (ho.mem_nhds hzo) (fun q hq => meanVelocity_eqOn hr huv hq)
  rw [divergence_congr_of_eventuallyEq hmean]
  apply mean_incompressible_of_incompressible t (hv.comp (contDiff_const.prodMk contDiff_id)) x
  intro θ _
  have hθ := hr (t, x) hzo θ
  have hg : u =ᶠ[𝓝 (t, rot θ x)] v :=
    Filter.mem_of_superset (ho.mem_nhds hθ) (fun q hq => huv hq)
  rw [← divergence_congr_of_eventuallyEq hg]
  exact hdiv _ (hs hθ).2

/-- The original local mean is a genuinely equivariant vector field,
including the physical axis, without assuming global smoothness. -/
theorem mean_equivariant_on_cylinder {u : VelocityField} {a b r t : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hx : ‖x‖ < r) (θ : ℝ) :
    meanVelocity u (t, rot θ x) = rot θ (meanVelocity u (t, x)) := by
  obtain ⟨Ω, ho, hzo, hs, hr, v, hv, huv⟩ := CIVLocalCutoff.exists_cylinder_extension 1 hu ht hx
  have hm := meanVelocity_eqOn hr huv
  rw [hm (hr (t, x) hzo θ), hm hzo]
  exact meanVel_rot (hv.comp (contDiff_const.prodMk contDiff_id)).continuous θ x

/-- The same actual Reynolds force also has the correct vector
equivariance needed for its cylindrical force profiles. -/
theorem force_equivariant_on_cylinder {u : VelocityField} {a b r t : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hx : ‖x‖ < r) (θ : ℝ) :
    reynoldsForce (fun y => u (t, y)) (rot θ x) = rot θ (reynoldsForce (fun y => u (t, y)) x) := by
  obtain ⟨Ω, ho, hzo, hs, hr, v, hv, huv⟩ := CIVLocalCutoff.exists_cylinder_extension 1 hu ht hx
  have hm := reynoldsForce_eqOn ho hr huv
  have hleft := hm (hr (t, x) hzo θ)
  have hright := hm hzo
  change reynoldsForce (fun y => u (t, y)) (rot θ x) =
    reynoldsForce (fun y => v (t, y)) (rot θ x) at hleft
  change reynoldsForce (fun y => u (t, y)) x = reynoldsForce (fun y => v (t, y)) x at hright
  rw [hleft, hright]
  have hV : ContDiff ℝ 1 (fun y : Space => v (t, y)) := hv.comp (contDiff_const.prodMk contDiff_id)
  have hW := hV.sub (CirculationFlux.contDiff_meanVel hV)
  unfold reynoldsForce
  rw [meanVel_rot (convection_continuous hW.continuous hW)]
  exact ((rotCLM θ).map_neg _).symm

end Mettapedia.FluidDynamics.NavierStokes.CIVAngularLocal
