import MettapediaNS.CIVSmoothAxisDivision

/-!
# Actual smooth meridian coefficients through the axis

The locally smooth equivariant vector field itself supplies its radial
and swirl coefficients by division with the genuine axis derivative.
Smooth equivariant extensions are constructed by a cutoff followed by
the existing angular mean. They agree on a physical neighbourhood and
need satisfy no equation outside the original cylinder.

These are even smooth functions of signed radius. A representation by
smooth functions of radial energy is a separate coordinate connector;
it is not assumed here or silently supplied by taking a square root.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeridianProfiles

open Set Filter Function MeasureTheory Metric
open CIVComponentRescaling CIVSwirlAxisBound CIVSmoothAxisDivision
open CIVAngularEquation CIVAngularSmooth SwirlBudget AveragedSwirl
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint projection)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open scoped Topology ContDiff

def meridianPoint (p : ProfilePoint) : SpaceTime := (p.1, pack p.2.1 0 p.2.2)

theorem meridianPoint_smooth : ContDiff ℝ ∞ meridianPoint := by
  unfold meridianPoint pack
  fun_prop

def meridianDomain (a b r : ℝ) : Set ProfilePoint :=
  meridianPoint ⁻¹' CIVLocalCutoff.cylinder a b r

theorem meridianDomain_isOpen (a b r : ℝ) : IsOpen (meridianDomain a b r) :=
  (CIVLocalCutoff.cylinder_isOpen a b r).preimage meridianPoint_smooth.continuous

theorem component_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
    ContDiff ℝ ∞ (component v i) :=
  (projection i).contDiff.comp (hv.comp meridianPoint_smooth)

theorem component_contDiffOn {v : VelocityField} {a b r : ℝ}
    (hv : ContDiffOn ℝ ∞ v (CIVLocalCutoff.cylinder a b r)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (component v i) (meridianDomain a b r) := by
  have hm : ContDiffOn ℝ ∞ (fun p => v (meridianPoint p)) (meridianDomain a b r) :=
    hv.comp meridianPoint_smooth.contDiffOn (fun _ hp => hp)
  have hc := (projection i).contDiff.comp_contDiffOn hm
  exact hc

/-- A half-turn gives the actual parity of all three components. -/
theorem component_reflection {v : VelocityField} (p : ProfilePoint) (i : Fin 3)
    (heq : v (p.1, rot Real.pi (pack p.2.1 0 p.2.2)) =
      rot Real.pi (v (meridianPoint p))) :
    component v i (p.1, (-p.2.1, p.2.2)) =
      if i = 2 then component v i p else -component v i p := by
  have hr : rot Real.pi (pack p.2.1 0 p.2.2) = pack (-p.2.1) 0 p.2.2 := by
    ext j
    fin_cases j <;> simp [rot]
  rw [hr] at heq
  have hh := congrArg (fun q : Space => q i) heq
  fin_cases i <;> simpa [component, meridianPoint, rot] using hh

theorem horizontal_axis_zero {v : VelocityField} (t z : ℝ) {i : Fin 3} (hi : i ≠ 2)
    (heq : v (t, rot Real.pi (pack 0 0 z)) = rot Real.pi (v (t, pack 0 0 z))) :
    component v i (t, (0, z)) = 0 := by
  have hh := component_reflection (t, (0, z)) i heq
  simp only [neg_zero, ite_eq_right hi] at hh
  linarith

/-- The extension remains genuinely equivariant everywhere, while its
agreement with the original field is local on an open physical set. -/
theorem exists_equivariant_cylinder_extension {v : VelocityField} {a b r : ℝ}
    (hv : ContDiffOn ℝ ∞ v (CIVLocalCutoff.cylinder a b r))
    (hrot : ∀ q ∈ CIVLocalCutoff.cylinder a b r, ∀ θ,
      v (q.1, rot θ q.2) = rot θ (v q))
    {q : SpaceTime} (hq : q ∈ CIVLocalCutoff.cylinder a b r) :
    ∃ Ω : Set SpaceTime, IsOpen Ω ∧ q ∈ Ω ∧ Ω ⊆ CIVLocalCutoff.cylinder a b r ∧
      ∃ g : VelocityField, ContDiff ℝ ∞ g ∧
        (∀ p : SpaceTime, ∀ θ, g (p.1, rot θ p.2) = rot θ (g p)) ∧ EqOn v g Ω := by
  obtain ⟨Ω, ho, hqo, hs, hr, g, hg, hvg⟩ :=
    CIVLocalCutoff.exists_cylinder_extension ⊤ hv hq.1 (mem_ball_zero_iff.mp hq.2)
  refine ⟨Ω, ho, hqo, hs, meanVelocity g, meanVelocity_contDiff hg, ?_, ?_⟩
  · intro p θ
    exact meanVel_rot ((hg.comp (contDiff_const.prodMk contDiff_id)).continuous) θ p.2
  · intro p hp
    have hvmean : meanVelocity v p = v p :=
      CIVAnalyticSymmetry.meanVel_eq_of_equivariant_at (fun θ => hrot p (hs hp) θ)
    exact hvmean.symm.trans (CIVAngularLocal.meanVelocity_eqOn hr hvg hp)

/-- Cartesian neighbourhood agreement retains meridian derivatives. -/
theorem component_eventuallyEq {v g : VelocityField} {p : ProfilePoint}
    (heq : v =ᶠ[𝓝 (meridianPoint p)] g) (i : Fin 3) :
    component v i =ᶠ[𝓝 p] component g i :=
  (heq.comp_tendsto meridianPoint_smooth.continuous.continuousAt.tendsto).mono
    (fun _ h => congrArg (fun q : Space => q i) h)

/-- Globally smooth equivariant extensions give smooth division for
the radial and swirl components, with the true derivative on the axis. -/
theorem component_quotient_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, rot θ p.2) = rot θ (v p))
    (i : Fin 3) (hi : i ≠ 2) : ContDiff ℝ ∞ (axisQuotient (component v i)) := by
  have hc := component_smooth hv i
  have haxis (t z : ℝ) : component v i (t, (0, z)) = 0 :=
    horizontal_axis_zero t z hi (hrot (t, pack 0 0 z) Real.pi)
  have he : quotientIntegral (component v i) = axisQuotient (component v i) :=
    funext (quotientIntegral_eq_axisQuotient hc haxis)
  rw [← he]
  exact quotientIntegral_smooth hc

/-- No global extension is postulated for the actual field. The
constructed extension and local germs prove its coefficient smoothness
on the original meridian domain, including its axis points. -/
theorem component_quotient_contDiffOn {v : VelocityField} {a b r : ℝ}
    (hv : ContDiffOn ℝ ∞ v (CIVLocalCutoff.cylinder a b r))
    (hrot : ∀ q ∈ CIVLocalCutoff.cylinder a b r, ∀ θ,
      v (q.1, rot θ q.2) = rot θ (v q)) (i : Fin 3) (hi : i ≠ 2) :
    ContDiffOn ℝ ∞ (axisQuotient (component v i)) (meridianDomain a b r) := by
  intro p hp
  obtain ⟨Ω, ho, hpo, hs, g, hg, hgr, hvg⟩ := exists_equivariant_cylinder_extension hv hrot hp
  have heq : v =ᶠ[𝓝 (meridianPoint p)] g :=
    Filter.mem_of_superset (ho.mem_nhds hpo) (fun _ h => hvg h)
  have hq := axisQuotient_eventuallyEq (component_eventuallyEq heq i)
  exact ((component_quotient_smooth hg hgr i hi).contDiffAt.congr_of_eventuallyEq hq).contDiffWithinAt

/-- The same local half-turn also proves that the actual coefficients
are even. No smoothing or new independent coefficient is substituted. -/
theorem component_quotient_even {v : VelocityField} {a b r : ℝ}
    (hrot : ∀ q ∈ CIVLocalCutoff.cylinder a b r, ∀ θ,
      v (q.1, rot θ q.2) = rot θ (v q)) {p : ProfilePoint}
    (hp : p ∈ meridianDomain a b r) (i : Fin 3) (hi : i ≠ 2) :
    axisQuotient (component v i) (p.1, (-p.2.1, p.2.2)) = axisQuotient (component v i) p := by
  by_cases hR : p.2.1 = 0
  · rcases p with ⟨t, R, z⟩
    dsimp at hR
    subst R
    simp only [neg_zero]
  have hh := component_reflection p i (hrot (meridianPoint p) hp Real.pi)
  simp only [ite_eq_right hi] at hh
  simp only [axisQuotient, neg_eq_zero, ite_eq_right hR, hh]
  ring

theorem radius_mul_component_quotient {v : VelocityField} {a b r : ℝ}
    (hrot : ∀ q ∈ CIVLocalCutoff.cylinder a b r, ∀ θ,
      v (q.1, rot θ q.2) = rot θ (v q)) {p : ProfilePoint}
    (hp : p ∈ meridianDomain a b r) (i : Fin 3) (hi : i ≠ 2) :
    p.2.1 * axisQuotient (component v i) p = component v i p := by
  by_cases hR : p.2.1 = 0
  · have heq : meridianPoint p = (p.1, pack 0 0 p.2.2) := by simp [meridianPoint, hR]
    have hz := horizontal_axis_zero p.1 p.2.2 hi (by
      simpa only [heq] using hrot (meridianPoint p) hp Real.pi)
    have hp0 : p = (p.1, (0, p.2.2)) := by ext <;> simp [hR]
    rw [hp0, hz]
    simp
  · simp only [axisQuotient, ite_eq_right hR]
    field_simp

/-- The coefficients reconstruct genuine Cartesian velocity on the
whole meridian, including at the axis. -/
theorem meridian_reconstruction {v : VelocityField} {a b r : ℝ}
    (hrot : ∀ q ∈ CIVLocalCutoff.cylinder a b r, ∀ θ,
      v (q.1, rot θ q.2) = rot θ (v q)) {p : ProfilePoint}
    (hp : p ∈ meridianDomain a b r) :
    v (meridianPoint p) = pack
      (p.2.1 * axisQuotient (component v 0) p)
      (p.2.1 * axisQuotient (component v 1) p) (component v 2 p) := by
  rw [radius_mul_component_quotient hrot hp 0 (by decide),
    radius_mul_component_quotient hrot hp 1 (by decide)]
  ext i
  fin_cases i <;> simp [component, meridianPoint]

/-- Actual smooth fluid data supply the smooth axis coefficients of
both the angular mean and its SAME internally generated force. -/
theorem actual_mean_force_quotients_smooth {u : VelocityField} {a b r : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r)) (i : Fin 3) (hi : i ≠ 2) :
    ContDiffOn ℝ ∞ (axisQuotient (component (meanVelocity u) i)) (meridianDomain a b r) ∧
    ContDiffOn ℝ ∞ (axisQuotient (component (internalForce u) i)) (meridianDomain a b r) := by
  constructor
  · apply component_quotient_contDiffOn (meanVelocity_contDiffOn_cylinder hu) _ i hi
    intro q hq θ
    exact CIVAngularLocal.mean_equivariant_on_cylinder (hu.of_le (by simp)) hq.1
      (mem_ball_zero_iff.mp hq.2) θ
  · apply component_quotient_contDiffOn (internalForce_contDiffOn_cylinder hu) _ i hi
    intro q hq θ
    exact CIVAngularLocal.force_equivariant_on_cylinder (hu.of_le (by simp)) hq.1
      (mem_ball_zero_iff.mp hq.2) θ

/-- The axial components, as well as the original radial and swirl
components, retain local smoothness from the same original fluid. -/
theorem actual_mean_force_components_smooth {u : VelocityField} {a b r : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (component (meanVelocity u) i) (meridianDomain a b r) ∧
    ContDiffOn ℝ ∞ (component (internalForce u) i) (meridianDomain a b r) :=
  ⟨component_contDiffOn (meanVelocity_contDiffOn_cylinder hu) i,
    component_contDiffOn (internalForce_contDiffOn_cylinder hu) i⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVMeridianProfiles
