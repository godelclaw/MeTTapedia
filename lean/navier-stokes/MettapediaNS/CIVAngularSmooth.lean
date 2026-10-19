-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
-- Released under Apache 2.0 license; see ../licenses/CIVAxisymmetric-LICENSE.
-- The angular-mean regularity argument is adapted to the existing local
-- Cartesian fields and co-rotating mean from CIV/Setting/AngularMeanSmooth.lean:
-- https://github.com/scottnarmstrong/CIVAxisymmetric/blob/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Setting/AngularMeanSmooth.lean

import MettapediaNS.CIVCompactIntegral
import MettapediaNS.CIVAngularLocal

/-!
# Local smoothness of the actual mean and its internal force

The same compact angular average used by the Cartesian momentum equation
preserves every smoothness order on the original rotation-invariant open
domain. Its nonlinear Reynolds force is smooth there when the original
fluid is smooth. No equation outside that domain and no uniform bound on
the derivatives of the force are required. Pressure is absent from these
regularity statements and needs only spatial C1 on each slice in the
final momentum and force-germ identification.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAngularSmooth

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation
open scoped Topology ContDiff

/-- Joint regularity of the actual Euclidean rotation. -/
theorem contDiff_rot (n : WithTop ℕ∞) : ContDiff ℝ n (fun p : ℝ × Space => rot p.1 p.2) := by
  have hv : ContDiff ℝ n (fun p : ℝ × Space =>
      ![Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1,
        Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1, p.2 2]) := by
    apply contDiff_pi.2
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hv

private theorem rotatedField_contDiffOn {n : ℕ∞} {u : VelocityField} {s : Set SpaceTime}
    (hrot : ∀ q ∈ s, ∀ θ, (q.1, rot θ q.2) ∈ s) (hu : ContDiffOn ℝ n u s) :
    ContDiffOn ℝ n (fun p : ℝ × SpaceTime => rot (-p.1) (u (p.2.1, rot p.1 p.2.2)))
      (univ ×ˢ s) := by
  change (ℝ × Space) → Space at u
  have hi : ContDiffOn ℝ n (fun p : ℝ × SpaceTime => (p.2.1, rot p.1 p.2.2))
      (univ ×ˢ s) :=
    contDiffOn_snd.fst.prodMk
      (((contDiff_rot n).comp (contDiff_fst.prodMk contDiff_snd.snd)).contDiffOn)
  have hm : ContDiffOn ℝ n (fun p : ℝ × SpaceTime => u (p.2.1, rot p.1 p.2.2))
      (univ ×ˢ s) := hu.comp hi (fun p hp => hrot p.2 hp.2 p.1)
  have hp : ContDiffOn ℝ n
      (fun p : ℝ × SpaceTime => (-p.1, u (p.2.1, rot p.1 p.2.2))) (univ ×ˢ s) :=
    contDiffOn_fst.neg.prodMk hm
  have hc := (contDiff_rot n).comp_contDiffOn hp
  exact hc

/-- Local regularity is preserved by the SAME co-rotating angular
mean on any open rotation-invariant physical domain. -/
theorem meanVelocity_contDiffOn {n : ℕ∞} {u : VelocityField} {s : Set SpaceTime}
    (hs : IsOpen s) (hrot : ∀ q ∈ s, ∀ θ, (q.1, rot θ q.2) ∈ s)
    (hu : ContDiffOn ℝ n u s) : ContDiffOn ℝ n (meanVelocity u) s := by
  have hg := rotatedField_contDiffOn hrot hu
  have hI : ContDiffOn ℝ n (fun q : SpaceTime =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi), rot (-θ) (u (q.1, rot θ q.2))) s :=
    CIVCompactIntegral.contDiffOn_parametric_intervalIntegral (H := SpaceTime) (E := Space)
      hs Real.two_pi_pos.le n hg
  apply (hI.const_smul ((2 * Real.pi)⁻¹ : ℝ)).congr
  intro q _
  rfl

theorem meanVelocity_contDiffOn_cylinder {n : ℕ∞} {u : VelocityField} {a b r : ℝ}
    (hu : ContDiffOn ℝ n u (CIVLocalCutoff.cylinder a b r)) :
    ContDiffOn ℝ n (meanVelocity u) (CIVLocalCutoff.cylinder a b r) :=
  meanVelocity_contDiffOn (CIVLocalCutoff.cylinder_isOpen a b r)
    (fun _ hq θ => CIVLocalCutoff.cylinder_rot hq θ) hu

theorem meanVelocity_contDiff {n : ℕ∞} {u : VelocityField} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (meanVelocity u) := by
  rw [← contDiffOn_univ]
  exact meanVelocity_contDiffOn isOpen_univ (fun _ _ _ => mem_univ _) hu.contDiffOn

/-- The original local derivative is the actual restriction of the
joint derivative. No global differentiable extension is assumed. -/
theorem spatialDerivative_eq_joint_on_open {u : VelocityField} {s : Set SpaceTime}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) {q : SpaceTime} (hq : q ∈ s) :
    spatialDerivative u q.1 q.2 = (fderiv ℝ u q).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
  have hdiff := ((hu.contDiffAt (hs.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
  exact (hdiff.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv

/-- Differentiating a smooth actual local velocity gives its smooth
convective term on that same open domain. -/
theorem advection_contDiffOn {u : VelocityField} {s : Set SpaceTime}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun q : SpaceTime => advection u q.1 q.2) s := by
  have hD : ContDiffOn ℝ ∞
      (fun q => (fderiv ℝ u q).comp (ContinuousLinearMap.inr ℝ ℝ Space)) s :=
    (hu.fderiv_of_isOpen hs (by simp)).clm_comp contDiffOn_const
  apply (hD.clm_apply hu).congr
  intro q hq
  unfold advection
  rw [spatialDerivative_eq_joint_on_open hs (hu.of_le (by simp)) hq]

/-- This is the force from the actual joint fluctuation interaction. -/
def internalForce (u : VelocityField) : VelocityField :=
  fun q => reynoldsForce (fun y => u (q.1, y)) q.2

theorem internalForce_contDiffOn {u : VelocityField} {s : Set SpaceTime}
    (hs : IsOpen s) (hrot : ∀ q ∈ s, ∀ θ, (q.1, rot θ q.2) ∈ s)
    (hu : ContDiffOn ℝ ∞ u s) : ContDiffOn ℝ ∞ (internalForce u) s := by
  let w : VelocityField := fun q => u q - meanVelocity u q
  have hw : ContDiffOn ℝ ∞ w s := hu.sub (meanVelocity_contDiffOn hs hrot hu)
  have ha := advection_contDiffOn hs hw
  have hm := meanVelocity_contDiffOn hs hrot ha
  have he : internalForce u = -meanVelocity (fun q => advection w q.1 q.2) := rfl
  rw [he]
  exact hm.neg

theorem internalForce_contDiffOn_cylinder {u : VelocityField} {a b r : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r)) :
    ContDiffOn ℝ ∞ (internalForce u) (CIVLocalCutoff.cylinder a b r) :=
  internalForce_contDiffOn (CIVLocalCutoff.cylinder_isOpen a b r)
    (fun _ hq θ => CIVLocalCutoff.cylinder_rot hq θ) hu

/-- Actual local momentum identifies the smooth force on an OPEN
physical cylinder. Pressure needs no time-gauge regularity. -/
theorem mean_residual_eqOn_internalForce {u : VelocityField} {p : PressureField} {a b r : ℝ}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (hp : ∀ t ∈ Ioo a b, ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0) :
    EqOn (fun q : SpaceTime => navierStokesResidual (meanVelocity u) (meanPressure p) q.1 q.2)
      (internalForce u) (CIVLocalCutoff.cylinder a b r) := by
  intro q hq
  exact CIVAngularLocal.averaged_equation_on_cylinder hu (hp q.1 hq.1) hq.1
    (mem_ball_zero_iff.mp hq.2) (heq q.1 hq.1)

/-- The force equality retains the neighbourhood required to take
its curl later; equality at a single sampled point is not substituted. -/
theorem mean_residual_eventuallyEq_internalForce {u : VelocityField} {p : PressureField}
    {a b r : ℝ}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (hp : ∀ t ∈ Ioo a b, ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    {q : SpaceTime} (hq : q ∈ CIVLocalCutoff.cylinder a b r) :
    (fun z : SpaceTime => navierStokesResidual (meanVelocity u) (meanPressure p) z.1 z.2)
      =ᶠ[𝓝 q] internalForce u :=
  Filter.mem_of_superset ((CIVLocalCutoff.cylinder_isOpen a b r).mem_nhds hq)
    (fun _ hz => mean_residual_eqOn_internalForce hu hp heq hz)

end Mettapedia.FluidDynamics.NavierStokes.CIVAngularSmooth
