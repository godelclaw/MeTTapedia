import MettapediaNS.CIVPressureGauge
import MettapediaNS.CIVLocalCutoff
import MettapediaNS.CIVAngularLocal

/-!
# A smooth local pressure for the same classical fluid

The pressure minus its centre value is jointly smooth on a preterminal
cylinder when the same velocity is smooth there and satisfies the actual
unforced equation with a pressure spatially C1 on each slice. Compact
smooth extensions construct the local witnesses; no equation is imposed
outside their agreement regions.

This gauge is used for classical interior derivative estimates only. Its
terminal Lp norm and suitable-solution predicate are not asserted or needed
by that use. The original pressure retains those separate obligations.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalPressureGauge

open Set Filter Function Metric
open _root_.NavierStokes.ProblemStatement
open SwirlBudget CIVAngularEquation CIVAngularSmooth CIVPressureGauge
open scoped Topology ContDiff

def centeredPressure (p : PressureField) : PressureField :=
  fun q => p q - p (q.1, 0)

/-- A spatially constant time gauge changes no pressure gradient. No time
regularity or bound for the centre value is assumed. -/
theorem centeredPressure_gradient (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient (centeredPressure p) t x = pressureGradient p t x := by
  simp only [pressureGradient, centeredPressure, fderiv_sub_const]

theorem centeredPressure_residual (u : VelocityField) (p : PressureField)
    (t : ℝ) (x : Space) :
    navierStokesResidual u (centeredPressure p) t x = navierStokesResidual u p t x := by
  simp only [navierStokesResidual, centeredPressure_gradient]

/-- The original local equation supplies a smooth pressure gauge on its
entire open cylinder. Smoothness through the terminal time is not claimed. -/
theorem centeredPressure_contDiffOn_cylinder
    {u : VelocityField} {p : PressureField} {a b r : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (hp : ∀ t ∈ Ioo a b,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p t y = 0) :
    ContDiffOn ℝ ∞ (centeredPressure p) (CIVLocalCutoff.cylinder a b r) := by
  intro q hq
  let α := (a + q.1) / 2
  let β := (q.1 + b) / 2
  let ρ := (‖q.2‖ + r) / 2
  have hx : ‖q.2‖ < r := mem_ball_zero_iff.mp hq.2
  have ha : a < α := by dsimp [α]; linarith [hq.1.1]
  have hab : α < β := by dsimp [α, β]; linarith [hq.1.1, hq.1.2]
  have hb : β < b := by dsimp [β]; linarith [hq.1.2]
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg q.2]
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hqI : q ∈ CIVLocalCutoff.cylinder α β ρ := by
    refine ⟨⟨?_, ?_⟩, mem_ball_zero_iff.mpr ?_⟩
    · dsimp [α]; linarith [hq.1.1]
    · dsimp [β]; linarith [hq.1.2]
    · dsimp [ρ]; linarith
  obtain ⟨Ω, ho, hi, hs, _, g, hg, he⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hρ hρr
  have hsub : CIVLocalCutoff.cylinder α β ρ ⊆ Ω := by
    intro z hz
    exact hi ⟨⟨hz.1.1.le, hz.1.2.le⟩, ball_subset_closedBall hz.2⟩
  have hgp : ∀ z ∈ CIVLocalCutoff.cylinder α β ρ,
      canonicalPressure g z = centeredPressure p z := by
    intro z hz
    have hzorig := hs (hsub hz)
    apply canonicalPressure_eq_sub hg ((hp z.1 hzorig.1).mono (ball_subset_ball hρr.le))
    · intro y hy
      have hzΩ := hsub (show (z.1, y) ∈ CIVLocalCutoff.cylinder α β ρ from ⟨hz.1, hy⟩)
      have hev : u =ᶠ[𝓝 (z.1, y)] g :=
        Filter.mem_of_superset (ho.mem_nhds hzΩ) (fun w hw => he hw)
      rw [← CIVAngularLocal.residual_congr_of_eventuallyEq hev Filter.EventuallyEq.rfl]
      exact heq z.1 hzorig.1 y (ball_subset_ball hρr.le hy)
    · exact hz.2
  have hevent : centeredPressure p =ᶠ[𝓝 q] canonicalPressure g :=
    Filter.mem_of_superset ((CIVLocalCutoff.cylinder_isOpen α β ρ).mem_nhds hqI)
      (fun z hz => (hgp z hz).symm)
  exact ((canonicalPressure_smooth hg).contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalPressureGauge
