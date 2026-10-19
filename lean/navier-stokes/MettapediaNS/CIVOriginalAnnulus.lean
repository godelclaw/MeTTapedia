import MettapediaNS.CIVCoordinateMomentum

/-!
# The original fluid's uniform annular derivative bound

The surrounding annulus is selected using the original suitable pressure
and terminal energy. The smooth centred pressure supplies only the classical
equation used by Serrin's three interior levels. Both stages use the same
actual velocity. The resulting constant bounds the physical velocity and
its operator derivative on a smaller closed annulus, up to the terminal time.
Viscosity is one.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVOriginalAnnulus

open Set Filter Function Metric
open CKN.Foundation.Parabolic
open _root_.NavierStokes.ProblemStatement
open CIVCoordinateGradient CIVCoordinateMomentum CIVClassicalAnnulus
open scoped Topology ContDiff

/-- The actual unforced suitable fluid supplies its own uniform annular C1
price. This constant is produced after the fluid and selected outer radius;
it is not a principal absorption threshold. No bound on the centred pressure
or suitability of that auxiliary gauge is assumed. -/
theorem original_unforced_annulus_C1_bound
    {u : VelocityField} {p : PressureField} {q r : ℝ}
    {D : ParabolicPoint → Fin 3 → Vec3}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1))
    (hp : ∀ t ∈ Ioo (-1 : ℝ) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) 1))
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      navierStokesResidual u p t x = 0)
    (hdiv : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      spatialDivergence u t x = 0)
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) q
      (nativeVelocity u) D (nativePressure p) 0)
    (henergy : CIV.GlobalEnergyClass (nativeVelocity u) D (nativePressure p))
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ ρ R a K : ℝ, 0 < ρ ∧ ρ < R ∧ R < r ∧ a ∈ Ioo (-1 : ℝ) 0 ∧ 0 ≤ K ∧
      ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
        ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K := by
  have hcl := native_classical_of_original hu hp heq hdiv
  obtain ⟨ρ, R, a, K, hρ, hρR, hRr, ha, hK, hbound⟩ :=
    unforced_suitable_closed_annulus_C1 hsol henergy hcl (by norm_num : (0 : ℝ) ≤ 0) hr hr1
  refine ⟨ρ, R, a, K, hρ, hρR, hRr, ha, hK, ?_⟩
  intro t ht x hx
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx.1
  have hxρ : ρ ≤ ‖x‖ := le_of_not_gt (fun h => hx.2 (mem_ball_zero_iff.mpr h))
  let ξ := spatialChart x
  have hback : (WithLp.toLp 2 ξ : Space) = x := rfl
  have hnorm : vec3EuclideanNorm ξ = ‖x‖ := by rw [vec3EuclideanNorm_eq_l2, hback]
  have hn := hbound ξ (by rwa [hnorm]) (by rwa [hnorm]) t ht
  have htunit : t ∈ Ioo (-1 : ℝ) 0 := ⟨ha.1.trans_le ht.1, ht.2⟩
  have hxunit : x ∈ ball (0 : Space) 1 :=
    mem_ball_zero_iff.mpr (hxR.trans_lt (hRr.trans hr1))
  have hs : ContDiffOn ℝ ∞ (fun y : Space => u (t, y)) (ball (0 : Space) 1) :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => ⟨htunit, hy⟩)
  have hd := (hs.contDiffAt (isOpen_ball.mem_nhds hxunit)).differentiableAt (by simp)
  constructor
  · simpa only [native_velocity_norm, physicalPoint, hback] using hn.1
  · have hi := derivative_norm_le_velSum1 (x := ξ) (by simpa only [hback] using hd)
    exact (show ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤
      CIV.velSum1 (nativeVelocity u) (ξ, t) by simpa only [hback, spatialDerivative] using hi).trans hn.2

end Mettapedia.FluidDynamics.NavierStokes.CIVOriginalAnnulus
