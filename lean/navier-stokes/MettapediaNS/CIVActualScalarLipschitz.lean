import MettapediaNS.CIVRawScalarLipschitz
import MettapediaNS.CIVOriginalScalarResidual

/-!
# Original CIV geometry pays actual off-axis scalar Lipschitz bounds

The same supplied original-fluid representatives inherit both orders of
every mixed component derivative. On a fixed negative-time strip all
first- and second-derivative exponents lie between zero and two. Their
common bound therefore depends only on the assumed CIV constant and
the time margin. The quotient argument gives one spatial Lipschitz
constant on each fixed off-axis rectangle and its actual radial lift.
No uniform third derivative or global radial-energy representation is
assumed. The CIV constant remains an evolving-mean hypothesis, not an
initial-data reserve.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualScalarLipschitz

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVComponentRescaling CIVCirculation CIVCirculationComparison CIVPartialDiffusion
open CIVRawCirculationRescaling CIVRawPotentialVorticity CIVRawScalarLipschitz CIVPotentialLift
open CIVPrelimitComponentBounds CIVAngularEquation CIVAngularSmooth CIVOriginalScalarResidual
open scoped Topology ContDiff NNReal

/-- A finite common first/second derivative price on a fixed time strip.
C is the assumed bound on the original evolving angular mean. -/
def jetConstant (C b : ℝ) : ℝ := C * (1 + b ^ (-2 : ℝ))

theorem jetConstant_nonneg {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) :
    0 ≤ jetConstant C b := by unfold jetConstant; positivity

theorem first_exponent_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2)
    (i : Fin 3) (j : Fin 2) :
    0 ≤ componentWeight h i + spaceWeight h j / 2 ∧
      componentWeight h i + spaceWeight h j / 2 ≤ 2 := by
  unfold componentWeight spaceWeight
  split_ifs <;> constructor <;> linarith

theorem second_exponent_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2)
    (i : Fin 3) (j k : Fin 2) :
    0 ≤ componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2 ∧
      componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2 ≤ 2 := by
  unfold componentWeight spaceWeight
  split_ifs <;> constructor <;> linarith

theorem time_power_le_jetConstant {C b t γ : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (ht : t ≤ -b) (hγ0 : 0 ≤ γ) (hγ2 : γ ≤ 2) :
    C * (-t) ^ (-γ) ≤ jetConstant C b := by
  have hp : (-t) ^ (-γ) ≤ b ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hb (by linarith) (neg_nonpos.mpr hγ0)
  have hbnd : b ^ (-γ) ≤ 1 + b ^ (-2 : ℝ) := by
    by_cases hb1 : b ≤ 1
    · have hh : b ^ (-γ) ≤ b ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
    · have hp1 := Real.rpow_le_one_of_one_le_of_nonpos (not_le.mp hb1).le (neg_nonpos.mpr hγ0)
      exact hp1.trans (le_add_of_nonneg_right (Real.rpow_nonneg hb.le _))
  exact mul_le_mul_of_nonneg_left (hp.trans hbnd) hC

/-- Every actual normalized scalar has the same spatial Lipschitz
constant on a fixed off-axis lifted rectangle, eventually in the index
and uniformly over its negative-time strip. The producer consumes the
full original mean C2 bounds and neighbourhood agreement. -/
theorem actual_scalar_lipschitz_of_mean_germs
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ c : ℕ → ℝ} {h r M C : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (hbound : ∀ p : ProfilePoint,
      (p.1, pack p.2.1 0 p.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ p.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i p| ≤ C * (-p.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C)
    (hmatch : ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t,
        physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x)] meanVelocity (G n)) :
    ∀ T L b ρ : ℝ, 0 < b → 0 < ρ → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b),
      LipschitzOnWith (2 * jetConstant C b * (2 / ρ + 1 / ρ ^ 2)).toNNReal
        (fun y : LiftSpace => scalarObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n) (t, y))
        (radiusMap ⁻¹' (Icc ρ L ×ˢ Icc (-L) L)) := by
  intro T L b ρ hb hρ
  have hj := component_bounds_of_actual_mean_germs hu hbound hℓ hℓ0 hh hhhalf hmargin hc hmatch
    T L b hb
  have hsmall : ∀ᶠ n in atTop, ℓ n ≤ 1 :=
    (hℓ0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ h => h.le)
  filter_upwards [hj, hsmall] with n hn hn1 t ht
  let δ := (ℓ n) ^ (2 * h)
  let v := meanVelocity (G n)
  let V := scaled (ℓ n) δ (c n) (ℓ n) (component v 0)
  let W := scaled (ℓ n) δ (c n) (ℓ n * δ) (component v 2)
  have hv : ContDiff ℝ ∞ v := meanVelocity_contDiff (hG n)
  have hrot : ∀ q : SpaceTime, ∀ θ, v (q.1, SwirlBudget.rot θ q.2) = SwirlBudget.rot θ (v q) := by
    intro q θ
    exact AveragedSwirl.meanVel_rot ((hG n).continuous.comp
      (continuous_const.prodMk continuous_id)) θ q.2
  have hV : ContDiff ℝ ∞ V := scaled_smooth (CIVMeridianProfiles.component_smooth hv 0) _ _ _ _
  have hW : ContDiff ℝ ∞ W := scaled_smooth (CIVMeridianProfiles.component_smooth hv 2) _ _ _ _
  have hQ : ContDiff ℝ ∞ (scalar δ V W) := normalizedPotential_smooth hv hrot _ _ _
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (hℓ n).le _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one (hℓ n).le hn1 (by linarith)
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hbox {x : Plane} (hx : x ∈ Icc ρ L ×ˢ Icc (-L) L) : x ∈ box L :=
    ⟨⟨hρ.le.trans hx.1.1, hx.1.2⟩, hx.2⟩
  have hfirst (x : Plane) (hx : x ∈ Icc ρ L ×ˢ Icc (-L) L) (i : Fin 3) (j : Fin 2) :
      |directional (spaceDirection j)
        (scaled (ℓ n) δ (c n) ((ℓ n) ^ (2 * componentWeight h i)) (component v i)) (t, x)| ≤
          jetConstant C b := by
    have he := first_exponent_bounds hh.le hhhalf.le i j
    exact ((hn t ht x (hbox hx) i).2.1 j).trans
      (time_power_le_jetConstant hC hb ht.2 he.1 he.2)
  have hsecond (x : Plane) (hx : x ∈ Icc ρ L ×ˢ Icc (-L) L)
      (i : Fin 3) (j k : Fin 2) :
      |directional (spaceDirection j) (directional (spaceDirection k)
        (scaled (ℓ n) δ (c n) ((ℓ n) ^ (2 * componentWeight h i)) (component v i))) (t, x)| ≤
          jetConstant C b := by
    have he := second_exponent_bounds hh.le hhhalf.le i j k
    exact ((hn t ht x (hbox hx) i).2.2 j k).trans
      (time_power_le_jetConstant hC hb ht.2 he.1 he.2)
  have hlip := scalar_rectangle_lipschitz hV hW hQ hδ2 hρ (jetConstant_nonneg hC hb)
    (by
      intro x hx j
      constructor
      · simpa only [component_amplitude (hℓ n) h 0, ite_true] using hfirst x hx 0 j
      · simpa only [component_amplitude (hℓ n) h 2, show (2 : Fin 3) ≠ 0 by decide, ite_false]
          using hfirst x hx 2 j)
    (by
      intro x hx j k
      constructor
      · simpa only [component_amplitude (hℓ n) h 0, ite_true] using hsecond x hx 0 j k
      · simpa only [component_amplitude (hℓ n) h 2, show (2 : Fin 3) ≠ 0 by decide, ite_false]
          using hsecond x hx 2 j k)
  exact rawLift_lipschitz_of_rectangle hlip

end Mettapedia.FluidDynamics.NavierStokes.CIVActualScalarLipschitz
