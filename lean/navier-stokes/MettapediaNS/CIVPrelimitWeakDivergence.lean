import MettapediaNS.CIVRawWeakDivergence
import MettapediaNS.CIVOriginalScalarResidual

/-!
# Original-fluid weak divergence for the actual prelimit observations

The same exhausting family used by the scalar residual has the true
localized weak-divergence identity on every eventual negative-time
cylinder. A single index prefix precedes all spatial times and compact
C1 tests in that cylinder. The identity retains d=-2B=2V/R and does not
claim that a representative is incompressible outside its original-fluid
agreement region. No momentum equation or force estimate is needed for
this consequence of the original incompressibility and common germs.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitWeakDivergence

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open CIVPotentialLift CIVCirculation CIVCirculationComparison CIVComponentRescaling
open CIVAngularEquation CIVAngularSmooth CIVRawScalarSources CIVRawPotentialVorticity
open CIVRawLiftEquation CIVActualMeanWeakEquation CIVActualPotentialEquation
open CIVRawPotentialRescaling CIVPrelimitExtensions CIVRawWeakDivergence
open CIVOriginalScalarResidual CIVLiftedWeakEquation
open scoped Topology ContDiff

/-- The spatial weak-divergence pairing of the SAME actual drift and
trace used in the complete scalar residual. -/
def spatialPairing (g : VelocityField) (ℓ δ c t : ℝ) (φ : LiftSpace → ℝ) :
    LiftSpace → ℝ :=
  divergencePair (fun y => driftObservation g ℓ δ c (t, y))
    (fun y => divergenceObservation g ℓ δ c (t, y)) φ

/-- A genuine space-time test observes the same spatial drift and trace. -/
def jointPairing (g : VelocityField) (ℓ δ c : ℝ) (Φ : ℝ × LiftSpace → ℝ)
    (p : ℝ × LiftSpace) : ℝ :=
  fderiv ℝ Φ p (0, driftObservation g ℓ δ c p) + Φ p * divergenceObservation g ℓ δ c p

theorem jointPairing_zero {Φ : ℝ × LiftSpace → ℝ} {p : ℝ × LiftSpace}
    (hp : p ∉ tsupport Φ) (g : VelocityField) (ℓ δ c : ℝ) :
    jointPairing g ℓ δ c Φ p = 0 := by
  simp only [jointPairing, image_eq_zero_of_notMem_tsupport hp,
    fderiv_of_notMem_tsupport ℝ hp, _root_.zero_apply, zero_mul, zero_add]

theorem jointPairing_integrable {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    (ℓ δ c : ℝ) {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hc : HasCompactSupport Φ) : Integrable (jointPairing g ℓ δ c Φ) volume := by
  have hcont : Continuous (jointPairing g ℓ δ c Φ) :=
    ((hΦ.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const.prodMk (driftObservation_continuous hg ℓ δ c))).add
      (hΦ.continuous.mul (divergenceObservation_continuous hg ℓ δ c))
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
  intro p hp
  by_contra hn
  exact hp (jointPairing_zero hn g ℓ δ c)

private theorem slice_support (Φ : ℝ × LiftSpace → ℝ) (t : ℝ) :
    tsupport (fun y => Φ (t, y)) ⊆ {y | (t, y) ∈ tsupport Φ} := by
  refine closure_minimal (fun y hy => subset_tsupport Φ hy)
    ((isClosed_tsupport Φ).preimage (continuous_const.prodMk continuous_id))

/-- Local spatial identities give the actual space-time identity by
Fubini. Compact C1 tests are retained, including their time dependence. -/
theorem joint_integral_of_spatial_identities {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    (ℓ δ c : ℝ) {J : Set ℝ} {K : Set LiftSpace}
    (hsp : ∀ t ∈ J, ∀ φ : LiftSpace → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ K →
      Integrable (spatialPairing g ℓ δ c t φ) volume ∧
        (∫ y, spatialPairing g ℓ δ c t φ y) = 0)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ)
    (hs : tsupport Φ ⊆ J ×ˢ K) :
    Integrable (jointPairing g ℓ δ c Φ) volume ∧
      (∫ p, jointPairing g ℓ δ c Φ p) = 0 := by
  have hi := jointPairing_integrable hg ℓ δ c hΦ hc
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod,
    integral_prod _ (by simpa only [Measure.volume_eq_prod] using hi)]
  have hz (t : ℝ) : (∫ y, jointPairing g ℓ δ c Φ (t, y)) = 0 := by
    by_cases ht : t ∈ J
    · have hcSlice : HasCompactSupport (fun y => Φ (t, y)) := by
        apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd)
        intro y hy
        exact ⟨(t, y), slice_support Φ t (subset_tsupport _ hy), rfl⟩
      have hslice := hsp t ht (fun y => Φ (t, y))
        (hΦ.comp (contDiff_const.prodMk contDiff_id)) hcSlice
        (fun y hy => (hs (slice_support Φ t hy)).2)
      calc
        _ = ∫ y, spatialPairing g ℓ δ c t (fun x => Φ (t, x)) y := by
          apply integral_congr_ae
          exact Eventually.of_forall fun y => by
            change fderiv ℝ Φ (t, y) (0, driftObservation g ℓ δ c (t, y)) + _ =
              fderiv ℝ (fun x => Φ (t, x)) y (driftObservation g ℓ δ c (t, y)) + _
            rw [space_derivative hΦ]
        _ = 0 := hslice.2
    · apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun y => jointPairing_zero
        (fun h => ht (hs h).1) g ℓ δ c
  simp_rw [hz]
  simp

/-- The derivative-defined trace is a genuine weak divergence through
the axis wherever this mean is physically incompressible. -/
theorem actual_mean_integral_eq_zero {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ c t : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0)
    {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hdiv : ∀ y ∈ tsupport φ, 0 < ‖y.1‖ →
      spatialDivergence (meanVelocity g) (ℓ ^ 2 * t)
        (physicalSample ℓ δ c (‖y.1‖, y.2)) = 0) :
    Integrable (spatialPairing g ℓ δ c t φ) volume ∧
      (∫ y, spatialPairing g ℓ δ c t φ y) = 0 := by
  let v := meanVelocity g
  have hv : ContDiff ℝ ∞ v := meanVelocity_contDiff hg
  have hrot : ∀ q : SpaceTime, ∀ θ,
      v (q.1, SwirlBudget.rot θ q.2) = SwirlBudget.rot θ (v q) := by
    intro q θ
    exact AveragedSwirl.meanVel_rot (hg.continuous.comp
      (continuous_const.prodMk continuous_id)) θ q.2
  let B := normalizedRadial v ℓ δ c
  let W := normalizedAxial v ℓ δ c
  have hB : ContDiff ℝ ∞ B := normalizedRadial_smooth hv hrot ℓ δ c
  have hW : ContDiff ℝ ∞ W := normalizedAxial_smooth hv ℓ δ c
  have hd : Continuous (fun y : LiftSpace => -2 * rawLift B (t, y)) :=
    continuous_const.mul ((rawLift_continuous hB.continuous).comp
      (continuous_const.prodMk continuous_id))
  apply integral_eq_zero hB hW t hd hφ hc
  intro y hy hR
  apply rawDivergence_of_incompressible
  rw [normalizedRadial_velocity hv hrot ℓ δ c]
  change CIVActualMeridianMomentum.meridianDivergence
    (scaled ℓ δ c ℓ (component v 0)) (scaled ℓ δ c (ℓ * δ) (component v 2))
      (t, (‖y.1‖, y.2)) = 0
  rw [normalized_meridianDivergence_eq_actual hv hrot hℓ hδ (ne_of_gt hR),
    hdiv y hy hR, mul_zero]

/-- Actual local incompressibility supplies the identity for every
compact C1 spatial test through the axis. The SAME original-fluid
family is retained, and the eventual prefix is independent of the test
and the time in the fixed cylinder. -/
theorem weak_divergence_of_actual_extensions
    {u : VelocityField} {G : ℕ → VelocityField} {Ω : ℕ → Set SpaceTime}
    {ℓ δ c : ℕ → ℝ} {r M : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hdiv : ∀ q ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r,
      spatialDivergence u q.1 q.2 = 0)
    (hdata : ∀ n, ContDiff ℝ ∞ (G n) ∧ IsOpen (Ω n) ∧
      Ω n ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
      (∀ q ∈ Ω n, ∀ θ, (q.1, SwirlBudget.rot θ q.2) ∈ Ω n) ∧ EqOn u (G n) (Ω n) ∧
      ((ℓ n) ^ 4 < r ^ 2 / 2 →
        Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ((M + r) / 2) ⊆ Ω n))
    (hcover : ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
        ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x) ∈ Ω n)
    (hℓ : ∀ n, 0 < ℓ n) (hδ : ∀ n, 0 < δ n) :
    ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      (∀ t ∈ Icc (-T) (-b), ∀ φ : LiftSpace → ℝ,
        ContDiff ℝ 1 φ → HasCompactSupport φ →
        (∀ y ∈ tsupport φ, (‖y.1‖, y.2) ∈ box L) →
        Integrable (spatialPairing (G n) (ℓ n) (δ n) (c n) t φ) volume ∧
          (∫ y, spatialPairing (G n) (ℓ n) (δ n) (c n) t φ y) = 0) ∧
      (∀ Φ : ℝ × LiftSpace → ℝ, ContDiff ℝ 1 Φ → HasCompactSupport Φ →
        (∀ p ∈ tsupport Φ, p.1 ∈ Icc (-T) (-b) ∧ (‖p.2.1‖, p.2.2) ∈ box L) →
        Integrable (jointPairing (G n) (ℓ n) (δ n) (c n) Φ) volume ∧
          (∫ p, jointPairing (G n) (ℓ n) (δ n) (c n) Φ p) = 0) := by
  intro T L b hb
  filter_upwards [hcover T L b hb] with n hn
  have hsp : ∀ t ∈ Icc (-T) (-b), ∀ φ : LiftSpace → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ y ∈ tsupport φ, (‖y.1‖, y.2) ∈ box L) →
      Integrable (spatialPairing (G n) (ℓ n) (δ n) (c n) t φ) volume ∧
        (∫ y, spatialPairing (G n) (ℓ n) (δ n) (c n) t φ y) = 0 := by
    intro t ht φ hφ hφc hs
    apply actual_mean_integral_eq_zero (hdata n).1 (ne_of_gt (hℓ n))
      (ne_of_gt (hδ n)) hφ hφc
    intro y hy _hR
    let q : SpaceTime := ((ℓ n) ^ 2 * t,
      physicalSample (ℓ n) (δ n) (c n) (‖y.1‖, y.2))
    have hqΩ : q ∈ Ω n := hn t ht (‖y.1‖, y.2) (hs y hy)
    have hq : q ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r := (hdata n).2.2.1 hqΩ
    have hmatch := mean_force_germs_of_extension (hdata n).2.1
      (hdata n).2.2.2.1 (hdata n).2.2.2.2.1 hqΩ
    have hd : spatialDivergence (meanVelocity u) q.1 q.2 = 0 :=
      CIVAngularLocal.mean_incompressible_on_cylinder (hu.of_le (by simp)) hq.1
        (mem_ball_zero_iff.mp hq.2) (fun z hz => hdiv (q.1, z) ⟨hq.1, hz⟩)
    exact (CIVAngularLocal.divergence_congr_of_eventuallyEq hmatch.2.1).symm.trans hd
  refine ⟨hsp, ?_⟩
  intro Φ hΦ hc hs
  exact joint_integral_of_spatial_identities (hdata n).1 (ℓ n) (δ n) (c n)
    (J := Icc (-T) (-b)) (K := {y : LiftSpace | (‖y.1‖, y.2) ∈ box L})
    hsp hΦ hc hs

end Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitWeakDivergence
