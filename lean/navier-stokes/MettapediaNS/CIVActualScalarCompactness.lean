import MettapediaNS.CIVActualScalarLipschitz
import MettapediaNS.CIVRawScalarCompactness
import MettapediaNS.CIVPrelimitPotentialEquation
import MettapediaNS.CIVActualCurlForceLimit
import MettapediaNS.CIVRawScalarAxisLimit

/-!
# Compactness of the actual original-fluid scalar

Original angular-mean C2 bounds and the actual unforced equation supply
every local input of scalar extraction. The same exhausting family
provides the scalar, drift, trace, swirl and internally generated force.
A common constructed coordinate extension is used on each observation
ball. Its derivatives are not uniformly bounded as the ball approaches
the axis. One actual scalar subsequence works on every compact subset
of the off-axis ancient domain up to a fixed negative terminal time.
The same limit is an L2 test through the axis, and every positive integer
error moment vanishes on compact sets there. Construction of compatible
weak drift limits and identification of the limiting equation remain
separate from this extraction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualScalarCompactness

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVCirculationComparison CIVComponentRescaling CIVPartialDiffusion
open CIVRawCirculationRescaling CIVRawPotentialVorticity CIVRawScalarSources
open CIVRawScalarLipschitz CIVActualScalarLipschitz CIVRawScalarCompactness
open CIVRawLiftEquation CIVPotentialLift CIVActualPotentialEquation
open CIVActualMeanWeakEquation CIVSwirlAxisBound
open CIVRawPotentialRescaling CIVRawCurlForce CIVActualCurlForceLimit CIVActualLiftBounds
open CIVAngularEquation CIVAngularSmooth CIVPrelimitExtensions CIVPrelimitComponentBounds
open CIVPrelimitPotentialEquation CIVScalarCompactness CIVOriginalScalarResidual
open CIVScalarAxisLimit (zeroExtension)
open scoped Topology ContDiff NNReal

private theorem mean_equivariant {g : VelocityField} (hg : ContDiff ℝ ∞ g) :
    ∀ q : SpaceTime, ∀ θ,
      meanVelocity g (q.1, SwirlBudget.rot θ q.2) = SwirlBudget.rot θ (meanVelocity g q) := by
  intro q θ
  exact AveragedSwirl.meanVel_rot (hg.continuous.comp
    (continuous_const.prodMk continuous_id)) θ q.2

private theorem observation_ball (x : LiftSpace) (hx : x.1 ≠ 0) :
    ∃ ρ ρ₀ a L : ℝ, 0 < ρ ∧ 0 < ρ₀ ∧ 0 < a ∧
      ∀ y ∈ closedBall x ρ,
        (‖y.1‖, y.2) ∈ Icc ρ₀ L ×ˢ Icc (-L) L ∧ a < ‖y.1‖ ^ 2 / 2 := by
  let R := ‖x.1‖
  have hR : 0 < R := norm_pos_iff.mpr hx
  let ρ := R / 4
  let L := ‖x‖ + ρ + 1
  refine ⟨ρ, R / 2, R ^ 2 / 16, L, by dsimp [ρ]; positivity, by positivity,
    by positivity, ?_⟩
  intro y hy
  have hdist : ‖y - x‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hr : |‖y.1‖ - R| ≤ ρ :=
    (abs_norm_sub_norm_le y.1 x.1).trans ((norm_fst_le (y - x)).trans hdist)
  have hlow : R / 2 ≤ ‖y.1‖ := by
    have hh := (abs_le.mp hr).1
    dsimp [ρ] at hh
    linarith
  have hnorm : ‖y‖ ≤ L := by
    calc
      _ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ ρ + ‖x‖ := by linarith
      _ ≤ L := by dsimp [L]; linarith
  have hz : |y.2| ≤ L := by simpa only [Real.norm_eq_abs] using (norm_snd_le y).trans hnorm
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ R / 2) hlow 2
  refine ⟨⟨⟨hlow, (norm_fst_le y).trans hnorm⟩, abs_le.mp hz⟩, ?_⟩
  nlinarith [sq_pos_of_pos hR]

private theorem swirl_abs_le {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ q : SpaceTime, ∀ θ, v (q.1, SwirlBudget.rot θ q.2) = SwirlBudget.rot θ (v q))
    (ℓ δ c : ℝ) {t R Z L D : ℝ} (hR : R ∈ Icc 0 L)
    (hderiv : ∀ r ∈ Icc 0 L, |directional (spaceDirection 0)
      (scaled ℓ δ c (ℓ * δ) (component v 1)) (t, (r, Z))| ≤ D) :
    |swirlCoefficient v ℓ δ c (t, (R, Z))| ≤ D := by
  apply abs_axisQuotient_le hR _
    (fun _ _ => (scaled_smooth (CIVMeridianProfiles.component_smooth hv 1) ℓ δ c (ℓ * δ)).differentiable
      (by simp) _) hderiv
  rw [component_reconstruction hv hrot 1 (by decide)]
  simp only [scaled, sample, mul_zero, zero_mul]

/-- Actual original-fluid compactness, without independent scalar or
force hypotheses or a global energy-coordinate representation. One
subsequence observes the SAME actual scalar on every compact subset of
the off-axis ancient domain, including its fixed negative terminal time.
Its local L2 membership and every positive error moment through the axis
are concluded for this same subsequence and scalar limit. -/
theorem actual_scalar_compactness_of_extensions
    {u : VelocityField} {p : PressureField} {G : ℕ → VelocityField} {Ω : ℕ → Set SpaceTime}
    {ℓ c : ℕ → ℝ} {r M C h ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hdiv : ∀ q ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u q.1 q.2 = 0)
    (hE : ∀ᵐ q ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u q ≤ ε)
    (hε : 0 ≤ ε)
    (hbound : ∀ q : ProfilePoint,
      (q.1, pack q.2.1 0 q.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ q.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i q| ≤ C * (-q.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) q| ≤
        C * (-q.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) q| ≤
        C * (-q.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hdata : ∀ n, ContDiff ℝ ∞ (G n) ∧ IsOpen (Ω n) ∧
      Ω n ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
      (∀ q ∈ Ω n, ∀ θ, (q.1, SwirlBudget.rot θ q.2) ∈ Ω n) ∧ EqOn u (G n) (Ω n) ∧
      ((ℓ n) ^ 4 < r ^ 2 / 2 →
        Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ((M + r) / 2) ⊆ Ω n))
    (hcover : ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      ((ℓ n) ^ 2 * t, physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x) ∈ Ω n)
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C) (T : ℝ) (hT : T < 0) :
    ∃ q : C(AncientDomain T, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ K, IsCompact K → TendstoUniformlyOn
        (fun n z => scalarObservation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h)) (c (σ n)) z.1)
        q atTop K) ∧
      ∀ K : Set (ℝ × LiftSpace), IsCompact K → (∀ z ∈ K, z.1 ≤ T) →
        MemLp (zeroExtension q) 2 (volume.restrict K) ∧
        ∀ m : ℕ, m ≠ 0 → Tendsto (fun n => ∫ z in K,
          |scalarObservation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h)) (c (σ n)) z -
            zeroExtension q z| ^ m) atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
  let v : ℕ → VelocityField := fun n => meanVelocity (G n)
  let B : ℕ → Profile := fun n => normalizedRadial (v n) (ℓ n) (δ n) (c n)
  let A : ℕ → Profile := fun n => swirlCoefficient (v n) (ℓ n) (δ n) (c n)
  let W : ℕ → Profile := fun n => normalizedAxial (v n) (ℓ n) (δ n) (c n)
  let Q : ℕ → Profile := fun n => normalizedPotential (v n) (ℓ n) (δ n) (c n)
  let F : ℕ → VelocityField := fun n => internalForce (G n)
  let Bf : ℕ → Profile := fun n => radialForce (F n) (ℓ n) (δ n) (c n)
  let Uf : ℕ → Profile := fun n => axialForce (F n) (ℓ n) (δ n) (c n)
  have hG : ∀ n, ContDiff ℝ ∞ (G n) := fun n => (hdata n).1
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) := meanVelocity_contDiff (hG n)
  have hrot (n : ℕ) := mean_equivariant (hG n)
  have hB (n : ℕ) : ContDiff ℝ ∞ (B n) := normalizedRadial_smooth (hv n) (hrot n) _ _ _
  have hA (n : ℕ) : ContDiff ℝ ∞ (A n) := swirlCoefficient_smooth (hv n) (hrot n) (ne_of_gt (hℓ n))
  have hW (n : ℕ) : ContDiff ℝ ∞ (W n) := normalizedAxial_smooth (hv n) _ _ _
  have hQ (n : ℕ) : ContDiff ℝ ∞ (Q n) := normalizedPotential_smooth (hv n) (hrot n) _ _ _
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) := internalForce_smooth (hG n)
  have hFrot (n : ℕ) := internalForce_equivariant (hG n)
  have hBf (n : ℕ) : ContDiff ℝ ∞ (Bf n) :=
    scaled_smooth (radialCoefficient_smooth (hF n) (hFrot n)) _ _ _ _
  have hUf (n : ℕ) : ContDiff ℝ ∞ (Uf n) :=
    scaled_smooth (CIVMeridianProfiles.component_smooth (hF n) 2) _ _ _ _
  have hδ (n : ℕ) : 0 < δ n := Real.rpow_pos_of_pos (hℓ n) _
  have hscales := CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf
  have hmatch : ∀ S L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-S) (-b), ∀ x ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)] v n := by
    intro S L b hb
    filter_upwards [hcover S L b hb] with n hn t ht x hx
    exact (mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
      (hdata n).2.2.2.2.1 (hn t ht x hx)).2.1
  have hgeom := bounds_of_actual_mean_germs hu hG hbound hℓ hℓ0 hh hhhalf hmargin hc hC hmatch
  have hlips := actual_scalar_lipschitz_of_mean_germs hu hG hbound hℓ hℓ0 hh hhhalf hmargin hc hC hmatch
  have hcomp := component_bounds_of_actual_mean_germs hu hbound hℓ hℓ0 hh hhhalf hmargin hc hmatch
  have hJ := equation_and_force_price_of_actual_extensions hu hp heq hdiv hE hε hdata hcover
    hℓ hδ hℓ0 hscales.2 hmargin hc
  have hsmall : ∀ᶠ n in atTop, δ n ^ 2 ≤ 1 := by
    filter_upwards [hℓ0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have hd := Real.rpow_le_one (hℓ n).le hn.le (by linarith : 0 ≤ 2 * h)
    have hpδ := (hδ n).le
    change δ n ≤ 1 at hd
    nlinarith
  have hcompact : ∃ q : C(AncientDomain T, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ K, IsCompact K → TendstoUniformlyOn (fun n z => rawLift (Q (σ n)) z.1) q atTop K := by
    apply exists_raw_subsequence_of_local_extensions T hB hA hW hQ hBf hUf (fun n => (hδ n).le)
    intro z
    obtain ⟨ρ, ρ₀, a, L, hρ, hρ₀, ha, hball⟩ := observation_ball z.1.2 z.2.2
    let b := -T
    have hb : 0 < b := neg_pos.mpr hT
    have htime {t : ℝ} (ht : t ∈ Icc (z.1.1 - 1) T) : t ∈ Icc (-(1 - z.1.1)) (-b) := by
      constructor <;> dsimp [b] <;> linarith [ht.1, ht.2]
    have hbox (y : LiftSpace) (hy : y ∈ closedBall z.1.2 ρ) : (‖y.1‖, y.2) ∈ box L :=
      ⟨⟨hρ₀.le.trans (hball y hy).1.1.1, (hball y hy).1.1.2⟩, (hball y hy).1.2⟩
    have hR (y : LiftSpace) (hy : y ∈ closedBall z.1.2 ρ) : 0 < ‖y.1‖ :=
      hρ₀.trans_le (hball y hy).1.1.1
    have hAll := (hgeom (1 - z.1.1) L b hb).and
      ((hlips (1 - z.1.1) L b ρ₀ hb hρ₀).and
        ((hcomp (1 - z.1.1) L b hb).and ((hJ (1 - z.1.1) L b hb).and hsmall)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hAll
    have hn (n : ℕ) := hN (N + n) (Nat.le_add_right N n)
    let D := jetConstant C b
    let Cq := (coefficientBound C h b).toNNReal
    let Sq := (D ^ 2).toNNReal
    let Kf := (ε ^ 2 / (b * Real.sqrt b)).toNNReal
    let Lq := (2 * D * (2 / ρ₀ + 1 / ρ₀ ^ 2)).toNNReal
    have hswirl (n : ℕ) (t : ℝ) (ht : t ∈ Icc (z.1.1 - 1) T)
        (y : LiftSpace) (hy : y ∈ closedBall z.1.2 ρ) : |rawLift (A (N + n)) (t, y)| ≤ D := by
      apply swirl_abs_le (hv (N + n)) (hrot (N + n)) (ℓ (N + n)) (δ (N + n)) (c (N + n)) (hbox y hy).1
      intro R hR'
      have hh' := ((hn n).2.2.1 t (htime ht) (R, y.2) ⟨hR', (hbox y hy).2⟩ 1).2.1 0
      rw [component_amplitude (hℓ (N + n)) h 1] at hh'
      simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false] at hh'
      have hg := first_exponent_bounds hh.le hhhalf.le 1 0
      exact hh'.trans (time_power_le_jetConstant hC hb (htime ht).2 hg.1 hg.2)
    have hrawdiv (n : ℕ) (t : ℝ) (ht : t ∈ Icc (z.1.1 - 1) T)
        (y : LiftSpace) (hy : y ∈ closedBall z.1.2 ρ) :
        rawDivergence (B (N + n)) (W (N + n)) (t, y) = -2 * rawLift (B (N + n)) (t, y) := by
      apply rawDivergence_of_incompressible
      rw [normalizedRadial_velocity (hv (N + n)) (hrot (N + n))]
      exact ((hn n).2.2.2.1 t (htime ht) (‖y.1‖, y.2) (hbox y hy) (hR y hy)).2.1
    have hamp (n : ℕ) (t : ℝ) (ht : t ∈ Icc (z.1.1 - 1) T)
        (y : LiftSpace) (hy : y ∈ closedBall z.1.2 ρ) :
        ‖y.1‖ * |rawLift (Bf (N + n)) (t, y)| ≤ Kf ∧
          |rawLift (Uf (N + n)) (t, y)| ≤ δ (N + n) * Kf := by
      have hprice := ((hn n).2.2.2.1 t (htime ht) (‖y.1‖, y.2) (hbox y hy) (hR y hy)).2.2
      exact force_amplitudes (hF (N + n)) (hFrot (N + n)) (hℓ (N + n)).le (hδ (N + n)).le
        (t, (‖y.1‖, y.2)) (norm_nonneg _) (hprice.trans (Real.le_coe_toNNReal _))
    refine ⟨N, a, ha, ρ, hρ, fun y hy => (hball y hy).2, ?_⟩
    apply local_force_bounds_of_raw_fields
      (fun n => hB (N + n)) (fun n => hA (N + n)) (fun n => hW (N + n))
      (fun n => hQ (N + n)) (fun n => hBf (N + n)) (fun n => hUf (N + n))
      ha (fun y hy => (hball y hy).2) Cq Cq Cq 1 Sq Kf Lq
      (fun n => (hn n).2.2.2.2)
    · intro n t ht
      exact ((hn n).2.1 t (htime ht)).mono (fun y hy => (hball y hy).1)
    · intro n t ht y hy
      exact ((hn n).1 (t, y) (htime ht) (hbox y hy)).1.trans (Real.le_coe_toNNReal _)
    · intro n t ht y hy
      exact ((hn n).1 (t, y) (htime ht) (hbox y hy)).2.1.trans (Real.le_coe_toNNReal _)
    · intro n t ht y hy
      rw [hrawdiv n t ht y hy]
      exact ((hn n).1 (t, y) (htime ht) (hbox y hy)).2.2.trans (Real.le_coe_toNNReal _)
    · intro n t ht y hy
      rw [abs_of_nonneg (sq_nonneg _)]
      have hs := pow_le_pow_left₀ (abs_nonneg _) (hswirl n t ht y hy) 2
      have hs' : rawLift (A (N + n)) (t, y) ^ 2 ≤ D ^ 2 := by simpa only [sq_abs] using hs
      exact hs'.trans (Real.le_coe_toNNReal _)
    · intro n t ht y hy
      exact (hamp n t ht y hy).1
    · intro n t ht y hy
      exact (hamp n t ht y hy).2
    · intro n t ht y hy
      rw [normalizedRadial_velocity (hv (N + n)) (hrot (N + n)),
        rawSource_eq_curl (hF (N + n)) (hFrot (N + n)) (ne_of_gt (hℓ (N + n)))
          (ne_of_gt (hδ (N + n))) (ne_of_gt (hR y hy))]
      exact ((hn n).2.2.2.1 t (htime ht) (‖y.1‖, y.2) (hbox y hy) (hR y hy)).1

  obtain ⟨q, σ, hσ, hlim⟩ := hcompact
  refine ⟨q, σ, hσ, hlim, ?_⟩
  intro K hK hKT
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun z : ℝ × LiftSpace => z)).continuousOn
  let L : ℝ := max R 0 + 1
  have hnorm (z : ℝ × LiftSpace) (hz : z ∈ K) : ‖z‖ ≤ L :=
    (hR z hz).trans (by dsimp [L]; linarith [le_max_left R 0])
  have htime (z : ℝ × LiftSpace) (hz : z ∈ K) : z.1 ∈ Icc (-L) (-(-T)) := by
    have ht : |z.1| ≤ L := by simpa only [Real.norm_eq_abs] using (norm_fst_le z).trans (hnorm z hz)
    exact ⟨(abs_le.mp ht).1, by simpa only [neg_neg] using hKT z hz⟩
  have hbox (z : ℝ × LiftSpace) (hz : z ∈ K) : (‖z.2.1‖, z.2.2) ∈ box L := by
    have hx := (norm_snd_le z).trans (hnorm z hz)
    have hZ : |z.2.2| ≤ L := by simpa only [Real.norm_eq_abs] using (norm_snd_le z.2).trans hx
    exact ⟨⟨norm_nonneg _, (norm_fst_le z.2).trans hx⟩, abs_le.mp hZ⟩
  let Mq := (coefficientBound C h (-T)).toNNReal
  have hq : ∀ᶠ n in atTop, ∀ z ∈ K, |rawLift (Q n) z| ≤ Mq := by
    filter_upwards [hgeom L L (-T) (neg_pos.mpr hT)] with n hn z hz
    exact (hn z (htime z hz) (hbox z hz)).1.trans (Real.le_coe_toNNReal _)
  refine ⟨CIVRawScalarAxisLimit.memLp_zeroExtension hσ hlim hK hKT Mq hq, ?_⟩
  intro m hm
  exact CIVRawScalarAxisLimit.tendsto_integral_pow_error hQ hlim hK hKT Mq hq m hm

end Mettapedia.FluidDynamics.NavierStokes.CIVActualScalarCompactness
