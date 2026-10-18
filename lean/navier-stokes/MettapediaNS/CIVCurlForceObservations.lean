import MettapediaNS.CIVCurlForcePairing
import MettapediaNS.CIVPrelimitObservations

/-!
# Actual spatial observations paid from force amplitudes

The full anisotropic residual is computed from the same smooth profiles
as the observed scalar. When that residual is identified with the
normalized curl of the force, its weak price replaces a pointwise
residual bound. The drift, lifted divergence, axial viscosity and swirl
terms remain in the observation equation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCurlForceObservations

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVPotentialRescaling CIVPartialDiffusion
open CIVLiftedWeakEquation CIVPrelimitObservations CIVObservationCost CIVCurlForcePairing
open _root_.NavierStokes.AxisymmetricFields (Profile partialS partialZ)
open scoped Topology ContDiff NNReal

/-- The old complete spatial cost plus the amplitude-only weak force cost. -/
def cost (ψ : LiftSpace → ℝ) (δ : ℝ) (M L D A S K : ℝ≥0) : ℝ :=
  observationCost volume ψ M L D A S 0 + K * (δ ^ 2 * axialCost ψ + δ * radialCost ψ)

theorem cost_nonneg (ψ : LiftSpace → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (M L D A S K : ℝ≥0) : 0 ≤ cost ψ δ M L D A S K := by
  unfold cost
  exact add_nonneg (observationCost_nonneg _ _ _ _ _ _ _ _)
    (mul_nonneg K.coe_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg δ) (axialCost_nonneg ψ))
      (mul_nonneg hδ (radialCost_nonneg ψ))))

/-- The actual observation derivative is controlled without a pointwise
bound on its curled force residual. The force-identification hypothesis
relates the computed residual to these same force profiles almost
everywhere on the test support. -/
theorem deriv_observation_abs_le_of_force {B F U Q Bf Uf : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (hBf : ContDiff ℝ ∞ Bf) (hUf : ContDiff ℝ ∞ Uf)
    {ψ : LiftSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (t : ℝ) (M L D A S K : ℝ≥0) (hδ : δ ^ 2 ≤ A)
    (hq : ∀ y ∈ tsupport ψ, |lift Q t y| ≤ M)
    (hb : ∀ y ∈ tsupport ψ, ‖drift B U t y‖ ≤ L)
    (hd : ∀ y ∈ tsupport ψ, |liftedDivergence B U t y| ≤ D)
    (hH : ∀ y ∈ tsupport ψ, |(lift F t y) ^ 2| ≤ S)
    (hfr : ∀ y ∈ tsupport ψ, ‖y.1‖ * |lift Bf t y| ≤ K)
    (hfz : ∀ y ∈ tsupport ψ, |lift Uf t y| ≤ δ * K)
    (hforce : ∀ᵐ y : LiftSpace, y ∈ tsupport ψ →
      lift (anisotropicResidual δ B F U Q) t y = normalizedForceSource δ Bf Uf t y) :
    |deriv (fun a => ∫ y, ψ y * lift Q a y) t| ≤ cost ψ δ M L D A S K := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  have his := spatialPairing_integrable (μ := volume) hB hF hU hQ hψ hc δ t
  have hiR : Integrable (fun y => ψ y * lift (anisotropicResidual δ B F U Q) t y) volume :=
    (hψ.continuous.mul
      (lift_slice_smooth (residual_smooth hB hF hU hQ δ) t).continuous).integrable_of_hasCompactSupport hc.mul_right
  have he : (∫ y, ψ y * lift (anisotropicResidual δ B F U Q) t y) =
      ∫ y, normalizedForceSource δ Bf Uf t y * ψ y := by
    apply integral_congr_ae
    filter_upwards [hforce] with y hfy
    by_cases hy : y ∈ tsupport ψ
    · rw [hfy hy, mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hbase : |∫ y, spatialPairing δ B F U Q ψ t y| ≤
      observationCost volume ψ M L D A S 0 := by
    have hh := observation_integral_abs_le (μ := volume)
      (q := lift Q t) (H := fun y => (lift F t y) ^ 2) (d := liftedDivergence B U t)
      (R := fun _ => 0) (b := drift B U t) hψ hc M L D A S 0 hδ
      hq hb hd hH (by simp)
    simpa only [spatialPairing, mul_zero, add_zero] using hh
  have hprice := force_pairing_abs_le hBf hUf hψ hc hδ0 K.coe_nonneg t hfr hfz
  rw [(hasDerivAt_lifted_observation (μ := volume) hB hF hU hQ hψ hc δ t).deriv,
    integral_add his hiR, he]
  exact (abs_add_le _ _).trans (add_le_add hbase hprice)

/-- A single bound on the same time interval controls each complete
observation increment. Uniform force amplitudes suffice even if its
derivatives grow without bound along a rescaled family. -/
theorem observation_increment_of_force {B F U Q Bf Uf : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (hBf : ContDiff ℝ ∞ Bf) (hUf : ContDiff ℝ ∞ Uf)
    {ψ : LiftSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {J : Set ℝ} (hJ : Convex ℝ J) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (M L D A S K : ℝ≥0) (hδ : δ ^ 2 ≤ A)
    (hq : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |lift Q t y| ≤ M)
    (hb : ∀ t ∈ J, ∀ y ∈ tsupport ψ, ‖drift B U t y‖ ≤ L)
    (hd : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |liftedDivergence B U t y| ≤ D)
    (hH : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |(lift F t y) ^ 2| ≤ S)
    (hfr : ∀ t ∈ J, ∀ y ∈ tsupport ψ, ‖y.1‖ * |lift Bf t y| ≤ K)
    (hfz : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |lift Uf t y| ≤ δ * K)
    (hforce : ∀ t ∈ J, ∀ᵐ y : LiftSpace, y ∈ tsupport ψ →
      lift (anisotropicResidual δ B F U Q) t y = normalizedForceSource δ Bf Uf t y)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |(∫ y, ψ y * lift Q t y) - (∫ y, ψ y * lift Q s y)| ≤
      cost ψ δ M L D A S K * |t - s| := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  have hdiff (a : ℝ) (_ : a ∈ J) :
      DifferentiableAt ℝ (fun a => ∫ y, ψ y * lift Q a y) a :=
    (hasDerivAt_lifted_observation (μ := volume) hB hF hU hQ hψ hc δ a).differentiableAt
  have hbound (a : ℝ) (ha : a ∈ J) :
      ‖deriv (fun a => ∫ y, ψ y * lift Q a y) a‖ ≤ cost ψ δ M L D A S K := by
    simpa only [Real.norm_eq_abs] using deriv_observation_abs_le_of_force
      hB hF hU hQ hBf hUf hψ hc hδ0 a M L D A S K hδ
      (hq a ha) (hb a ha) (hd a ha) (hH a ha) (hfr a ha) (hfz a ha) (hforce a ha)
  simpa only [Real.norm_eq_abs] using
    hJ.norm_image_sub_le_of_norm_deriv_le hdiff hbound hs ht

private theorem compact_norm_bound {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {f : X → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M.toNNReal, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM x hx).trans (Real.le_coe_toNNReal M)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The full space-time curled-force distribution vanishes. The spatial
test costs are uniformly bounded using the compact projection of the
actual test support, and all prelimit integrals are finite. No time or
space derivative bound on the force family is used. -/
theorem spacetime_force_pairing_tendsto_zero {Bf Uf : ℕ → Profile} {δ : ℕ → ℝ}
    (hBf : ∀ n, ContDiff ℝ ∞ (Bf n)) (hUf : ∀ n, ContDiff ℝ ∞ (Uf n))
    (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (K : ℝ≥0)
    (hfr : ∀ n p, p ∈ tsupport Φ → ‖p.2.1‖ * |lift (Bf n) p.1 p.2| ≤ K)
    (hfz : ∀ n p, p ∈ tsupport Φ → |lift (Uf n) p.1 p.2| ≤ δ n * K) :
    (∀ n, Integrable (fun p : ℝ × LiftSpace =>
      normalizedForceSource (δ n) (Bf n) (Uf n) p.1 p.2 * Φ p) volume) ∧
    Tendsto (fun n => ∫ p : ℝ × LiftSpace,
      normalizedForceSource (δ n) (Bf n) (Uf n) p.1 p.2 * Φ p) atTop (𝓝 0) := by
  let Kx : Set LiftSpace := Prod.snd '' tsupport Φ
  let Jt : Set ℝ := Prod.fst '' tsupport Φ
  have hKx : IsCompact Kx := hc.isCompact.image continuous_snd
  have hJt : IsCompact Jt := hc.isCompact.image continuous_fst
  obtain ⟨P, hP⟩ := compact_norm_bound hΦ.continuous hc
  obtain ⟨D, hD⟩ := compact_norm_bound (hΦ.continuous_fderiv (by simp)) (hc.fderiv ℝ)
  have hs (t : ℝ) {y : LiftSpace} (hy : y ∈ tsupport (fun y => Φ (t, y))) :
      (t, y) ∈ tsupport Φ :=
    tsupport_comp_subset_preimage (f := fun y : LiftSpace => (t, y)) Φ
      (continuous_const.prodMk continuous_id) hy
  have hsk (t : ℝ) : tsupport (fun y => Φ (t, y)) ⊆ Kx :=
    fun y hy => ⟨(t, y), hs t hy, rfl⟩
  have hφt (t : ℝ) : ContDiff ℝ ∞ (fun y => Φ (t, y)) :=
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hct (t : ℝ) : HasCompactSupport (fun y => Φ (t, y)) :=
    hKx.of_isClosed_subset (isClosed_tsupport _) (hsk t)
  have hDt (t : ℝ) (y : LiftSpace) : ‖fderiv ℝ (fun x => Φ (t, x)) y‖ ≤ D := by
    have hf := ((hΦ.differentiable (by simp) (t, y)).hasFDerivAt).comp y
      (hasFDerivAt_prodMk_right t y)
    apply ContinuousLinearMap.opNorm_le_bound _ D.coe_nonneg
    intro v
    have he := congrArg (fun A : LiftSpace →L[ℝ] ℝ => A v) hf.fderiv
    change fderiv ℝ (fun x => Φ (t, x)) y v = fderiv ℝ Φ (t, y) (0, v) at he
    rw [he]
    simpa using (fderiv ℝ Φ (t, y)).le_of_opNorm_le (hD (t, y)) (0, v)
  let CA : ℝ := D * (∫ y in Kx, inverseRadius y)
  let CR : ℝ := D * (∫ y in Kx, inverseRadius y) + 2 * P * (∫ y in Kx, inverseRadiusSq y)
  have hcost (t : ℝ) : axialCost (fun y => Φ (t, y)) ≤ CA ∧
      radialCost (fun y => Φ (t, y)) ≤ CR :=
    costs_le_on_compact (hφt t) (hct t) hKx (hsk t) P D
      (fun y _ => by simpa only [Real.norm_eq_abs] using hP (t, y)) (fun y _ => hDt t y)
  have hp (n : ℕ) (t : ℝ) :
      |∫ y, normalizedForceSource (δ n) (Bf n) (Uf n) t y * Φ (t, y)| ≤
        K * (δ n ^ 2 * CA + δ n * CR) := by
    have hh := force_pairing_abs_le (hBf n) (hUf n) (hφt t) (hct t) (hδ n) K.coe_nonneg t
      (fun y hy => hfr n (t, y) (hs t hy)) (fun y hy => hfz n (t, y) (hs t hy))
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hcost t).1 (sq_nonneg (δ n)))
        (mul_le_mul_of_nonneg_left (hcost t).2 (hδ n))) K.coe_nonneg)
  have hi (n : ℕ) : Integrable (fun p : ℝ × LiftSpace =>
      normalizedForceSource (δ n) (Bf n) (Uf n) p.1 p.2 * Φ p) volume := by
    have hZ : ContDiff ℝ ∞ (partialZ (Bf n)) := directional_smooth (hBf n) (0, (0, 1))
    have hS : ContDiff ℝ ∞ (partialS (Uf n)) := directional_smooth (hUf n) (0, (1, 0))
    have hsrc : ContDiff ℝ ∞ (fun p : ℝ × LiftSpace =>
        normalizedForceSource (δ n) (Bf n) (Uf n) p.1 p.2) :=
      (contDiff_const.mul (lift_smooth hZ)).sub (lift_smooth hS)
    exact (hsrc.continuous.mul hΦ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hz (t : ℝ) (ht : t ∉ Jt) (y : LiftSpace) : Φ (t, y) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := Φ) (fun h => ht ⟨(t, y), h, rfl⟩)
  have he (n : ℕ) : (∫ p : ℝ × LiftSpace,
      normalizedForceSource (δ n) (Bf n) (Uf n) p.1 p.2 * Φ p) =
      ∫ t in Jt, ∫ y, normalizedForceSource (δ n) (Bf n) (Uf n) t y * Φ (t, y) := by
    change (∫ p : ℝ × LiftSpace,
      normalizedForceSource (δ n) (Bf n) (Uf n) p.1 p.2 * Φ p
      ∂(volume : Measure ℝ).prod (volume : Measure LiftSpace)) = _
    rw [integral_prod _ (hi n)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp only [hz t ht, mul_zero, integral_zero]
  have hb (n : ℕ) : ‖∫ p : ℝ × LiftSpace,
      normalizedForceSource (δ n) (Bf n) (Uf n) p.1 p.2 * Φ p‖ ≤
      (volume : Measure ℝ).real Jt * (K * (δ n ^ 2 * CA + δ n * CR)) := by
    rw [he n]
    calc
      _ ≤ ∫ _t in Jt, (K : ℝ) * (δ n ^ 2 * CA + δ n * CR) :=
        norm_integral_le_of_norm_le (integrableOn_const hJt.measure_ne_top)
          (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hp n t)
      _ = _ := by simp only [setIntegral_const, smul_eq_mul]
  have hprice := (((hδ0.pow 2).mul_const CA).add (hδ0.mul_const CR)).const_mul (K : ℝ)
    |>.const_mul ((volume : Measure ℝ).real Jt)
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, mul_zero, add_zero] at hprice
  exact ⟨hi, squeeze_zero_norm hb hprice⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVCurlForceObservations
