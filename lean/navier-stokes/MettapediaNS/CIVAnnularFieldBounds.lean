import MettapediaNS.CIVWeightedPerturbation

/-!
# Physical annular bounds for the same mean and fluctuation

An original full-fluid C1 bound is transferred along its actual rotation
orbits. The true derivative has both rotating indices. The result imposes
no fluid equation outside the physical domain and selects no terminal
regular annulus by assumption or by definition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAnnularFieldBounds

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement (VelocityField SpaceTime coordinateVector)
open SwirlBudget AveragedSwirl CirculationFlux CIVAngularMean CIVAngularEquation CIVAngularLocal
open CIVAngularCurl CIVAngularTensor
open EulerSmoothLimit EulerMeanCutoffCurl
open scoped Topology ContDiff

/-- The operator derivative of the actual vector mean is contractive
under a bound on the original derivative along the same rotation orbit. -/
theorem norm_fderiv_meanVel_le {U : Space → Space} (hU : ContDiff ℝ 1 U)
    {K : ℝ} (hK : 0 ≤ K) (x : Space)
    (hD : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), ‖fderiv ℝ U (rot θ x)‖ ≤ K) :
    ‖fderiv ℝ (meanVel U) x‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro z
  rw [fderiv_meanVel_apply hU x z]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ : ℝ => rot (-θ) (fderiv ℝ U (rot θ x) (rot θ z)))
    (C := K * ‖z‖) (a := 0) (b := 2 * Real.pi) (fun θ hθ => by
      rw [norm_rot]
      have hθ' : θ ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
        simpa only [uIoc_of_le hpi.le] using hθ
      exact ((fderiv ℝ U (rot θ x)).le_opNorm (rot θ z)).trans (by
        rw [norm_rot]
        exact mul_le_mul_of_nonneg_right (hD θ hθ') (norm_nonneg z)))
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpi]
  rw [sub_zero, abs_of_pos hpi] at hh
  have he : (2 * Real.pi)⁻¹ * ((K * ‖z‖) * (2 * Real.pi)) = K * ‖z‖ := by field_simp
  exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hpi.le)).trans_eq he

/-- The opposite Frobenius bound retains the actual three-dimensional
basis factor; it does not change the angular-defect operator norm. -/
theorem derivativeSq_le_three_opNorm_sq (U : Space → Space) (x : Space) :
    derivativeSq U x ≤ 3 * ‖fderiv ℝ U x‖ ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin 3, ‖fderiv ℝ U x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      simpa only [e, coordinateVector, PiLp.norm_single, Real.norm_eq_abs,
        abs_one, mul_one] using (fderiv ℝ U x).le_opNorm (e i)
    _ = _ := by simp

/-- An actual C1 annular bound on the original local fluid controls its
own mean and fluctuation, including true curl and both derivative norms. -/
theorem original_mean_fluctuation_bounds {u : VelocityField} {a b r t ρ R K : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r) (hK : 0 ≤ K)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K) :
    let U := fun y => u (t, y)
    let V := meanVel U
    let W := fun y => U y - V y
    ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖V x‖ ≤ K ∧ ‖fderiv ℝ V x‖ ≤ K ∧ ‖W x‖ ≤ 2 * K ∧
        ‖fderiv ℝ W x‖ ≤ 2 * K ∧ ‖curlField W x‖ ≤ 12 * K ∧
          derivativeSq V x ≤ 3 * K ^ 2 := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, hr, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension 1 hu ha hab hb hR hRr
  let U := fun y => u (t, y)
  let V := meanVel U
  let W := fun y => U y - V y
  let G := fun y => g (t, y)
  let E := meanVel G
  let H := fun y => G y - E y
  have hG : ContDiff ℝ 1 G := hg.comp (contDiff_const.prodMk contDiff_id)
  have hE : ContDiff ℝ 1 E := contDiff_meanVel hG
  have hH : ContDiff ℝ 1 H := hG.sub hE
  have hmean : EqOn (meanVelocity u) (meanVelocity g) O := meanVelocity_eqOn hr hug
  have hjet (x : Space) (hx : x ∈ closedBall (0 : Space) R) :
      U =ᶠ[𝓝 x] G ∧ V =ᶠ[𝓝 x] E ∧ W =ᶠ[𝓝 x] H := by
    have hm : ∀ᶠ y in 𝓝 x, (t, y) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (ho.mem_nhds (hi ⟨⟨hta, htb⟩, hx⟩))
    have h0 : U =ᶠ[𝓝 x] G := hm.mono (fun y hy => hug hy)
    have h1 : V =ᶠ[𝓝 x] E := by
      apply hm.mono
      intro y hy
      change meanVelocity u (t, y) = meanVelocity g (t, y)
      exact hmean hy
    exact ⟨h0, h1, h0.sub h1⟩
  change ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
    ‖V x‖ ≤ K ∧ ‖fderiv ℝ V x‖ ≤ K ∧ ‖W x‖ ≤ 2 * K ∧
      ‖fderiv ℝ W x‖ ≤ 2 * K ∧ ‖curlField W x‖ ≤ 12 * K ∧
        derivativeSq V x ≤ 3 * K ^ 2
  intro x hx
  have horbit (θ : ℝ) : rot θ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ := by
    simpa only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, norm_rot] using hx
  have hV : ‖V x‖ ≤ K := norm_meanVel_le x (fun θ _ => (hsource _ (horbit θ)).1)
  have hDV : ‖fderiv ℝ V x‖ ≤ K := by
    rw [(hjet x hx.1).2.1.fderiv_eq]
    apply norm_fderiv_meanVel_le hG hK x
    intro θ _
    rw [← (hjet _ (horbit θ).1).1.fderiv_eq]
    exact (hsource _ (horbit θ)).2
  have hW : ‖W x‖ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith [(hsource x hx).1])
  have heDW : fderiv ℝ W x = fderiv ℝ U x - fderiv ℝ V x := by
    rw [(hjet x hx.1).2.2.fderiv_eq]
    change fderiv ℝ (fun y => G y - E y) x = _
    rw [fderiv_fun_sub (hG.differentiable (by simp) x) (hE.differentiable (by simp) x),
      ← (hjet x hx.1).1.fderiv_eq, ← (hjet x hx.1).2.1.fderiv_eq]
  have hDW : ‖fderiv ℝ W x‖ ≤ 2 * K := by
    rw [heDW]
    exact (norm_sub_le _ _).trans (by linarith [(hsource x hx).2])
  have hcurl : ‖curlField W x‖ ≤ 12 * K := by
    rw [← curlLinear_fderiv, (hjet x hx.1).2.2.fderiv_eq, curlLinear_fderiv]
    rw [WholeSpaceBKM.curlField_eq_vectorCurl (hH.differentiable (by simp) x)]
    have hh := norm_vectorCurl_le H x (hH.differentiable (by simp) x)
    rw [← (hjet x hx.1).2.2.fderiv_eq] at hh
    linarith
  have hSq : derivativeSq V x ≤ 3 * K ^ 2 :=
    (derivativeSq_le_three_opNorm_sq V x).trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hK).2 hDV) (by norm_num))
  exact ⟨hV, hDV, hW, hDW, hcurl, hSq⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVAnnularFieldBounds
