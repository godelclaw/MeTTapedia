import MettapediaNS.CIVSpatialEnergy
import MettapediaNS.CIVGrowingBarrier
import MettapediaNS.CIVComparisonTrace

/-!
# Cubic comparison for the actual mollified equation

The spatial estimate is applied to the genuine convolution, its transport
commutator, and the growing barrier of Constantin--Ignatova--Vicol,
arXiv:2609.20803v2, Lemma 3.3. No energy inequality or supersolution
inequality is assumed. The right-hand side is exactly the one identified
by `CIVCubicTime`, including the barrier's time speed.

This remains a spatial estimate at a fixed time. Its scalar bound is a
hypothesis of the weak comparison lemma, not an original-data bound for
arbitrary Navier--Stokes evolution.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMollifiedEnergy

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVPartialDiffusion CIVGrowingBarrier CIVSpatialEnergy CIVTransportCommutator CIVMollifier
open scoped Topology ContDiff Convolution NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem directional_sub {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
    directional v (fun x => f x - g x) = fun x => directional v f x - directional v g x := by
  funext x
  have h := (hf.differentiable (by simp) x).hasFDerivAt.sub
    (hg.differentiable (by simp) x).hasFDerivAt
  simpa [directional] using! congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv

private theorem partialLaplacian_sub {n : ℕ} (V : Fin n → E) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialLaplacian V (fun x => f x - g x) =
      fun x => partialLaplacian V f x - partialLaplacian V g x := by
  funext x
  simp only [partialLaplacian, directional_sub hf hg,
    directional_sub (directional_smooth hf _) (directional_smooth hg _),
    Finset.sum_sub_distrib]

private theorem directional_affine {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (a σ : ℝ) (v : E) :
    directional v (fun x => a + σ * f x) = fun x => σ * directional v f x := by
  funext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.const_mul σ).const_add a
  simpa [directional] using! congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv

private theorem partialLaplacian_affine {n : ℕ} (V : Fin n → E)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a σ : ℝ) :
    partialLaplacian V (fun x => a + σ * f x) = fun x => σ * partialLaplacian V f x := by
  funext x
  simp only [partialLaplacian, directional_affine hf,
    directional_const_mul (directional_smooth hf _), Finset.mul_sum]

/-- The complete affine barrier has a nonnegative defect, including its
actual time speed `σ * K`. -/
theorem growing_barrier_defect_nonneg {n : ℕ} (V : Fin n → E)
    {B : E → E} {L K σ : ℝ} (a : ℝ)
    (hB : ∀ x, ‖B x‖ ≤ L) (hK : L + ∑ j, ‖V j‖ ^ 2 ≤ K)
    (hσ : 0 ≤ σ) (x : E) :
    0 ≤ σ * K + fderiv ℝ (fun y => a + σ * height y) x (B x) -
      partialLaplacian V (fun y => a + σ * height y) x := by
  change 0 ≤ σ * K + directional (B x) (fun y => a + σ * height y) x - _
  rw [directional_affine height_smooth, partialLaplacian_affine V height_smooth]
  have h := mul_nonneg hσ (height_supersolution V hB hK x)
  dsimp [directional]
  nlinarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem locallyIntegrable_product {q d : E → ℝ} {D : ℝ}
    (hq : LocallyIntegrable q μ) (hd : LocallyIntegrable d μ)
    (hdb : ∀ y, |d y| ≤ D) : LocallyIntegrable (fun y => q y * d y) μ := by
  intro x
  obtain ⟨s, hs, hi⟩ := hq x
  refine ⟨s, hs, hi.mul_bdd (c := D) hd.aestronglyMeasurable.restrict ?_⟩
  exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hdb y

/-- The actual normalized smoothing, growing barrier and transport error
satisfy the spatial cubic estimate. The error is charged on one ball
whose radius is independent of the smoothing scale and the forward time. -/
theorem mollified_cubic_energy_le {n : ℕ} (V : Fin n → E)
    {B : E → E} {q d : E → ℝ} {L : ℝ≥0} {P D U M σ K s t ε : ℝ}
    (hB : LipschitzWith L B) (hBb : ∀ x, ‖B x‖ ≤ P)
    (hd : LocallyIntegrable d μ) (hdb : ∀ x, |d x| ≤ D) (hD : 0 ≤ D)
    (hdiv : HasWeakDivergence B d μ) (hq : LocallyIntegrable q μ)
    (hqb : ∀ x, |q x| ≤ U) (hU : 0 ≤ U) (hM : 0 ≤ M) (hσ : 0 < σ)
    (hK : P + ∑ j, ‖V j‖ ^ 2 ≤ K) (ht : s ≤ t) (hε : 0 < ε) :
    let η := kernel μ ε hε
    let w := fun x => (q ⋆[lsmul ℝ ℝ, μ] η) x -
      (M + σ * (height x + K * (t - s)))
    (∫ x, 3 * (max (w x) 0) ^ 2 *
      (partialLaplacian V (q ⋆[lsmul ℝ ℝ, μ] η) x -
        smoothedTransport (μ := μ) B d η q x - σ * K) ∂μ) +
        6 * (∫ x, ∑ j, max (w x) 0 * (directional (V j) w x) ^ 2 ∂μ) ≤
      (D + 3 * U / 2) * (∫ x, (max (w x) 0) ^ 3 ∂μ) +
        (3 / 2 : ℝ) * (∫ x in Metric.closedBall (0 : E) (U / σ),
          (transportCommutator (μ := μ) B d η q x) ^ 2 ∂μ) := by
  let η := kernel μ ε hε
  let u := q ⋆[lsmul ℝ ℝ, μ] η
  let ψ := fun x : E => M + σ * (height x + K * (t - s))
  let w := fun x => u x - ψ x
  let R := transportCommutator (μ := μ) B d η q
  let a := fun x => σ * K + fderiv ℝ ψ x (B x) - partialLaplacian V ψ x
  have hη : ContDiff ℝ ∞ η := (bump ε hε).contDiff_normed
  have hcη : HasCompactSupport η := (bump ε hε).hasCompactSupport_normed
  have hu : ContDiff ℝ ∞ u := hcη.contDiff_convolution_right (lsmul ℝ ℝ) hq hη
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.add
    (contDiff_const.mul (height_smooth.add contDiff_const))
  have hw : ContDiff ℝ ∞ w := hu.sub hψ
  have hψeq : ψ = fun x => (M + σ * K * (t - s)) + σ * height x := by
    funext x; dsimp [ψ]; ring
  have ha : ∀ x, 0 ≤ a x := by
    intro x
    dsimp [a]
    rw [hψeq]
    exact growing_barrier_defect_nonneg V _ hBb hK hσ.le x
  have hai : LocallyIntegrable a μ :=
    ((continuous_const.add
      ((hψ.fderiv_right (m := ∞) (by simp)).continuous.clm_apply hB.continuous)).sub
      (partialLaplacian_smooth hψ V).continuous).locallyIntegrable
  have hP : 0 ≤ P := (norm_nonneg (B 0)).trans (hBb 0)
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hub : ∀ x, u x ≤ U := fun x => (le_abs_self _).trans
    (CIVComparisonTrace.normalized_convolution_bound_of_ae ε hε
      (Eventually.of_forall hqb) x)
  have hsupport := CIVComparisonTrace.excess_support_subset hM hσ hK0 ht hub
    (fun x : E => norm_le_height x)
  have hc := CIVComparisonTrace.excess_hasCompactSupport hM hσ hK0 ht hub
    (fun x : E => norm_le_height x)
  have hvb : ∀ x, max (w x) 0 ≤ U := by
    intro x
    apply max_le _ hU
    have hb : 0 ≤ ψ x := by
      dsimp [ψ]
      exact add_nonneg hM (mul_nonneg hσ.le
        (add_nonneg (height_pos x).le (mul_nonneg hK0 (sub_nonneg.mpr ht))))
    exact (sub_le_self (u x) hb).trans (hub x)
  have hqd := locallyIntegrable_product hq hd hdb
  have hRm : AEStronglyMeasurable R μ := by
    have hm := aestronglyMeasurable_transportKernel_pairing hB.continuous
      (hη.of_le (by simp)) hd hq
    exact hm.congr (Eventually.of_forall fun x =>
      (transportCommutator_eq_integral hB.continuous (hη.of_le (by simp)) hcη hq hqd x).symm)
  obtain ⟨A, hA, hAb⟩ := exists_scaled_bounds (μ := μ)
  have hRb : ∀ x, |R x| ≤ A * ((L : ℝ) + D) * U := fun x =>
    transportCommutator_bound hB hD hA hU hd hdb hq hqb (hη.of_le (by simp))
      (kernel_tsupport (μ := μ) ε hε).subset
      (fun x z => (hAb ε hε x z).1) (fun x z => (hAb ε hε x z).2) x
  have hRloc : LocallyIntegrable R μ := by
    apply locallyIntegrable_iff.mpr
    intro S hS
    exact IntegrableOn.of_bound hS.measure_lt_top hRm.restrict _
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hRb x)
  have hR2 : IntegrableOn (fun x => (R x) ^ 2) (Metric.closedBall (0 : E) (U / σ)) μ := by
    apply IntegrableOn.of_bound (isCompact_closedBall (0 : E) (U / σ)).measure_lt_top
      (hRm.restrict.pow 2) ((A * ((L : ℝ) + D) * U) ^ 2)
    exact Eventually.of_forall fun x => by
      change ‖(R x) ^ 2‖ ≤ (A * ((L : ℝ) + D) * U) ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (R x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hRb x) 2
  have h := cubic_spatial_energy_le V hw hc hB.continuous hd hdiv
    (fun x => (le_abs_self _).trans (hdb x)) hRloc hai ha
    measurableSet_closedBall hsupport hR2 hvb
  have he (x : E) : partialLaplacian V w x - fderiv ℝ w x (B x) + R x - a x =
      partialLaplacian V u x - smoothedTransport (μ := μ) B d η q x - σ * K := by
    have hdsub := congrFun (directional_sub hu hψ (B x)) x
    dsimp [directional] at hdsub
    dsimp [w, a, R, transportCommutator]
    rw [partialLaplacian_sub V hu hψ, hdsub]
    ring
  simp_rw [he] at h
  exact h

end Mettapedia.FluidDynamics.NavierStokes.CIVMollifiedEnergy
