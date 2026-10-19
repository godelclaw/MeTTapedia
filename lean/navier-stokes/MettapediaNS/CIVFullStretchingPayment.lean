import MettapediaNS.CIVCartesianSwirl
import MettapediaNS.CIVMeanStretchingPayment

/-!
# Full-fluid stretching with an actual all-prefix swirl allowance

The mean, complement and both projected vorticity energies belong to the
same original fluid. A single original annular bound supplies the swirl
comparison's outer sphere and all cutoff costs. The principal coefficient
is independent of the cutoff. This is a stretching estimate, not the
remaining time-energy identity or local regularity theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVFullStretchingPayment

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
  (VelocityField PressureField spatialDivergence navierStokesResidual coordinateVector)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularSmooth CIVComponentRescaling
open CIVActualCirculation CIVCirculation CIVMeridionalReflection CIVRecedingPhysicalObservers
open CIVMeanSwirlComparison CIVMeanSwirlBarrier CIVCartesianSwirl CIVAnnularPerturbation
open CIVLocalQuadraticBound CIVQuadraticAbsorption CIVCutoffDivCurl CIVWeightedPerturbation
open EulerSmoothLimit
open scoped Topology ContDiff

/-- The physical mean and fluctuation estimates share one original
energy, with half the diffusion allocation assigned to each. -/
theorem full_stretching_on_cylinder {u : VelocityField} {a b r t ρ R K G m ε α : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (ht0 : t < 0) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    (hG0 : 0 ≤ G)
    (hG : ∀ q Z : ℝ, 0 ≤ q → ‖!₂[q, 0, Z]‖ ≤ R →
      physicalMeridionalSize (meanVelocity u) (t, (q, Z)) ≤ G)
    (hK : 0 ≤ K)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ)
    (hm : 0 ≤ m) (hε : 0 ≤ ε) (hα : 0 < α)
    (hw : ∀ x ∈ tsupport χ, ‖swirl (meanVel (fun y => u (t, y))) x‖ ≤ m)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a b r), weightedDefect u z ≤ ε) :
    let U := fun y => u (t, y)
    let C₀ := principalConstant (α / 2)
    quadraticStretching χ U U ≤ α * vorticityGradientEnergy χ U +
      C₀ * (G + m ^ 2 + (ε + ε ^ 2) / (-t)) * (vorticityEnergy χ U + annularAllowance χ K) +
      2 * C₀ * annularAllowance χ K := by
  let U := fun y => u (t, y)
  let V := meanVel U
  let C₀ := principalConstant (α / 2)
  let A := annularAllowance χ K
  have hp : 0 < α / 2 := by positivity
  have hC : 0 ≤ C₀ := by dsimp [C₀, principalConstant]; positivity
  have hmean := CIVMeanStretchingPayment.mean_stretching_with_annular_allowance
    hu ht hR hRr hdiv hG hK hsource hχ hsχ hsgrad hm hp hw
  have hpert := stretching_perturbation_of_ae_with_annular_allowance
    hu ht ht0 hR hRr hdiv hK hsource hχ hχrot hsχ hsgrad hε hp hE
  have hproj := projections_on_cylinder hu ht hR hRr hχ.continuous hχrot hsχ
  dsimp only at hmean hpert hproj ⊢
  have hM := mul_le_mul_of_nonneg_left hproj.2.1 hp.le
  have hY := mul_le_mul_of_nonneg_left (add_le_add_right hproj.1.1 A)
    (mul_nonneg hC (add_nonneg hG0 (sq_nonneg m)))
  have hv : quadraticStretching χ V V ≤ (α / 2) * vorticityGradientEnergy χ U +
      C₀ * (G + m ^ 2) * (vorticityEnergy χ U + A) + C₀ * A := by
    linarith
  have hs : quadraticStretching χ U U ≤ quadraticStretching χ V V +
      |quadraticStretching χ U U - quadraticStretching χ V V| := by
    linarith [le_abs_self (quadraticStretching χ U U - quadraticStretching χ V V)]
  have hh := hs.trans (add_le_add hv hpert)
  convert! hh using 1
  ring

/-- Squaring the actual time barrier separates its integrable part
from a universal quartic defect price. -/
theorem timeBarrier_sq_bound {η C ε t : ℝ} (hη : η ≤ 1 / 4) (ht : t < 0) :
    timeBarrier η C (ε ^ 2) t ^ 2 ≤
      2 * C ^ 2 * (-t) ^ (-2 * η) + 32 * ε ^ 4 / (-t) := by
  have hp : 0 < -t := neg_pos.mpr ht
  have hden : 0 < 1 / 2 - η := by linarith
  have hpow : ((-t) ^ (-η)) ^ 2 = (-t) ^ (-2 * η) := by
    rw [pow_two, ← Real.rpow_add hp]
    congr 1
    ring
  have hhalf : ((-t) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (-t) := by
    rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hp.le]
    simp only [one_div]
  have hscale : (1 / (1 / 2 - η)) ^ 2 ≤ (16 : ℝ) := by
    have hi : 0 ≤ 1 / (1 / 2 - η) := one_div_nonneg.mpr hden.le
    have hb : 1 / (1 / 2 - η) ≤ (4 : ℝ) := (div_le_iff₀ hden).mpr (by linarith)
    nlinarith
  have hraw : timeBarrier η C (ε ^ 2) t ^ 2 ≤
      2 * (C * (-t) ^ (-η)) ^ 2 +
        2 * (ε ^ 2 / (1 / 2 - η) * (-t) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    dsimp only [timeBarrier]
    nlinarith [sq_nonneg (C * (-t) ^ (-η) -
      ε ^ 2 / (1 / 2 - η) * (-t) ^ (-(1 / 2 : ℝ)))]
  have hprice := mul_le_mul_of_nonneg_left hscale
    (show 0 ≤ 2 * ε ^ 4 / (-t) by positivity)
  calc
    _ ≤ _ := hraw
    _ = 2 * C ^ 2 * (-t) ^ (-2 * η) +
        (2 * ε ^ 4 / (-t)) * (1 / (1 / 2 - η)) ^ 2 := by
      rw [mul_pow, mul_pow, hpow, hhalf]
      ring
    _ ≤ 2 * C ^ 2 * (-t) ^ (-2 * η) + (2 * ε ^ 4 / (-t)) * 16 :=
      add_le_add le_rfl hprice
    _ = _ := by ring

private theorem abs_component_le (v : Space) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

private theorem meridian_norm_sq (x : Plane) :
    ‖meridian x‖ ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [meridian, _root_.NavierStokes.AxisymmetricResidual.pack, coordinateVector]

/-- One initial slice and the SAME annular resource pay the original
fluid's stretching on all prefixes. The real NS equation constructs the
swirl allowance; it is not an additional scalar payment hypothesis. -/
theorem original_stretching_all_prefixes {u : VelocityField} {p : PressureField}
    {a₀ a r ρ R η ε K α : ℝ}
    (ha : a₀ < a) (ha0 : a < 0) (hR : 0 < R) (hRr : R < r) (hρR : ρ ≤ R)
    (hη : 0 ≤ η) (hηquarter : η ≤ 1 / 4) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hα : 0 < α)
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (hp : ∀ t ∈ Ioo a₀ 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo a₀ 0, ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    (hdiv : ∀ t ∈ Ioo a₀ 0, ∀ y ∈ ball (0 : Space) r, spatialDivergence u t y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a₀ 0 r), weightedDefect u z ≤ ε)
    (hsize : ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R,
      (-t) * physicalMeridionalSize (meanVelocity u)
        (t, (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2)) ≤ η)
    (hsource : ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ) :
    let C₀ := principalConstant (α / 2)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico a 0,
      let U := fun y => u (t, y)
      quadraticStretching χ U U ≤ α * vorticityGradientEnergy χ U +
        (C₀ * (η + ε + ε ^ 2 + 32 * ε ^ 4) / (-t) +
          2 * C₀ * C ^ 2 * (-t) ^ (-2 * η)) *
            (vorticityEnergy χ U + annularAllowance χ K) +
        2 * C₀ * annularAllowance χ K := by
  have hηhalf : η < 1 / 2 := by linarith
  have houter : ∀ t ∈ Ico a 0, ∀ x ∈ halfDisk R,
      x.1 ^ 2 + x.2 ^ 2 = R ^ 2 → |component (meanVelocity u) 1 (t, x)| ≤ K := by
    intro t ht x _ hsphere
    have hn : ‖meridian x‖ = R := by nlinarith [meridian_norm_sq x, norm_nonneg (meridian x)]
    have hm := norm_meanVel_le (meridian x) (U := fun y => u (t, y)) (M := K)
      (fun θ _ => (hsource t ht _ ⟨mem_closedBall_zero_iff.mpr (by rw [norm_rot, hn]),
        fun h => not_lt_of_ge hρR (by simpa only [mem_ball_zero_iff, norm_rot, hn] using h)⟩).1)
    exact (abs_component_le _ 1).trans hm
  obtain ⟨C, hC, hw⟩ := original_swirl_norm_all_prefixes ha ha0 hR hRr hη hηhalf hε
    hu hp heq hE hsize houter
  refine ⟨C, hC, ?_⟩
  intro t ht
  let U := fun y => u (t, y)
  let C₀ := principalConstant (α / 2)
  let A := annularAllowance χ K
  have ht' : t ∈ Ioo a₀ 0 := ⟨ha.trans_le ht.1, ht.2⟩
  have hs : 0 < -t := neg_pos.mpr ht.2
  have hG : ∀ q Z : ℝ, 0 ≤ q → ‖!₂[q, 0, Z]‖ ≤ R →
      physicalMeridionalSize (meanVelocity u) (t, (q, Z)) ≤ η / (-t) := by
    intro q Z hq hn
    have hh := hsize t ht !₂[q, 0, Z] (mem_closedBall_zero_iff.mpr hn)
    have he : (Real.sqrt ((!₂[q, 0, Z] : Space) 0 ^ 2 + (!₂[q, 0, Z] : Space) 1 ^ 2),
        (!₂[q, 0, Z] : Space) 2) = (q, Z) := by simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hq]
    rw [he] at hh
    exact (le_div_iff₀ hs).mpr (by nlinarith)
  have hb := full_stretching_on_cylinder hu ht' ht.2 hR hRr (hdiv t ht')
    (div_nonneg hη hs.le) hG hK (hsource t ht) hχ hχrot hsχ hsgrad
    (timeBarrier_nonneg hηhalf hC (sq_nonneg ε) ht.2.le) hε hα
    (fun x hx => hw t ht x (hsχ hx)) hE
  have hsq := timeBarrier_sq_bound (C := C) (ε := ε) hηquarter ht.2
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, principalConstant]; positivity
  have hYA : 0 ≤ vorticityEnergy χ U + A := add_nonneg
    (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (zero_le_one.trans (annularAllowance_ge_one χ hK))
  have hcoef : C₀ * (η / (-t) + timeBarrier η C (ε ^ 2) t ^ 2 + (ε + ε ^ 2) / (-t)) ≤
      C₀ * (η + ε + ε ^ 2 + 32 * ε ^ 4) / (-t) +
        2 * C₀ * C ^ 2 * (-t) ^ (-2 * η) := by
    calc
      _ ≤ C₀ * (η / (-t) + (2 * C ^ 2 * (-t) ^ (-2 * η) + 32 * ε ^ 4 / (-t)) +
          (ε + ε ^ 2) / (-t)) := mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add le_rfl hsq) le_rfl) hC₀
      _ = _ := by ring
  have hc := mul_le_mul_of_nonneg_right hcoef hYA
  dsimp only at hb ⊢
  linarith

/-- Both small parameters can be fixed independently of the cutoff,
the annulus and the unknown solution. -/
theorem exists_universal_time_threshold {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ η ε₀ : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      principalConstant (α / 2) * (η + ε + ε ^ 2 + 32 * ε ^ 4) ≤ δ := by
  let C₀ := principalConstant (α / 2)
  have hC : 0 < C₀ := by dsimp [C₀, principalConstant]; positivity
  let η := min (1 / 4 : ℝ) (δ / (2 * C₀))
  let ε₀ := min 1 (δ / (68 * C₀))
  refine ⟨η, ε₀, lt_min (by norm_num) (by positivity), min_le_left _ _,
    lt_min (by norm_num) (by positivity), ?_⟩
  intro ε hε he
  have hε1 : ε ≤ 1 := he.trans (min_le_left _ _)
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have hsq1 : ε ^ 2 ≤ 1 := hsq.trans hε1
  have hfour : ε ^ 4 ≤ ε := by
    nlinarith [mul_le_mul_of_nonneg_left hsq1 (sq_nonneg ε)]
  have hηprice := (le_div_iff₀ (show 0 < 2 * C₀ by positivity)).mp
    (show η ≤ δ / (2 * C₀) from min_le_right _ _)
  have hεprice := (le_div_iff₀ (show 0 < 68 * C₀ by positivity)).mp
    (he.trans (min_le_right _ _))
  change C₀ * (η + ε + ε ^ 2 + 32 * ε ^ 4) ≤ δ
  nlinarith [mul_le_mul_of_nonneg_left hsq hC.le, mul_le_mul_of_nonneg_left hfour hC.le]

end Mettapedia.FluidDynamics.NavierStokes.CIVFullStretchingPayment
