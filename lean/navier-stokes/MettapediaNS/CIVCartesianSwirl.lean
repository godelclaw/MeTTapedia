import MettapediaNS.CIVMeanSwirlBarrier
import MettapediaNS.CIVMeanRotationObservations

/-!
# The actual Cartesian swirl norm from the same meridian component

The reflection-defined vector swirl and the scalar component of the
original angular mean are identified on every physical rotation orbit.
The axis is included. The all-prefix bound retains its one constant.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCartesianSwirl

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricResidual (pack)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularSmooth CIVComponentRescaling
open CIVActualCirculation CIVCirculation CIVMeridionalReflection CIVMeanRotationObservations
open CIVMeanSwirlComparison CIVMeanSwirlBarrier CIVRecedingPhysicalObservers
open scoped Topology ContDiff

private theorem pack_eq (R Z : ℝ) : pack R 0 Z = !₂[R, 0, Z] := by
  ext i
  fin_cases i <;> simp [pack, coordinateVector]

private theorem meridian_norm_sq (x : Plane) :
    ‖meridian x‖ ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [meridian, pack, coordinateVector]

/-- On the meridian this is the genuine reflected vector, rather
than a separately prescribed scalar amplitude. -/
theorem norm_swirl_meridian (V : Space → Space) (R Z : ℝ) :
    ‖swirl V !₂[R, 0, Z]‖ = |V !₂[R, 0, Z] 1| := by
  have hr : reflect !₂[R, 0, Z] = !₂[R, 0, Z] := by
    ext i
    fin_cases i <;> simp [reflect]
  have hsq : ‖swirl V !₂[R, 0, Z]‖ ^ 2 = (V !₂[R, 0, Z] 1) ^ 2 := by
    unfold swirl reflected
    rw [hr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [reflect, PiLp.smul_apply, PiLp.sub_apply]
    ring
  nlinarith [norm_nonneg (swirl V !₂[R, 0, Z]), abs_nonneg (V !₂[R, 0, Z] 1),
    sq_abs (V !₂[R, 0, Z] 1)]

/-- Every original physical point uses one actual meridian value of
the same angular mean. Local germs suffice for the rotation extension. -/
theorem norm_swirl_le_on_cylinder {u : VelocityField} {a b r t R m : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hscalar : ∀ y ∈ halfDisk R, |component (meanVelocity u) 1 (t, y)| ≤ m)
    {x : Space} (hx : x ∈ closedBall (0 : Space) R) :
    ‖swirl (meanVel (fun y => u (t, y))) x‖ ≤ m := by
  obtain ⟨O, _, hi, _, E, _, hrot, hVE, hSE⟩ :=
    CIVLocalMixedStretching.exists_extension hu ht hR hRr
  obtain ⟨q, θ, hq, hxy⟩ := exists_meridian_orbit x
  let y : Space := !₂[q, 0, x 2]
  have hy : y ∈ closedBall (0 : Space) R := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rwa [hxy, norm_rot] at hx
  have hp : meridian (q, x 2) = y := by simp only [meridian, pack_eq, y]
  have hhalf : (q, x 2) ∈ halfDisk R := by
    refine ⟨hq, ?_⟩
    rw [← meridian_norm_sq, hp]
    exact sq_le_sq₀ (norm_nonneg _) hR.le |>.mpr (mem_closedBall_zero_iff.mp hy)
  have hh := hscalar (q, x 2) hhalf
  change |meanVel (fun z => u (t, z)) (meridian (q, x 2)) 1| ≤ m at hh
  rw [hp, hVE (hi hy)] at hh
  rw [hSE (hi hx), hxy, swirl_equivariant hrot, norm_rot, norm_swirl_meridian]
  exact hh

/-- The actual unforced original fluid's Cartesian mean swirl has the
same all-prefix allowance, with no new future norm or scalar hypothesis. -/
theorem original_swirl_norm_all_prefixes {u : VelocityField} {p : PressureField}
    {a₀ a ρ R η ε K : ℝ}
    (ha : a₀ < a) (ha0 : a < 0) (hR : 0 < R) (hRρ : R < ρ)
    (hη : 0 ≤ η) (hηhalf : η < 1 / 2) (hε : 0 ≤ ε)
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 ρ))
    (hp : ∀ t ∈ Ioo a₀ 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) ρ))
    (heq : ∀ t ∈ Ioo a₀ 0, ∀ y ∈ ball (0 : Space) ρ, navierStokesResidual u p t y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a₀ 0 ρ), weightedDefect u z ≤ ε)
    (hsize : ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R,
      (-t) * physicalMeridionalSize (meanVelocity u)
        (t, (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2)) ≤ η)
    (houter : ∀ t ∈ Ico a 0, ∀ x ∈ halfDisk R,
      x.1 ^ 2 + x.2 ^ 2 = R ^ 2 → |component (meanVelocity u) 1 (t, x)| ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R,
      ‖swirl (meanVel (fun y => u (t, y))) x‖ ≤ timeBarrier η C (ε ^ 2) t := by
  obtain ⟨C, hC, hb⟩ := original_swirl_all_prefixes ha ha0 hR.le hRρ hη hηhalf hε
    hu hp heq hE hsize houter
  refine ⟨C, hC, ?_⟩
  intro t ht x hx
  exact norm_swirl_le_on_cylinder hu ⟨ha.trans_le ht.1, ht.2⟩ hR hRρ (hb t ht) hx

end Mettapedia.FluidDynamics.NavierStokes.CIVCartesianSwirl
