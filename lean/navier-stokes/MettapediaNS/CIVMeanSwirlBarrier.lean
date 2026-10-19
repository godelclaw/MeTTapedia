import MettapediaNS.CIVMeanSwirlComparison
import MettapediaNS.CIVRecedingPhysicalObservers

/-!
# One mean-swirl barrier for every negative-time prefix

The source allowance comes from the actual angular defect. Its coefficient
is quadratic in that defect, and the remaining constant uses one initial
slice and the outer sphere. No terminal interior bound enters the constant.
The comparison uses unit viscosity, as does the local momentum residual.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeanSwirlBarrier

open Set Filter Function MeasureTheory Metric
open CIVCirculation CIVMeanSwirlEquation CIVMeanSwirlComparison
open CIVLocalMeanSwirlEquation CIVComponentRescaling CIVMeridianProfiles
open CIVAngularSmooth CIVAngularEquation CIVActualCirculation
open CIVRecedingPhysicalObservers CIVActualPotentialEquation CIVSwirlAxisBound
open SwirlBudget AveragedSwirl
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open scoped Topology ContDiff

/-- The constant `C` is shared by all compact time prefixes. -/
def timeBarrier (η C K t : ℝ) : ℝ :=
  C * (-t) ^ (-η) + K / (1 / 2 - η) * (-t) ^ (-(1 / 2 : ℝ))

theorem timeBarrier_nonneg {η C K t : ℝ} (hη : η < 1 / 2)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (ht : t ≤ 0) : 0 ≤ timeBarrier η C K t := by
  exact add_nonneg (mul_nonneg hC (Real.rpow_nonneg (neg_nonneg.mpr ht) _))
    (mul_nonneg (div_nonneg hK (by linarith)) (Real.rpow_nonneg (neg_nonneg.mpr ht) _))

/-- The source is exactly the available amplitude price, with no
derivatives of the internally generated force. -/
theorem timeBarrier_hasDerivAt {η C K t : ℝ} (hη : η ≠ 1 / 2) (ht : t < 0) :
    HasDerivAt (timeBarrier η C K)
      (η / (-t) * timeBarrier η C K t + K / ((-t) * Real.sqrt (-t))) t := by
  have hp : 0 < -t := neg_pos.mpr ht
  have hd₁ := ((hasDerivAt_id t).neg.rpow_const (p := -η) (Or.inl hp.ne')).const_mul C
  have hd₂ := ((hasDerivAt_id t).neg.rpow_const (p := -(1 / 2 : ℝ))
    (Or.inl hp.ne')).const_mul (K / (1 / 2 - η))
  dsimp only [Pi.neg_apply, id_eq] at hd₁ hd₂
  convert! hd₁.add hd₂ using 1
  dsimp only [timeBarrier]
  rw [Real.rpow_sub_one hp.ne', Real.rpow_sub_one hp.ne']
  simp only [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  have hden : 1 - η * 2 ≠ 0 := by intro hh; apply hη; linarith
  field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne', sub_ne_zero.mpr (Ne.symm hη)]
  field_simp [hden]
  ring

/-- A time-only barrier pays a possibly nonzero swirl source whenever
the radial compression is below the supplied time-dependent threshold. -/
theorem abs_le_power_barrier {S V W : Profile} (δ a b R η C K : ℝ)
    (hR : 0 ≤ R) (hb0 : b < 0) (hη : 0 ≤ η) (hηhalf : η < 1 / 2)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ContinuousOn S (Icc a b ×ˢ halfDisk R))
    (hi : ∀ x ∈ halfDisk R, |S (a, x)| ≤ timeBarrier η C K a)
    (hb : ∀ t ∈ Icc a b, ∀ x ∈ halfDisk R, x ∉ innerHalfDisk R →
      |S (t, x)| ≤ timeBarrier η C K t)
    (hr : ∀ t ∈ Ioc a b, ∀ x ∈ innerHalfDisk R,
      ContDiffAt ℝ 2 (fun z => S (t, z)) x ∧ DifferentiableAt ℝ (fun s => S (s, x)) t)
    (hvr : ∀ t ∈ Ioc a b, ∀ x ∈ innerHalfDisk R,
      -(η / (-t)) ≤ V (t, x) / x.1)
    (hsource : ∀ t ∈ Ioc a b, ∀ x ∈ innerHalfDisk R,
      |swirlOperator δ V W S t x| ≤ K / ((-t) * Real.sqrt (-t))) :
    ∀ t ∈ Icc a b, ∀ x ∈ halfDisk R, |S (t, x)| ≤ timeBarrier η C K t := by
  have ht0 (t : ℝ) (ht : t ≤ b) : t < 0 := ht.trans_lt hb0
  have hd (t : ℝ) (ht : t ≤ b) := timeBarrier_hasDerivAt
    (C := C) (K := K) (ne_of_lt hηhalf) (ht0 t ht)
  apply abs_le_time_barrier (S := S) (V := V) (W := W) δ (η / (-b)) a b R hR hc
    (fun t ht => (hd t ht.2).continuousAt.continuousWithinAt) hi hb hr
    (fun t ht => (hd t ht.2).differentiableAt)
  · intro t ht x hx
    have hq : η / (-t) ≤ η / (-b) :=
      div_le_div_of_nonneg_left hη (neg_pos.mpr hb0) (by linarith [ht.2])
    have hv := hvr t ht x hx
    have hz : 0 ≤ 1 / x.1 ^ 2 := one_div_nonneg.mpr (sq_nonneg _)
    linarith
  · intro t ht x hx
    rw [(hd t ht.2).deriv]
    have hv := hvr t ht x hx
    have hz : 0 ≤ 1 / x.1 ^ 2 := one_div_nonneg.mpr (sq_nonneg _)
    have hp := mul_nonneg (show 0 ≤ η / (-t) + V (t, x) / x.1 + 1 / x.1 ^ 2 by linarith)
      (timeBarrier_nonneg hηhalf hC hK (ht0 t ht.2).le)
    linarith [hsource t ht x hx]

private theorem meridian_norm_sq (x : Plane) :
    ‖meridian x‖ ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [meridian, _root_.NavierStokes.AxisymmetricResidual.pack, coordinateVector]

private theorem meridian_lt {R ρ : ℝ} (hR : 0 ≤ R) (hρ : R < ρ)
    {x : Plane} (hx : x ∈ halfDisk R) : ‖meridian x‖ < ρ := by
  have hh : ‖meridian x‖ ^ 2 ≤ R ^ 2 := by rw [meridian_norm_sq]; exact hx.2
  nlinarith [norm_nonneg (meridian x)]

private theorem radial_le_size {v : VelocityField} {t : ℝ} {x : Plane} (hx : x.1 ≠ 0) :
    |component v 0 (t, x) / x.1| ≤ physicalMeridionalSize v (t, x) := by
  have hh : |radialCoefficient v (t, x)| ≤ physicalMeridionalSize v (t, x) := by
    unfold physicalMeridionalSize
    linarith [abs_nonneg (CIVPartialDiffusion.directional
      (CIVComponentRescaling.spaceDirection 1) (component v 2) (t, x)),
      abs_nonneg (CIVPartialDiffusion.directional
      (CIVComponentRescaling.spaceDirection 0) (component v 0) (t, x)),
      abs_nonneg (CIVPartialDiffusion.directional
      (CIVComponentRescaling.spaceDirection 1) (component v 0) (t, x))]
  simpa [radialCoefficient, axisQuotient, hx] using hh

/-- On the original unforced fluid, one finite constant obtained from
one smooth initial slice and a uniform outer-sphere bound controls the
mean swirl on every compact prefix. The meridional observer is exactly
the one controlled by the geometric-rigidity theorem. -/
theorem original_swirl_all_prefixes {u : VelocityField} {p : PressureField}
    {a₀ a ρ R η ε K : ℝ}
    (ha : a₀ < a) (ha0 : a < 0) (hR : 0 ≤ R) (hRρ : R < ρ)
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico a 0, ∀ x ∈ halfDisk R,
      |component (meanVelocity u) 1 (t, x)| ≤ timeBarrier η C (ε ^ 2) t := by
  let S := component (meanVelocity u) 1
  have hS : ContDiffOn ℝ ∞ S (meridianDomain a₀ 0 ρ) :=
    component_contDiffOn (meanVelocity_contDiffOn_cylinder hu) 1
  have hmem (t : ℝ) (ht : t ∈ Ico a 0) (x : Plane) (hx : x ∈ halfDisk R) :
      (t, x) ∈ meridianDomain a₀ 0 ρ :=
    ⟨⟨ha.trans_le ht.1, ht.2⟩, mem_ball_zero_iff.mpr (meridian_lt hR hRρ hx)⟩
  have hslice : ContinuousOn (fun x : Plane => |S (a, x)|) (halfDisk R) :=
    ((hS.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => hmem a ⟨le_rfl, ha0⟩ x hx))).abs
  obtain ⟨M, hM⟩ := (halfDisk_isCompact hR).bddAbove_image hslice
  let L := max (max M K) 0
  let C := L * (-a) ^ η
  have hL : 0 ≤ L := le_max_right _ _
  have hC : 0 ≤ C := mul_nonneg hL (Real.rpow_nonneg (neg_pos.mpr ha0).le _)
  have hfloor (t : ℝ) (ht : t ∈ Ico a 0) : L ≤ timeBarrier η C (ε ^ 2) t := by
    have hpow : (-a) ^ (-η) ≤ (-t) ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos (neg_pos.mpr ht.2) (by linarith [ht.1]) (neg_nonpos.mpr hη)
    have hstart : C * (-a) ^ (-η) = L := by
      dsimp [C]
      rw [Real.rpow_neg (neg_pos.mpr ha0).le]
      simp [(Real.rpow_pos_of_pos (neg_pos.mpr ha0) η).ne']
    have hh := mul_le_mul_of_nonneg_left hpow hC
    rw [hstart] at hh
    exact hh.trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (sq_nonneg ε) (by linarith))
        (Real.rpow_nonneg (neg_pos.mpr ht.2).le _)))
  refine ⟨C, hC, ?_⟩
  intro t ht x hx
  have hprefix : ∀ b ∈ Ico a 0, ∀ s ∈ Icc a b, ∀ y ∈ halfDisk R,
      |S (s, y)| ≤ timeBarrier η C (ε ^ 2) s := by
    intro b hb
    have htime (s : ℝ) (hs : s ∈ Icc a b) : s ∈ Ico a 0 :=
      ⟨hs.1, hs.2.trans_lt hb.2⟩
    apply abs_le_power_barrier (S := S) (V := component (meanVelocity u) 0)
      (W := component (meanVelocity u) 2) 1 a b R η C (ε ^ 2)
      hR hb.2 hη hηhalf hC (sq_nonneg ε)
    · exact hS.continuousOn.mono (fun q hq => hmem q.1 (htime _ hq.1) q.2 hq.2)
    · intro y hy
      have hm : |S (a, y)| ≤ M := hM (mem_image_of_mem _ hy)
      exact hm.trans ((le_max_left M K).trans ((le_max_left _ 0).trans (hfloor a ⟨le_rfl, ha0⟩)))
    · intro s hs y hy hn
      rcases halfDisk_boundary hy hn with haxis | hsphere
      · have he : y = (0, y.2) := Prod.ext haxis rfl
        have hz := original_swirl_axis_zero (hu.of_le (by simp))
          (show s ∈ Ioo a₀ 0 from ⟨ha.trans_le hs.1, hs.2.trans_lt hb.2⟩)
          (show ‖meridian (0, y.2)‖ < ρ from by rw [← he]; exact meridian_lt hR hRρ hy)
        change |component (meanVelocity u) 1 (s, y)| ≤ _
        rw [he, hz, abs_zero]
        exact timeBarrier_nonneg hηhalf hC (sq_nonneg ε) (hs.2.trans_lt hb.2).le
      · exact (houter s (htime s hs) y hy hsphere).trans
          ((le_max_right M K).trans ((le_max_left _ 0).trans (hfloor s (htime s hs))))
    · intro s hs y hy
      have hq := hmem s (htime s ⟨hs.1.le, hs.2⟩) y (innerHalfDisk_subset R hy)
      have hlocal := hS.contDiffAt ((meridianDomain_isOpen _ _ _).mem_nhds hq)
      constructor
      · exact ((hlocal.comp y
          (contDiff_const.prodMk contDiff_id).contDiffAt)).of_le (by simp)
      · exact ((hlocal.comp s
          (contDiff_id.prodMk contDiff_const).contDiffAt)).differentiableAt (by simp)
    · intro s hs y hy
      have hn : ‖meridian y‖ ≤ R := by
        nlinarith [meridian_norm_sq y, norm_nonneg (meridian y), hy.2]
      have hh := hsize s (htime s ⟨hs.1.le, hs.2⟩) (meridian y)
        (mem_closedBall_zero_iff.mpr hn)
      have hcoord : (Real.sqrt ((meridian y) 0 ^ 2 + (meridian y) 1 ^ 2), (meridian y) 2) = y := by
        simp [meridian, _root_.NavierStokes.AxisymmetricResidual.pack, coordinateVector,
          Real.sqrt_sq_eq_abs, abs_of_pos hy.1]
      rw [hcoord] at hh
      have hr := radial_le_size (v := meanVelocity u) (t := s) hy.1.ne'
      have hp : 0 < -s := neg_pos.mpr (hs.2.trans_lt hb.2)
      have hsiz : physicalMeridionalSize (meanVelocity u) (s, y) ≤ η / (-s) :=
        (le_div_iff₀ hp).mpr (by nlinarith)
      exact (abs_le.mp (hr.trans hsiz)).1
    · intro s hs y hy
      exact original_swirl_source_bound hu (hp s ⟨ha.trans_le hs.1.le, hs.2.trans_lt hb.2⟩)
        ⟨ha.trans_le hs.1.le, hs.2.trans_lt hb.2⟩ (hs.2.trans_lt hb.2)
        (meridian_lt hR hRρ (innerHalfDisk_subset R hy)) hy.1.ne'
        (heq s ⟨ha.trans_le hs.1.le, hs.2.trans_lt hb.2⟩) hε hE
  exact hprefix t ht t ⟨ht.1, le_rfl⟩ x hx

end Mettapedia.FluidDynamics.NavierStokes.CIVMeanSwirlBarrier
