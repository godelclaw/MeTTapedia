import MettapediaNS.CIVCoordinateGradient
import MettapediaNS.CIVLocalPressureGauge
import MettapediaNS.CIVClassicalAnnulus

/-!
# The original classical equation in the imported coordinates

Time moves to the second slot, and the ordinary coordinate chart changes
the spatial representation without changing the underlying physical field.
Derivative directions and both matrix indices are retained. All calculus
on the imported side uses the ordinary product space, as in CIV's classical
solution predicate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCoordinateMomentum

open Set Filter Function Metric
open CKN.Foundation.Parabolic
open _root_.NavierStokes.ProblemStatement
open SwirlBudget CIVCoordinateGradient CIVLocalPressureGauge
open scoped Topology ContDiff

def physicalPoint (z : Vec3 × ℝ) : SpaceTime := (z.2, WithLp.toLp 2 z.1)

def nativeVelocity (u : VelocityField) : ParabolicPoint → Vec3 :=
  fun z => coordinateVelocity (fun y => u (z.2, y)) z.1

def nativePressure (p : PressureField) : ParabolicPoint → ℝ :=
  fun z => p (physicalPoint z)

theorem physicalPoint_smooth : ContDiff ℝ ∞ physicalPoint := by
  have hT : ContDiff ℝ ∞ (fun x : Vec3 => (WithLp.toLp 2 x : Space)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff
  exact contDiff_snd.prodMk (hT.comp contDiff_fst)

theorem physicalPoint_mem_unit {z : Vec3 × ℝ} (hz : z ∈ CIV.unitCylinder) :
    physicalPoint z ∈ CIVLocalCutoff.cylinder (-1) 0 1 := by
  refine ⟨hz.2, mem_ball_zero_iff.mpr ?_⟩
  have hx : vec3EuclideanNorm z.1 < 1 := by simpa only [mem_vec3Ball, sub_zero] using hz.1
  rwa [vec3EuclideanNorm_eq_l2] at hx

theorem nativeVelocity_contDiffOn {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1)) :
    ContDiffOn ℝ ∞ (fun z : Vec3 × ℝ => nativeVelocity u z) CIV.unitCylinder := by
  have hc := hu.comp physicalPoint_smooth.contDiffOn (fun _ hz => physicalPoint_mem_unit hz)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff.comp_contDiffOn hc

theorem nativePressure_contDiffOn {p : PressureField}
    (hp : ContDiffOn ℝ ∞ p (CIVLocalCutoff.cylinder (-1) 0 1)) :
    ContDiffOn ℝ ∞ (fun z : Vec3 × ℝ => nativePressure p z) CIV.unitCylinder :=
  hp.comp physicalPoint_smooth.contDiffOn (fun _ hz => physicalPoint_mem_unit hz)

theorem native_velocity_norm (u : VelocityField) (z : Vec3 × ℝ) :
    vec3EuclideanNorm (nativeVelocity u z) = ‖u (physicalPoint z)‖ := by
  rw [vec3EuclideanNorm_eq_l2]
  rfl

theorem spatialPartial_velocity {u : VelocityField} {t : ℝ} {x : Vec3}
    (hu : DifferentiableAt ℝ (fun y => u (t, y)) (WithLp.toLp 2 x)) (i j : Fin 3) :
    CKN.spatialPartial (fun z => nativeVelocity u z i) j (x, t) =
      spatialDerivative u t (WithLp.toLp 2 x) (coordinateVector j) i := by
  exact (coordinateGradient_eq_partial hu i j).symm

theorem spatialPartial_pressure {p : PressureField} {t : ℝ} {x : Vec3}
    (hp : DifferentiableAt ℝ (fun y => p (t, y)) (WithLp.toLp 2 x)) (j : Fin 3) :
    CKN.spatialPartial (nativePressure p) j (x, t) =
      fderiv ℝ (fun y => p (t, y)) (WithLp.toLp 2 x) (coordinateVector j) := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h := hp.hasFDerivAt.comp x T.hasFDerivAt
  exact congrArg (fun L : Vec3 →L[ℝ] ℝ => L (Pi.single j 1)) h.fderiv

theorem timePartial_velocity {u : VelocityField} {t : ℝ} {x : Vec3}
    (hu : DifferentiableAt ℝ (fun s => u (s, WithLp.toLp 2 x)) t) (i : Fin 3) :
    CKN.timePartial (fun z => nativeVelocity u z i) (x, t) =
      temporalDerivative u t (WithLp.toLp 2 x) i := by
  have h := (EuclideanSpace.proj i).hasFDerivAt.comp t hu.hasFDerivAt
  exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h.fderiv

private theorem coordinate_repr (v : Space) : ∑ i : Fin 3, v i • coordinateVector i = v := by
  ext j
  simp [coordinateVector, Pi.single_apply]

theorem linear_apply_coordinates (A : Space →L[ℝ] Space) (v : Space) :
    A v = ∑ i : Fin 3, v i • A (coordinateVector i) := by
  conv_lhs => rw [← coordinate_repr v]
  simp only [map_sum, map_smul]

private theorem norm_le_sum_abs (v : Space) : ‖v‖ ≤ ∑ i : Fin 3, |v i| := by
  calc
    ‖v‖ = ‖∑ i : Fin 3, v i • coordinateVector i‖ := congrArg norm (coordinate_repr v).symm
    _ ≤ ∑ i : Fin 3, ‖v i • coordinateVector i‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, |v i| := by simp [norm_smul, coordinateVector, Real.norm_eq_abs]

/-- The physical operator norm is bounded by the same absolute coordinate
sum that the imported annular estimate actually controls. -/
theorem opNorm_le_sum_abs (A : Space →L[ℝ] Space) :
    ‖A‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |A (coordinateVector j) i| := by
  apply A.opNorm_le_bound (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  intro y
  calc
    ‖A y‖ = ‖∑ j : Fin 3, y j • A (coordinateVector j)‖ :=
      congrArg norm (linear_apply_coordinates A y)
    _ ≤ ∑ j : Fin 3, |y j| * ‖A (coordinateVector j)‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        (norm_sum_le (s := Finset.univ) (f := fun j : Fin 3 => y j • A (coordinateVector j)))
    _ ≤ ∑ j : Fin 3, ‖y‖ * ∑ i : Fin 3, |A (coordinateVector j) i| := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j)
        (norm_le_sum_abs _) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ j : Fin 3, ∑ i : Fin 3, |A (coordinateVector j) i|) * ‖y‖ := by
      simp only [Finset.mul_sum, mul_comm]
    _ = (∑ i : Fin 3, ∑ j : Fin 3, |A (coordinateVector j) i|) * ‖y‖ := by
      rw [Finset.sum_comm]

theorem derivative_norm_le_velSum1 {u : VelocityField} {t : ℝ} {x : Vec3}
    (hu : DifferentiableAt ℝ (fun y => u (t, y)) (WithLp.toLp 2 x)) :
    ‖spatialDerivative u t (WithLp.toLp 2 x)‖ ≤ CIV.velSum1 (nativeVelocity u) (x, t) := by
  calc
    ‖spatialDerivative u t (WithLp.toLp 2 x)‖ ≤
        ∑ i : Fin 3, ∑ j : Fin 3,
          |spatialDerivative u t (WithLp.toLp 2 x) (coordinateVector j) i| :=
      opNorm_le_sum_abs _
    _ = CIV.velSum1 (nativeVelocity u) (x, t) := by
      simp only [CIV.velSum1, spatialPartial_velocity hu]

theorem spatialSecondPartial_velocity_diag {u : VelocityField} {t r : ℝ} {x : Vec3}
    (hu : ContDiffOn ℝ ∞ (fun y => u (t, y)) (ball (0 : Space) r))
    (hx : (WithLp.toLp 2 x : Space) ∈ ball (0 : Space) r) (i j : Fin 3) :
    CKN.spatialSecondPartial (fun z => nativeVelocity u z i) j j (x, t) =
      fderiv ℝ (fun y => spatialDerivative u t y (coordinateVector j))
        (WithLp.toLp 2 x) (coordinateVector j) i := by
  let v : VelocityField := fun q => spatialDerivative u q.1 q.2 (coordinateVector j)
  have hv : ContDiffOn ℝ ∞ (fun y => v (t, y)) (ball (0 : Space) r) :=
    (hu.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hT : Continuous (fun y : Vec3 => (WithLp.toLp 2 y : Space)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous
  have he : (fun y : Vec3 => CKN.spatialPartial (fun z => nativeVelocity u z i) j (y, t))
      =ᶠ[𝓝 x] (fun y : Vec3 => nativeVelocity v (y, t) i) := by
    filter_upwards [hT.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx)] with y hy
    exact spatialPartial_velocity ((hu.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)) i j
  change fderiv ℝ (fun y : Vec3 =>
    CKN.spatialPartial (fun z => nativeVelocity u z i) j (y, t)) x (Pi.single j 1) = _
  rw [he.fderiv_eq]
  exact spatialPartial_velocity ((hv.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
    (by simp)) i j

theorem native_advection {u : VelocityField} {t : ℝ} {x : Vec3}
    (hu : DifferentiableAt ℝ (fun y => u (t, y)) (WithLp.toLp 2 x)) (i : Fin 3) :
    (∑ j : Fin 3, nativeVelocity u (x, t) j *
      CKN.spatialPartial (fun z => nativeVelocity u z i) j (x, t)) =
      advection u t (WithLp.toLp 2 x) i := by
  simp_rw [spatialPartial_velocity hu]
  have he := congrArg (fun v : Space => v i)
    (linear_apply_coordinates (spatialDerivative u t (WithLp.toLp 2 x))
      (u (t, WithLp.toLp 2 x)))
  simpa [advection, nativeVelocity, coordinateVelocity] using he.symm

theorem native_laplacian {u : VelocityField} {t r : ℝ} {x : Vec3}
    (hu : ContDiffOn ℝ ∞ (fun y => u (t, y)) (ball (0 : Space) r))
    (hx : (WithLp.toLp 2 x : Space) ∈ ball (0 : Space) r) (i : Fin 3) :
    (∑ j : Fin 3, CKN.spatialSecondPartial (fun z => nativeVelocity u z i) j j (x, t)) =
      spatialLaplacian u t (WithLp.toLp 2 x) i := by
  simp_rw [spatialSecondPartial_velocity_diag hu hx]
  simp [spatialLaplacian]

theorem pressureGradient_component (p : PressureField) (t : ℝ) (x : Space) (i : Fin 3) :
    pressureGradient p t x i = fderiv ℝ (fun y => p (t, y)) x (coordinateVector i) := by
  simp [pressureGradient, coordinateVector, Pi.single_apply]

private theorem slice_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : SpaceTime → F} {t : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1)) (ht : t ∈ Ioo (-1) 0) :
    ContDiffOn ℝ ∞ (fun y : Space => u (t, y)) (ball (0 : Space) 1) := by
  exact hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => ⟨ht, hy⟩)

/-- The complete native momentum expression is exactly the physical residual
of the same velocity and pressure, at viscosity one. -/
theorem momentum_residual_coordinate {u : VelocityField} {p : PressureField}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1))
    (hp : ContDiffOn ℝ ∞ p (CIVLocalCutoff.cylinder (-1) 0 1))
    {z : Vec3 × ℝ} (hz : z ∈ CIV.unitCylinder) (i : Fin 3) :
    CKN.timePartial (fun w => nativeVelocity u w i) z +
        ∑ j, nativeVelocity u z j * CKN.spatialPartial (fun w => nativeVelocity u w i) j z -
        ∑ j, CKN.spatialSecondPartial (fun w => nativeVelocity u w i) j j z +
        CKN.spatialPartial (nativePressure p) i z =
      navierStokesResidual u p z.2 (WithLp.toLp 2 z.1) i := by
  rcases z with ⟨x, t⟩
  have hphys := physicalPoint_mem_unit hz
  change (t ∈ Ioo (-1 : ℝ) 0 ∧ (WithLp.toLp 2 x : Space) ∈ ball (0 : Space) 1) at hphys
  have hs := slice_contDiff hu hphys.1
  have hdiff := (hs.contDiffAt (isOpen_ball.mem_nhds hphys.2)).differentiableAt (by simp)
  have hpdiff := ((slice_contDiff hp hphys.1).contDiffAt
    (isOpen_ball.mem_nhds hphys.2)).differentiableAt (by simp)
  have hmem : (t, WithLp.toLp 2 x) ∈ CIVLocalCutoff.cylinder (-1) 0 1 := hphys
  have huq := hu.contDiffAt ((CIVLocalCutoff.cylinder_isOpen (-1) 0 1).mem_nhds hmem)
  have ht : DifferentiableAt ℝ (fun s => u (s, WithLp.toLp 2 x)) t :=
    (huq.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  rw [timePartial_velocity ht i, native_advection hdiff i, native_laplacian hs hphys.2 i,
    spatialPartial_pressure hpdiff i, ← pressureGradient_component]
  simp [navierStokesResidual]

theorem native_classical_of_physical {u : VelocityField} {p : PressureField}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1))
    (hp : ContDiffOn ℝ ∞ p (CIVLocalCutoff.cylinder (-1) 0 1))
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      navierStokesResidual u p t x = 0)
    (hdiv : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      spatialDivergence u t x = 0) :
    CIV.IsClassicalSolutionOn (nativeVelocity u) (nativePressure p) 0 CIV.unitCylinder := by
  refine ⟨nativeVelocity_contDiffOn hu, nativePressure_contDiffOn hp, contDiffOn_const, ?_, ?_⟩
  · rintro ⟨x, t⟩ hz i
    rw [momentum_residual_coordinate hu hp hz]
    have hphys := physicalPoint_mem_unit hz
    rw [heq t hphys.1 (WithLp.toLp 2 x) hphys.2]
    rfl
  · rintro ⟨x, t⟩ hz
    have hphys := physicalPoint_mem_unit hz
    change (t ∈ Ioo (-1 : ℝ) 0 ∧ (WithLp.toLp 2 x : Space) ∈ ball (0 : Space) 1) at hphys
    have hd := ((slice_contDiff hu hphys.1).contDiffAt
      (isOpen_ball.mem_nhds hphys.2)).differentiableAt (by simp)
    simp_rw [spatialPartial_velocity hd]
    exact hdiv t hphys.1 (WithLp.toLp 2 x) hphys.2

/-- A smooth native pressure is produced from the actual local equation,
while the raw pressure remains available for terminal energy and suitability.
No terminal norm or suitable class of the centred gauge is asserted. -/
theorem native_classical_of_original {u : VelocityField} {p : PressureField}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-1) 0 1))
    (hp : ∀ t ∈ Ioo (-1 : ℝ) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) 1))
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      navierStokesResidual u p t x = 0)
    (hdiv : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
      spatialDivergence u t x = 0) :
    CIV.IsClassicalSolutionOn (nativeVelocity u) (nativePressure (centeredPressure p))
      0 CIV.unitCylinder := by
  apply native_classical_of_physical hu (centeredPressure_contDiffOn_cylinder hu hp heq)
  · intro t ht x hx
    rw [centeredPressure_residual]
    exact heq t ht x hx
  · exact hdiv

end Mettapedia.FluidDynamics.NavierStokes.CIVCoordinateMomentum
