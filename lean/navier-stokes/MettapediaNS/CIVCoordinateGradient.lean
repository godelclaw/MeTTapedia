import MettapediaNS.CIVInnerBallGradient
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Physical gradient and volume under the coordinate interface

The coordinate velocity, derivative indices, Euclidean balls and product
volume are identified exactly. The spatial type is `Fin 3 → ℝ`, and
time is moved to the second slot. No weak-derivative hypothesis or
suitable-solution identification is asserted by these classical maps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCoordinateGradient

open Set Filter Function MeasureTheory Metric InnerProductSpace
open _root_.NavierStokes.ProblemStatement (VelocityField coordinateVector)
open SwirlBudget CIVAngularTensor CIVInnerBallGradient
open EulerSmoothLimit
open scoped Topology ContDiff

def spatialChart : Space ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm

private theorem toLp_spatialChart (x : Space) : WithLp.toLp 2 (spatialChart x) = x := rfl

def spaceTimeChart : (ℝ × Space) ≃ᵐ ((Fin 3 → ℝ) × ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr spatialChart).trans MeasurableEquiv.prodComm

private theorem spaceTimeChart_apply (q : ℝ × Space) :
    spaceTimeChart q = (spatialChart q.2, q.1) := rfl

def coordinateBall (ℓ : ℝ) : Set (Fin 3 → ℝ) :=
  {x | Real.sqrt (∑ i : Fin 3, x i ^ 2) < ℓ}

def coordinateCylinder (a b ℓ : ℝ) : Set ((Fin 3 → ℝ) × ℝ) :=
  coordinateBall ℓ ×ˢ Ioo a b

def coordinateVelocity (U : Space → Space) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (U (WithLp.toLp 2 x)).ofLp

/-- First index is the velocity component; second index is the
spatial derivative direction. -/
def coordinateGradient (U : Space → Space) (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  fderiv ℝ U (WithLp.toLp 2 x) (e j) i

theorem spatialChart_volume : MeasurePreserving spatialChart volume volume :=
  PiLp.volume_preserving_ofLp (Fin 3)

theorem spaceTimeChart_volume : MeasurePreserving spaceTimeChart volume volume := by
  exact (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod spatialChart_volume)

theorem coordinateNorm_eq (x : Fin 3 → ℝ) :
    Real.sqrt (∑ i : Fin 3, x i ^ 2) = ‖(WithLp.toLp 2 x : Space)‖ := by
  have hh : ‖(WithLp.toLp 2 x : Space)‖ ^ 2 = ∑ i : Fin 3, x i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [← hh, Real.sqrt_sq (norm_nonneg _)]

theorem spatialChart_preimage_ball (ℓ : ℝ) :
    spatialChart ⁻¹' coordinateBall ℓ = ball (0 : Space) ℓ := by
  ext x
  simp only [mem_preimage, coordinateBall, mem_ofPred_eq, coordinateNorm_eq, spatialChart]
  exact mem_ball_zero_iff.symm

theorem spaceTimeChart_preimage_cylinder (a b ℓ : ℝ) :
    spaceTimeChart ⁻¹' coordinateCylinder a b ℓ = CIVLocalCutoff.cylinder a b ℓ := by
  ext q
  change (spatialChart q.2 ∈ coordinateBall ℓ ∧ q.1 ∈ Ioo a b) ↔
    (q.1 ∈ Ioo a b ∧ q.2 ∈ ball (0 : Space) ℓ)
  rw [← spatialChart_preimage_ball ℓ]
  exact and_comm

/-- The coordinate matrix entries are the actual coordinate derivatives
of the transported original velocity, with both indices retained. -/
theorem coordinateGradient_eq_partial {U : Space → Space} {x : Fin 3 → ℝ}
    (hU : DifferentiableAt ℝ U (WithLp.toLp 2 x)) (i j : Fin 3) :
    coordinateGradient U x i j =
      fderiv ℝ (fun y => coordinateVelocity U y i) x (Pi.single j 1) := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h := (EuclideanSpace.proj i).hasFDerivAt.comp x
    (hU.hasFDerivAt.comp x T.hasFDerivAt)
  have hh := congrArg (fun A : (Fin 3 → ℝ) →L[ℝ] ℝ => A (Pi.single j 1)) h.fderiv
  have hh' := hh.symm
  change coordinateGradient U x i j =
    fderiv ℝ (fun y => coordinateVelocity U y i) x (Pi.single j 1) at hh'
  exact hh'

/-- The physical Frobenius density agrees exactly, without replacing
it by the ambient supremum norm of a coordinate matrix. -/
theorem coordinateGradient_sq_eq (U : Space → Space) (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, coordinateGradient U x i j ^ 2) =
      derivativeSq U (WithLp.toLp 2 x) := by
  rw [Finset.sum_comm]
  simp only [coordinateGradient, derivativeSq, EuclideanSpace.real_norm_sq_eq]

/-- The native supremum matrix norm and the physical Frobenius density
have explicit universal constants. No cutoff or fluid-dependent norm
equivalence constant enters the interface. -/
theorem coordinateGradient_norm_bounds (U : Space → Space) (x : Fin 3 → ℝ) :
    ‖coordinateGradient U x‖ ^ 2 ≤ derivativeSq U (WithLp.toLp 2 x) ∧
    derivativeSq U (WithLp.toLp 2 x) ≤ 9 * ‖coordinateGradient U x‖ ^ 2 := by
  rw [← coordinateGradient_sq_eq]
  let A := coordinateGradient U x
  let F := ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (A i j)))
  have he (i j : Fin 3) : A i j ^ 2 ≤ F :=
    (Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun m _ => sq_nonneg (A k m)))
        (Finset.mem_univ i))
  have hn : ‖A‖ ≤ Real.sqrt F := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg F)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg F)).mpr
    intro j
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg F)).mp
    rw [sq_abs, Real.sq_sqrt hF]
    exact he i j
  have hlow := (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg F)).mpr hn
  rw [Real.sq_sqrt hF] at hlow
  have hentry (i j : Fin 3) : A i j ^ 2 ≤ ‖A‖ ^ 2 := by
    have hh := (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
    have hh' := (sq_le_sq₀ (norm_nonneg (A i j)) (norm_nonneg A)).mpr hh
    simpa only [Real.norm_eq_abs, sq_abs] using hh'
  have hhigh : F ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖A‖ ^ 2 :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hhigh
  exact ⟨hlow, by nlinarith⟩

/-- Exact spatial ball-volume transport of the original derivative. -/
theorem ballEnergy_coordinate_integral (U : Space → Space) (ℓ : ℝ) :
    ballEnergy U ℓ = ∫ x in coordinateBall ℓ,
      ∑ i : Fin 3, ∑ j : Fin 3, coordinateGradient U x i j ^ 2 := by
  have hh := spatialChart_volume.setIntegral_preimage_emb spatialChart.measurableEmbedding
    (fun x => ∑ i : Fin 3, ∑ j : Fin 3, coordinateGradient U x i j ^ 2) (coordinateBall ℓ)
  rw [spatialChart_preimage_ball] at hh
  simp only [coordinateGradient_sq_eq, toLp_spatialChart] at hh
  simpa only [ballEnergy, coordinateGradient_sq_eq] using hh

/-- Product volume and time-space order are both transported by the
same measurable equivalence, on the actual open backward cylinder. -/
theorem cylinder_gradient_coordinate_integral (u : VelocityField) (a b ℓ : ℝ) :
    (∫ q in CIVLocalCutoff.cylinder a b ℓ, derivativeSq (fun y => u (q.1, y)) q.2) =
      ∫ z in coordinateCylinder a b ℓ,
        ∑ i : Fin 3, ∑ j : Fin 3, coordinateGradient (fun y => u (z.2, y)) z.1 i j ^ 2 := by
  have hh := spaceTimeChart_volume.setIntegral_preimage_emb spaceTimeChart.measurableEmbedding
    (fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      coordinateGradient (fun y => u (z.2, y)) z.1 i j ^ 2) (coordinateCylinder a b ℓ)
  rw [spaceTimeChart_preimage_cylinder] at hh
  simp only [coordinateGradient_sq_eq, spaceTimeChart_apply, toLp_spatialChart] at hh
  simpa only [coordinateGradient_sq_eq] using hh

/-- Changing the time interval from open to closed at its top changes
no space-time integral: the equality is proved for restricted product
volume, including arbitrary values on the terminal slice. -/
theorem coordinate_cylinder_top_integral (F : ((Fin 3 → ℝ) × ℝ) → ℝ) (a b ℓ : ℝ) :
    (∫ z in coordinateBall ℓ ×ˢ Ioc a b, F z) = ∫ z in coordinateCylinder a b ℓ, F z := by
  change (∫ z, F z ∂((volume.prod volume).restrict (coordinateBall ℓ ×ˢ Ioc a b))) =
    ∫ z, F z ∂((volume.prod volume).restrict (coordinateBall ℓ ×ˢ Ioo a b))
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, ← restrict_Ioo_eq_restrict_Ioc]

/-- The actual shrinking-cylinder decay transports to coordinate
volume and the physical gradient density, with the top-time convention
used by a closed-top local cylinder. Weak-gradient identification is
still a separate obligation. -/
theorem coordinate_decay_of_original (u : VelocityField)
    (h : Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ q in CIVLocalCutoff.cylinder (-(ℓ ^ 2)) 0 ℓ,
      derivativeSq (fun y => u (q.1, y)) q.2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ℓ : ℝ => ℓ⁻¹ * ∫ z in coordinateBall ℓ ×ˢ Ioc (-(ℓ ^ 2)) 0,
      ∑ i : Fin 3, ∑ j : Fin 3, coordinateGradient (fun y => u (z.2, y)) z.1 i j ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  convert! h using 1
  funext ℓ
  rw [coordinate_cylinder_top_integral, cylinder_gradient_coordinate_integral]

end Mettapedia.FluidDynamics.NavierStokes.CIVCoordinateGradient
