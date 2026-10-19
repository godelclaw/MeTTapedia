import MettapediaNS.CIVRecedingSobolevSlices
import MettapediaNS.CIVRecedingScalarEquation

/-!
# Comparison data from the same actual receding limit

The compact-cylinder bounds, actual derivative rows and true zero trace
give common Sobolev slices on the full translated spatial plane. The
same coordinate and measure transport supplies comparison's selected
divergence. The scalar equation is a separate consumer of these data.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingComparisonInputs

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRecedingGeometry
open CIVRecedingDriftCompactness CIVRecedingDriftReconstruction
open CIVRecedingSobolevSlices CIVRecedingHilbertCoordinates CIVSobolevRepresentative
open scoped Topology NNReal ContDiff

def time (T : ℝ) (k : ℕ) : Set ℝ := Icc (T - ((k : ℝ) + 1)) T
def interiorTime (T : ℝ) (k : ℕ) : Set ℝ := Ioo (T - ((k : ℝ) + 1)) T
def spatial (k : ℕ) : Set Plane := window ((k : ℝ) + 1)

theorem cover_time_compacts (T t : ℝ) (ht : t ∈ Iio T) (S : Set Plane) (hS : IsCompact S) :
    ∃ k, t ∈ interiorTime T k ∧ S ⊆ spatial k := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun x : Plane => x)).continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (max (T - t) A)
  have hkt : T - t < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkA : A < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  refine ⟨k, ⟨by change T - ((k : ℝ) + 1) < t; linarith, ht⟩, ?_⟩
  intro x hx
  have h1 : |x.1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le x
  have h2 : |x.2| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le x
  exact ⟨abs_le.mp ((h1.trans (hA x hx)).trans (by linarith)),
    abs_le.mp ((h2.trans (hA x hx)).trans (by linarith))⟩

/-- One common full-measure set of times retains every cylinder
property at almost every spatial point of the whole plane. -/
theorem ae_slice_of_cylinders {T : ℝ} {P : ProfilePoint → Prop}
    (hP : ∀ k, ∀ᵐ p ∂volume.restrict (cylinder T k), P p) :
    ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x : Plane, P (t, x) := by
  have hall : ∀ᵐ p : ProfilePoint, ∀ k, p ∈ cylinder T k → P p :=
    ae_all_iff.2 fun k => ae_imp_of_ae_restrict (hP k)
  change ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure Plane),
    ∀ k, p ∈ cylinder T k → P p at hall
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hall),
    ae_restrict_mem measurableSet_Iio] with t ht htI
  filter_upwards [ht] with x hx
  obtain ⟨k, htk, hxk⟩ := cover_time_compacts T t htI {x} isCompact_singleton
  exact hx k ⟨Ioo_subset_Icc_self htk, hxk (by simp)⟩

def limitDrift (v : Observation → Profile) (p : ProfilePoint) : Plane :=
  vector (fun i => v (i, none) p)

def limitDerivative (v : Observation → Profile) (p : ProfilePoint) : Plane →L[ℝ] Plane :=
  derivative (fun i j => v (i, some j) p)

/-- The actual joint observations meet the Sobolev contract on common
time slices. Their SAME derivative matrix has zero selected divergence
after transport to Hilbert coordinates. -/
theorem comparison_data {T : ℝ} {v : Observation → Profile}
    (hm : ∀ i, Measurable (v i)) (C M : ℝ≥0) (q : Profile)
    (hb : ∀ k i, ∀ᵐ p ∂volume.restrict (cylinder T k), |v i p| ≤ C)
    (hqb : ∀ k, ∀ᵐ p ∂volume.restrict (cylinder T k), |q p| ≤ M)
    (hrow : ∀ k i j (Φ : Profile), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ cylinder T k →
      (∫ p in cylinder T k, v (i, none) p * directional (spaceDirection j) Φ p) =
        -(∫ p in cylinder T k, v (i, some j) p * Φ p))
    (htrace : ∀ k, ∀ᵐ p ∂volume.restrict (cylinder T k), v (0, some 0) p + v (1, some 1) p = 0) :
    CIVComparisonOn.HasLocalSobolevBounds (Iio T)
      (fun t => pushVector (fun x => limitDrift v (t, x)))
      (fun t y => q (t, coordinates.symm y)) (spatialMeasure volume) ∧
    ∀ᵐ t ∂volume.restrict (Iio T),
      HasWeakFDeriv (fun x => limitDrift v (t, x)) (fun x => limitDerivative v (t, x)) volume ∧
      LocallyIntegrable (fun x => limitDrift v (t, x)) volume ∧
      LocallyIntegrable (fun x => limitDerivative v (t, x)) volume ∧
      CIVComparisonOn.selectedDivergence (fun s => pushVector (fun x => limitDrift v (s, x)))
        (spatialMeasure volume) t =ᵐ[spatialMeasure volume] 0 := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have hlocal := hasLocalSobolevBounds_of_drift_limits measurableSet_Iio
    (time T) (interiorTime T) spatial (fun _ => isOpen_Ioo) (fun _ => isCompact_Icc)
    (fun _ => isCompact_Icc.prod isCompact_Icc) (fun _ => Ioo_subset_Icc_self)
    (cover_time_compacts T) v hm (fun _ => C) hb hrow q M hqb
  have hgood := ae_sobolev_slices_of_drift_limits measurableSet_Iio
    (time T) (interiorTime T) spatial (fun _ => isOpen_Ioo) (fun _ => isCompact_Icc)
    (fun _ => isCompact_Icc.prod isCompact_Icc) (fun _ => Ioo_subset_Icc_self)
    (cover_time_compacts T) v hm (fun _ => C) hb hrow
  refine ⟨hlocal, ?_⟩
  filter_upwards [hgood, ae_slice_of_cylinders htrace] with t ht htr
  have hw : HasWeakFDeriv (fun x => limitDrift v (t, x))
      (fun x => limitDerivative v (t, x)) volume := ht.1
  have hfi : LocallyIntegrable (fun x => limitDrift v (t, x)) volume := ht.2.1
  have hgi : LocallyIntegrable (fun x => limitDerivative v (t, x)) volume := ht.2.2.1
  refine ⟨hw, hfi, hgi, (selectedDivergence_push_ae_eq
    (fun s x => limitDrift v (s, x)) t hw hfi hgi).trans ?_⟩
  change ∀ᵐ y ∂(volume : Measure Plane).map coordinates.toHomeomorph.toMeasurableEquiv,
    LinearMap.trace ℝ Plane (limitDerivative v (t, coordinates.symm y)).toLinearMap = 0
  rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
  filter_upwards [htr] with x hx
  change LinearMap.trace ℝ Plane (limitDerivative v (t, coordinates.symm (coordinates x))).toLinearMap = 0
  simpa only [limitDerivative, trace_derivative, Fin.sum_univ_two,
    ContinuousLinearEquiv.symm_apply_apply] using hx

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingComparisonInputs
