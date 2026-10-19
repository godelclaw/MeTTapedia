import MettapediaNS.CIVAncientCylinders
import MettapediaNS.CIVRawDriftSobolevLimit
import MettapediaNS.CIVRawScalarWeakLimit

/-!
# Comparison data from the same raw limit fields

The explicit negative-time cylinder cover turns the actual joint row
identities and spatially uniform bounds into the existing comparison
theorem's Sobolev contract. The selected divergence is identified with
the same retained trace on common time slices. No derivative field or
unrelated divergence is selected as an additional hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawComparisonInputs

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVPartialDiffusion CIVHilbertCoordinates
open CIVDriftCompactness (Coordinate direction)
open CIVDriftReconstruction (vector derivative)
open CIVRawDriftSobolevLimit (observations observations_measurable)
open CIVRawDriftWeakLimit (limitDrift)
open CIVScalarCompactness (AncientDomain)
open CIVScalarAxisLimit (zeroExtension)
open scoped Topology ContDiff NNReal

private theorem ae_slice_of_cylinders {T : ℝ} {P : (ℝ × LiftSpace) → Prop}
    (hP : ∀ k, ∀ᵐ p ∂volume.restrict (CIVAncientCylinders.cylinder T k), P p) :
    ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x : LiftSpace, P (t, x) := by
  have hall : ∀ᵐ p : ℝ × LiftSpace, ∀ k,
      p ∈ CIVAncientCylinders.cylinder T k → P p :=
    ae_all_iff.2 fun k => ae_imp_of_ae_restrict (hP k)
  change ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure LiftSpace),
    ∀ k, p ∈ CIVAncientCylinders.cylinder T k → P p at hall
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hall),
    ae_restrict_mem measurableSet_Iio] with t ht htI
  filter_upwards [ht] with x hx
  obtain ⟨k, htk, hxk⟩ := CIVAncientCylinders.cover_time_compacts T t htI {x} isCompact_singleton
  exact hx k ⟨CIVAncientCylinders.interiorTime_subset T k htk, hxk (by simp)⟩

/-- Uniform cylinder bounds and the actual row/trace identities give
comparison's Sobolev data and its genuine selected divergence, on the
same common spatial time slices. The scalar equation is a separate input
to the comparison theorem. -/
theorem comparison_data {T : ℝ}
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    {g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ i, Measurable (a i)) (hg : ∀ i j, Measurable (g i j))
    (A C M : ℝ≥0) (q : (ℝ × LiftSpace) → ℝ)
    (hab : ∀ k i, ∀ᵐ p ∂volume.restrict (CIVAncientCylinders.cylinder T k),
      |a (some i) p| ≤ A)
    (hgb : ∀ k i j, ∀ᵐ p ∂volume.restrict (CIVAncientCylinders.cylinder T k),
      |g i j p| ≤ C)
    (hqb : ∀ k, ∀ᵐ p ∂volume.restrict (CIVAncientCylinders.cylinder T k), |q p| ≤ M)
    (hrow : ∀ k i j (Φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ CIVAncientCylinders.cylinder T k →
      (∫ p in CIVAncientCylinders.cylinder T k, a (some i) p * directional (direction j) Φ p) =
        -(∫ p in CIVAncientCylinders.cylinder T k, g i j p * Φ p))
    (htrace : ∀ k, ∀ᵐ p ∂volume.restrict (CIVAncientCylinders.cylinder T k),
      (∑ i : Coordinate, g i i p) = a none p) :
    CIVComparisonOn.HasLocalSobolevBounds (Iio T)
      (fun t => pushVector (fun x => limitDrift a (t, x)))
      (fun t y => q (t, coordinates.symm y)) (spatialMeasure volume) ∧
    ∀ᵐ t ∂volume.restrict (Iio T),
      CIVSobolevRepresentative.HasWeakFDeriv (fun x => limitDrift a (t, x))
        (fun x => derivative (fun i j => g i j (t, x))) volume ∧
      LocallyIntegrable (fun x => limitDrift a (t, x)) volume ∧
      LocallyIntegrable (fun x => derivative (fun i j => g i j (t, x))) volume ∧
      CIVComparisonOn.selectedDivergence (fun s => pushVector (fun x => limitDrift a (s, x)))
        (spatialMeasure volume) t =ᵐ[spatialMeasure volume]
          (fun y => a none (t, coordinates.symm y)) := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  let D : Coordinate × Option Coordinate → ℝ≥0 :=
    fun i => match i.2 with | none => A | some _ => C
  have hb (k : ℕ) (i : Coordinate × Option Coordinate) :
      ∀ᵐ p ∂volume.restrict (CIVAncientCylinders.cylinder T k), |observations a g i p| ≤ D i := by
    cases hi : i.2 with
    | none => simpa only [observations, D, hi] using hab k i.1
    | some j => simpa only [observations, D, hi] using hgb k i.1 j
  have hw (k : ℕ) (i j : Coordinate) (Φ : (ℝ × LiftSpace) → ℝ)
      (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
      (hs : tsupport Φ ⊆ CIVAncientCylinders.cylinder T k) :
      (∫ p in CIVAncientCylinders.cylinder T k,
        observations a g (i, none) p * directional (direction j) Φ p) =
      -(∫ p in CIVAncientCylinders.cylinder T k, observations a g (i, some j) p * Φ p) :=
    hrow k i j Φ hΦ hc hs
  have hlocal := CIVDriftSobolevLimit.hasLocalSobolevBounds_of_drift_limits
    measurableSet_Iio (CIVAncientCylinders.time T) (CIVAncientCylinders.interiorTime T)
    CIVAncientCylinders.spatial (CIVAncientCylinders.interiorTime_open T)
    (CIVAncientCylinders.time_compact T) CIVAncientCylinders.spatial_compact
    (CIVAncientCylinders.interiorTime_subset T) (CIVAncientCylinders.cover_time_compacts T)
    (observations a g) (observations_measurable (fun i => ha (some i)) hg) D hb hw q M hqb
  have hgood := CIVDriftSobolevLimit.ae_sobolev_slices_of_drift_limits
    measurableSet_Iio (CIVAncientCylinders.time T) (CIVAncientCylinders.interiorTime T)
    CIVAncientCylinders.spatial (CIVAncientCylinders.interiorTime_open T)
    (CIVAncientCylinders.time_compact T) CIVAncientCylinders.spatial_compact
    (CIVAncientCylinders.interiorTime_subset T) (CIVAncientCylinders.cover_time_compacts T)
    (observations a g) (observations_measurable (fun i => ha (some i)) hg) D hb hw
  refine ⟨by simpa only [observations, limitDrift] using hlocal, ?_⟩
  filter_upwards [hgood, ae_slice_of_cylinders htrace] with t ht htr
  have hwt : CIVSobolevRepresentative.HasWeakFDeriv (fun x => limitDrift a (t, x))
      (fun x => derivative (fun i j => g i j (t, x))) volume := by
    simpa only [observations, limitDrift] using ht.1
  have hfi : LocallyIntegrable (fun x => limitDrift a (t, x)) volume := by
    simpa only [observations, limitDrift] using ht.2.1
  have hgi : LocallyIntegrable (fun x => derivative (fun i j => g i j (t, x))) volume :=
    ht.2.2.1
  refine ⟨hwt, hfi, hgi, (selectedDivergence_push_ae_eq
    (fun s x => limitDrift a (s, x)) t hwt hfi hgi).trans ?_⟩
  change ∀ᵐ y ∂(volume : Measure LiftSpace).map coordinates.toHomeomorph.toMeasurableEquiv,
    LinearMap.trace ℝ LiftSpace
      (derivative (fun i j => g i j (t, coordinates.symm y))).toLinearMap =
        a none (t, coordinates.symm y)
  rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
  filter_upwards [htr] with x hx
  change LinearMap.trace ℝ LiftSpace
      (derivative (fun i j => g i j (t, coordinates.symm (coordinates x)))).toLinearMap =
    a none (t, coordinates.symm (coordinates x))
  simpa only [ContinuousLinearEquiv.symm_apply_apply, CIVDriftReconstruction.trace_derivative] using hx

/-- The actual space-time pairing is the same adjoint operator used by
comparison, with only the four radial diffusion directions. -/
theorem pairing_testOperator {T : ℝ} (q : C(AncientDomain T, ℝ))
    (a : Option Coordinate → (ℝ × LiftSpace) → ℝ)
    {Φ : (ℝ × LiftSpace) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (t : ℝ) (x : LiftSpace) :
    CIVRawScalarWeakLimit.limitPairing q a Φ (t, x) =
      zeroExtension q (t, x) * CIVWeakTimeEquation.testOperator radialDirection
        (fun s y => limitDrift a (s, y)) (fun s y => a none (s, y)) (curry Φ) t x := by
  rw [CIVRawScalarWeakLimit.limitPairing, CIVAxisResidual.pairing_eq,
    CIVLiftedWeakEquation.space_laplacian hΦ radialDirection t x]
  change zeroExtension q (t, x) *
      (fderiv ℝ Φ (t, x) (1, 0) + fderiv ℝ Φ (t, x) (0, limitDrift a (t, x)) +
        a none (t, x) * Φ (t, x) + _) = _
  rw [CIVLiftedWeakEquation.time_derivative (hΦ.of_le (by simp)) t x,
    CIVLiftedWeakEquation.space_derivative (hΦ.of_le (by simp)) t x]
  rfl

/-- The tested actual scalar equation can use the trace of the SAME
derivative matrix. Compact support selects one observation cylinder;
integrability justifies Fubini before the trace is changed almost everywhere. -/
theorem weak_equation_with_trace {T : ℝ} (q : C(AncientDomain T, ℝ))
    (a : Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ)
    (htrace : ∀ k, ∀ᵐ p ∂volume.restrict (CIVAncientCylinders.cylinder T k),
      (∑ i : Coordinate, g i i p) = a none p)
    (heq : ∀ k (Φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ CIVAncientCylinders.cylinder T k →
      Integrable (CIVRawScalarWeakLimit.limitPairing q a Φ) volume ∧
        (∫ p, CIVRawScalarWeakLimit.limitPairing q a Φ p) = 0) :
    ∀ ψ : ℝ → LiftSpace → ℝ, ContDiff ℝ ∞ (uncurry ψ) → HasCompactSupport (uncurry ψ) →
      tsupport (uncurry ψ) ⊆ Iio T ×ˢ univ →
      (∫ t, ∫ x, zeroExtension q (t, x) * CIVWeakTimeEquation.testOperator radialDirection
        (fun s y => limitDrift a (s, y))
        (fun s y => LinearMap.trace ℝ LiftSpace (derivative (fun i j => g i j (s, y))).toLinearMap)
        ψ t x) = 0 := by
  intro ψ hψ hc hs
  obtain ⟨k, hk⟩ := CIVAncientCylinders.compact_subset_cylinder hc.isCompact
    (fun p hp => le_of_lt (hs hp).1)
  have hh := heq k (uncurry ψ) hψ hc hk
  have htr := ae_slice_of_cylinders htrace
  calc
    _ = ∫ t, ∫ x, zeroExtension q (t, x) * CIVWeakTimeEquation.testOperator radialDirection
        (fun s y => limitDrift a (s, y)) (fun s y => a none (s, y)) ψ t x := by
      apply integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict htr] with t ht
      by_cases htI : t ∈ Iio T
      · apply integral_congr_ae
        filter_upwards [ht htI] with x hx
        simp only [CIVWeakTimeEquation.testOperator, CIVDriftReconstruction.trace_derivative, hx]
      · apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          have houtside : (t, x) ∉ tsupport (uncurry ψ) := fun h => htI (hs h).1
          have hz : ψ t x = 0 := image_eq_zero_of_notMem_tsupport
            (f := uncurry ψ) houtside
          simp only [CIVWeakTimeEquation.testOperator, hz, mul_zero]
    _ = ∫ p, CIVRawScalarWeakLimit.limitPairing q a (uncurry ψ) p := by
      symm
      rw [Measure.volume_eq_prod, integral_prod _ (by simpa only [Measure.volume_eq_prod] using hh.1)]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => pairing_testOperator q a hψ t x
    _ = 0 := hh.2

/-- The actual equation reaches comparison with its selected divergence
and the transported radial diffusion directions. No ordinary ancient
Navier--Stokes momentum equation is asserted for these limits. -/
theorem weak_equation_selected {T : ℝ} (q : C(AncientDomain T, ℝ))
    (a : Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ)
    (hgood : ∀ᵐ t ∂volume.restrict (Iio T),
      CIVSobolevRepresentative.HasWeakFDeriv (fun x => limitDrift a (t, x))
        (fun x => derivative (fun i j => g i j (t, x))) volume ∧
      LocallyIntegrable (fun x => limitDrift a (t, x)) volume ∧
      LocallyIntegrable (fun x => derivative (fun i j => g i j (t, x))) volume)
    (htrace : ∀ k, ∀ᵐ p ∂volume.restrict (CIVAncientCylinders.cylinder T k),
      (∑ i : Coordinate, g i i p) = a none p)
    (heq : ∀ k (Φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ CIVAncientCylinders.cylinder T k →
      Integrable (CIVRawScalarWeakLimit.limitPairing q a Φ) volume ∧
        (∫ p, CIVRawScalarWeakLimit.limitPairing q a Φ p) = 0) :
    ∀ φ : ℝ → HilbertLift → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
      tsupport (uncurry φ) ⊆ Iio T ×ˢ univ →
      (∫ t, ∫ y, zeroExtension q (t, coordinates.symm y) *
        CIVWeakTimeEquation.testOperator (fun i => coordinates (radialDirection i))
          (fun s => pushVector (fun x => limitDrift a (s, x)))
          (CIVComparisonOn.selectedDivergence (fun s => pushVector (fun x => limitDrift a (s, x)))
            (spatialMeasure volume)) φ t y ∂spatialMeasure volume) = 0 := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  exact weak_equation_push_selected radialDirection (fun s x => limitDrift a (s, x))
    (fun s x => derivative (fun i j => g i j (s, x))) (fun s x => zeroExtension q (s, x))
    hgood (weak_equation_with_trace q a g htrace heq)

end Mettapedia.FluidDynamics.NavierStokes.CIVRawComparisonInputs
