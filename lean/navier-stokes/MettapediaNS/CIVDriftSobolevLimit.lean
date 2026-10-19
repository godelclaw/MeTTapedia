import MettapediaNS.CIVHilbertCoordinates

/-!
# Global spatial Sobolev bounds for the same extracted drift

Uniform bounds on a countable cylinder cover give global spatial bounds
on common time slices. The reconstructed vector and matrix are locally
integrable on those slices, and the same matrix is their weak derivative.
No spatially global bound is inferred from constants that grow with the
spatial cylinder: uniformity of those constants is an explicit premise.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVDriftSobolevLimit

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVDriftCompactness CIVDriftReconstruction
open CIVSobolevRepresentative CIVHilbertCoordinates
open scoped Topology ContDiff NNReal

/-- Countably many cylinder bounds with the SAME constants give global
spatial slice bounds. Fubini retains all observation indices at once. -/
theorem ae_slice_bounds_of_cylinders {ι E : Type*} [Countable ι]
    [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {I : Set ℝ} (hI : MeasurableSet I)
    (J : ℕ → Set ℝ) (K : ℕ → Set E)
    (hcover : ∀ t ∈ I, ∀ x : E, ∃ k, t ∈ J k ∧ x ∈ K k)
    (v : ι → (ℝ × E) → ℝ) (C : ι → ℝ≥0)
    (hb : ∀ k i, ∀ᵐ p ∂((volume : Measure ℝ).prod μ).restrict (J k ×ˢ K k), |v i p| ≤ C i) :
    ∀ᵐ t ∂volume.restrict I, ∀ᵐ x ∂μ, ∀ i, |v i (t, x)| ≤ C i := by
  have hk (k : ℕ) (i : ι) : ∀ᵐ p ∂(volume : Measure ℝ).prod μ,
      p ∈ J k ×ˢ K k → |v i p| ≤ C i := ae_imp_of_ae_restrict (hb k i)
  have hall : ∀ᵐ p ∂(volume : Measure ℝ).prod μ, ∀ k i,
      p ∈ J k ×ˢ K k → |v i p| ≤ C i :=
    ae_all_iff.2 fun k => ae_all_iff.2 (hk k)
  change ∀ᵐ p ∂(volume : Measure ℝ).prod μ,
    ∀ k i, p ∈ J k ×ˢ K k → |v i p| ≤ C i at hall
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hall),
    ae_restrict_mem hI] with t ht htI
  filter_upwards [ht] with x hx
  intro i
  obtain ⟨k, htk, hxk⟩ := hcover t htI x
  exact hx k i ⟨htk, hxk⟩

private theorem locallyIntegrable_of_ae_bound {F : Type*} [NormedAddCommGroup F]
    {f : LiftSpace → F} {C : ℝ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x, ‖f x‖ ≤ C) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (integrableOn_const (C := C) hK.measure_ne_top).mono' hf.restrict
    (ae_restrict_of_ae hb)

/-- Finite reconstruction retains explicit uniform velocity and
derivative constants from the original scalar observations. -/
theorem reconstructed_bounds
    (a : Coordinate × Option Coordinate → ℝ) (C : Coordinate × Option Coordinate → ℝ≥0)
    (hb : ∀ i, |a i| ≤ C i) :
    ‖vector (fun i => a (i, none))‖ ≤ (∑ i, C (i, none) : ℝ≥0) ∧
      ‖derivative (fun i j => a (i, some j))‖ ≤ (∑ j, ∑ i, C (i, some j) : ℝ≥0) := by
  constructor
  · apply (norm_vector_le _).trans
    simpa only [NNReal.coe_sum] using Finset.sum_le_sum (fun i _ => hb (i, none))
  · apply (norm_derivative_le _).trans
    simpa only [NNReal.coe_sum] using Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun i _ => hb (i, some j)))

/-- Actual cylinder limits give bounded Sobolev slices on the full
spatial domain. The weak derivative and both local integrability facts
are conclusions, not independently supplied vector witnesses. -/
theorem ae_sobolev_slices_of_drift_limits {I : Set ℝ} (hI : MeasurableSet I)
    (J Ik : ℕ → Set ℝ) (K : ℕ → Set LiftSpace)
    (hIk : ∀ k, IsOpen (Ik k)) (hJ : ∀ k, IsCompact (J k))
    (hK : ∀ k, IsCompact (K k)) (hIJ : ∀ k, Ik k ⊆ J k)
    (hcover : ∀ t ∈ I, ∀ S : Set LiftSpace, IsCompact S →
      ∃ k, t ∈ Ik k ∧ S ⊆ K k)
    (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : Coordinate × Option Coordinate → ℝ≥0)
    (hb : ∀ k i, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |v i p| ≤ C i)
    (hw : ∀ k i j (Φ : ℝ × LiftSpace → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J k ×ˢ K k →
        (∫ p in J k ×ˢ K k, v (i, none) p * CIVPartialDiffusion.directional (direction j) Φ p) =
          -(∫ p in J k ×ˢ K k, v (i, some j) p * Φ p)) :
    ∀ᵐ t ∂volume.restrict I,
      HasWeakFDeriv (fun x => vector (fun i => v (i, none) (t, x)))
        (fun x => derivative (fun i j => v (i, some j) (t, x))) volume ∧
      LocallyIntegrable (fun x => vector (fun i => v (i, none) (t, x))) volume ∧
      LocallyIntegrable (fun x => derivative (fun i j => v (i, some j) (t, x))) volume ∧
      (∀ᵐ x, ‖derivative (fun i j => v (i, some j) (t, x))‖ ≤
        (∑ j, ∑ i, C (i, some j) : ℝ≥0)) ∧
      (∀ᵐ x, ‖vector (fun i => v (i, none) (t, x))‖ ≤ (∑ i, C (i, none) : ℝ≥0)) := by
  have hcover' (t : ℝ) (ht : t ∈ I) (x : LiftSpace) :
      ∃ k, t ∈ J k ∧ x ∈ K k := by
    obtain ⟨k, htk, hxk⟩ := hcover t ht {x} isCompact_singleton
    exact ⟨k, hIJ k htk, hxk (by simp)⟩
  have hbs := ae_slice_bounds_of_cylinders hI J K hcover' v C hb
  have hws := ae_hasWeakFDeriv_of_drift_limits hI J Ik K hIk hJ hK hIJ hcover
    v hm (fun _ => C) hb hw
  filter_upwards [hws, hbs] with t hwt hbt
  have hbounds := hbt.mono fun x hx => reconstructed_bounds (fun i => v i (t, x)) C hx
  have hfv : Measurable (fun x => vector (fun i => v (i, none) (t, x))) :=
    measurable_vector (fun i => (hm (i, none)).comp (measurable_const.prodMk measurable_id))
  have hgd : Measurable (fun x => derivative (fun i j => v (i, some j) (t, x))) :=
    measurable_derivative (fun i j =>
      (hm (i, some j)).comp (measurable_const.prodMk measurable_id))
  exact ⟨hwt, locallyIntegrable_of_ae_bound hfv.aestronglyMeasurable (hbounds.mono fun _ h => h.1),
    locallyIntegrable_of_ae_bound hgd.aestronglyMeasurable (hbounds.mono fun _ h => h.2),
    hbounds.mono (fun _ h => h.2), hbounds.mono (fun _ h => h.1)⟩

/-- The same extracted fields meet the existing comparison theorem's
Sobolev-data hypothesis after the certified coordinate and measure
transport. Scalar boundedness is also derived from its cylinder bounds.
The limiting scalar equation remains a separate required input. -/
theorem hasLocalSobolevBounds_of_drift_limits {I : Set ℝ} (hI : MeasurableSet I)
    (J Ik : ℕ → Set ℝ) (K : ℕ → Set LiftSpace)
    (hIk : ∀ k, IsOpen (Ik k)) (hJ : ∀ k, IsCompact (J k))
    (hK : ∀ k, IsCompact (K k)) (hIJ : ∀ k, Ik k ⊆ J k)
    (hcover : ∀ t ∈ I, ∀ S : Set LiftSpace, IsCompact S →
      ∃ k, t ∈ Ik k ∧ S ⊆ K k)
    (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : Coordinate × Option Coordinate → ℝ≥0)
    (hb : ∀ k i, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |v i p| ≤ C i)
    (hw : ∀ k i j (Φ : ℝ × LiftSpace → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J k ×ˢ K k →
        (∫ p in J k ×ˢ K k, v (i, none) p * CIVPartialDiffusion.directional (direction j) Φ p) =
          -(∫ p in J k ×ˢ K k, v (i, some j) p * Φ p))
    (q : ℝ × LiftSpace → ℝ) (M : ℝ≥0)
    (hq : ∀ k, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |q p| ≤ M) :
    CIVComparisonOn.HasLocalSobolevBounds I
      (fun t => pushVector (fun x => vector (fun i => v (i, none) (t, x))))
      (fun t y => q (t, coordinates.symm y)) (spatialMeasure volume) := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  have hcover' (t : ℝ) (ht : t ∈ I) (x : LiftSpace) :
      ∃ k, t ∈ J k ∧ x ∈ K k := by
    obtain ⟨k, htk, hxk⟩ := hcover t ht {x} isCompact_singleton
    exact ⟨k, hIJ k htk, hxk (by simp)⟩
  have hqs := ae_slice_bounds_of_cylinders (ι := Unit) hI J K hcover'
    (fun _ => q) (fun _ => M) (fun k _ => hq k)
  have hgood := ae_sobolev_slices_of_drift_limits hI J Ik K hIk hJ hK hIJ hcover v hm C hb hw
  let D : ℝ≥0 := ∑ j, ∑ i, C (i, some j)
  let P : ℝ≥0 := ∑ i, C (i, none)
  let L : ℝ≥0 := ‖coordinates.toContinuousLinearMap‖₊ * D *
    ‖coordinates.symm.toContinuousLinearMap‖₊
  intro a b _ hsub
  refine ⟨L, ‖coordinates.toContinuousLinearMap‖ * P, M, by positivity, M.coe_nonneg, ?_⟩
  have hgoodab := hgood.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hqab := hqs.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hgoodab, hqab] with t ht hqt
  obtain ⟨hwt, hfi, hgi, hgb, hfb⟩ := ht
  let f : LiftSpace → LiftSpace := fun x => vector (fun i => v (i, none) (t, x))
  let g : LiftSpace → LiftSpace →L[ℝ] LiftSpace :=
    fun x => derivative (fun i j => v (i, some j) (t, x))
  refine ⟨pushDerivative g, hasWeakFDeriv_push hwt hfi hgi,
    locallyIntegrable_pushVector hfi, locallyIntegrable_pushDerivative hgi, ?_, ?_, ?_⟩
  · change ∀ᵐ y ∂(volume : Measure LiftSpace).map coordinates.toHomeomorph.toMeasurableEquiv,
      ‖pushDerivative g y‖ ≤ L
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
    filter_upwards [hgb] with x hx
    apply (norm_pushDerivative_le g (coordinates x)).trans
    dsimp only [L]
    simp only [NNReal.coe_mul, coe_nnnorm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa only [g, ContinuousLinearEquiv.symm_apply_apply]
        using hx) (norm_nonneg _)) (norm_nonneg _)
  · change ∀ᵐ y ∂(volume : Measure LiftSpace).map coordinates.toHomeomorph.toMeasurableEquiv,
      ‖pushVector f y‖ ≤ ‖coordinates.toContinuousLinearMap‖ * P
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
    filter_upwards [hfb] with x hx
    exact (norm_pushVector_le f (coordinates x)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [f, ContinuousLinearEquiv.symm_apply_apply]
        using hx) (norm_nonneg _))
  · change ∀ᵐ y ∂(volume : Measure LiftSpace).map coordinates.toHomeomorph.toMeasurableEquiv,
      |q (t, coordinates.symm y)| ≤ M
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
    filter_upwards [hqt] with x hx
    change |q (t, coordinates.symm (coordinates x))| ≤ M
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx ()

end Mettapedia.FluidDynamics.NavierStokes.CIVDriftSobolevLimit
